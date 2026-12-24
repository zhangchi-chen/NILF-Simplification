"""Recheck the package. From lean/ after lake build, use lake env python ../verify.py.
The default checks a fresh output directory, never overwriting the bundled evidence.
The optional --baseline path points to the original RC1 build/lib/lean directory."""
from pathlib import Path
import csv, hashlib, json, os, shutil, subprocess, sys, tempfile, argparse

root = Path(__file__).resolve().parent
audit = root / 'audit'
source = root / 'lean'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def rows(p):
    return p.read_text(encoding='utf8').splitlines()

def require(ok, msg):
    if not ok:
        raise RuntimeError(str(msg))

def check_files():
    checked = 0
    for line in rows(root/'SHA256SUMS'):
        h, rel = line.split('  ', 1)
        p = root / rel
        require(p.is_file() and h == sha(p), p)
        checked += 1
    print('Files with matching SHA-256', checked, flush=True)
    queue = rows(audit/'kernel/queue.txt')
    actual = {'.'.join(p.relative_to(source).with_suffix('').parts)
              for p in (source/'MathGenome').rglob('*.lean')}
    require(set(queue) == actual and len(queue) == len(actual), 'Inconsistent source set')
    inputs = json.loads((audit/'kernel/inputs.json').read_bytes())
    require(set(inputs) == actual, 'Invalid kernel source manifest')
    for m in queue:
        f = source / (m.replace('.', '/') + '.lean')
        require(sha(f) == inputs[m][0], m)
    print('Modules in source and replay queue', len(queue), flush=True)
    return queue

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--files', action='store_true', help='only verify digital fingerprints')
    ap.add_argument('--kernel', action='store_true', help='also replay all local kernel entries')
    ap.add_argument('--baseline', type=Path, help='compare against separately built RC1 objects')
    ap.add_argument('--only', nargs='+', choices=['I','II','joint','extra'], help='limit functional checks')
    ap.add_argument('--out', type=Path, help='new output folder')
    args = ap.parse_args()
    queue = check_files()
    if args.files:
        return
    r = args.out.resolve() if args.out else Path(tempfile.mkdtemp(prefix='nilf-check-'))
    if args.out:
        r.mkdir(parents=True)
    print('Output', r, flush=True)
    prefix = Path(subprocess.check_output(['lean','--print-prefix'], cwd=source, text=True).strip())
    lean = str(prefix / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean'))
    version = subprocess.check_output([lean,'--version'], text=True).strip()
    print(version, flush=True)
    require('4.35.0' in version, 'Use the locked toolchain')
    paths = [str(Path(x).resolve()) for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
    def run(g, name, kernel=False, environ=env):
        w = r / g
        w.mkdir(exist_ok=True)
        src = audit/g
        for p in src.iterdir():
            if p.name == name+'.lean' or p.suffix in ('.txt','.tsv'):
                shutil.copyfile(p,w/p.name)
        log = w / (name+'.log')
        opts = ['-j1','--run'] if kernel else ['-j2']
        with log.open('wb') as f:
            rc = subprocess.run([lean, *opts, name+'.lean'],env=environ,cwd=w,
                                stdout=f,stderr=subprocess.STDOUT).returncode
        msg = log.read_text(encoding='utf8',errors='replace')
        require(rc == 0 and 'sorryAx' not in msg and 'declaration uses' not in msg, log)
        check = {'Strict':'Kernel checked 1775 types and 533 values, mismatches 0',
                 'FullCheck':'Types 2220, values 887', 'Compare':'PASS original and candidate',
                 'Kernel':f'PASS modules {len(queue)},', 'Reach':'ROOT Combined'}
        if name in check:
            require(check[name] in msg, log)
        print('OK', g, name, flush=True)
    for g in (args.only or ['I','II','joint','extra']):
        for p in sorted((audit/g).glob('*.lean')):
            run(g,p.stem)
    if args.kernel:
        run('kernel','Kernel',True)
    if args.baseline:
        old = args.baseline.resolve()
        here = r/'compare'
        here.mkdir(exist_ok=True)
        modules = rows(audit/'compare/paper-modules.txt')
        def rel(m):
            return Path(m.replace('.','/')+'.olean')
        require(len(modules) == 1886, 'Unexpected number of project modules')
        for m in modules:
            require((old/rel(m)).is_file(), old/rel(m))
        (here/'original.tsv').write_bytes(''.join(m+'\t'+str(old/rel(m))+'\n' for m in modules).encode())
        # Use the candidate objects first. The old Fourier abbreviation needs the
        # RC1-only dependencies solely for this additional cross-version test.
        candidate = next(Path(x) for x in paths if (Path(x)/rel('MathGenome.ExponentialMapsRigidity')).is_file())
        with tempfile.TemporaryDirectory(prefix='nilf-cross-') as tmp:
            def link(src, dst):
                dst.parent.mkdir(parents=True,exist_ok=True)
                try:
                    os.link(src, dst)
                except OSError:
                    shutil.copyfile(src,dst)
            for m in queue:
                link(candidate/rel(m),Path(tmp)/rel(m))
            with (root/'metrics/not-imported.csv').open(encoding='utf8') as f:
                for row in csv.DictReader(f):
                    q = rel(row['module'])
                    link(old/q,Path(tmp)/q)
            cross = dict(env, LEAN_PATH=os.pathsep.join([tmp,*paths]))
            run('compare','Compare',environ=cross)
    print('PASS',r,flush=True)
if __name__ == '__main__':
    main()
