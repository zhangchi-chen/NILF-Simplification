"""From lean/ after a normal build, run lake env python -B ../stripped_rebuild.py.
Recompile the 260 affected modules in dependency order without comments.
The unchanged dependencies use the local build. No original .olean is modified."""
from pathlib import Path
import os, sys, hashlib, subprocess, tempfile, shutil, csv
root = Path(__file__).resolve().parent
sys.path.insert(0, str(root/'metrics'))
import count_lines as counter

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    order = (root/'audit/kernel/queue.txt').read_text(encoding='utf8').splitlines()
    changed = set((root/'audit/affected.txt').read_text(encoding='utf8').splitlines())
    targets = [m for m in order if m in changed]
    if set(targets) != changed or len(targets) != 260:
        raise ValueError('Inconsistent set of affected files')
    def source(m):
        return Path(m.replace('.','/')+'.lean')
    def obj(m):
        return source(m).with_suffix('.olean')
    with (root/'audit/stripped.csv').open(encoding='utf8') as f:
        hashes = {row['module']:row['source_sha256'] for row in csv.DictReader(f)}
    def clean(m):
        p = root/'lean'/source(m)
        b = counter.strip_comments(counter.normalize(p.read_bytes(), m)).encode()
        if hashlib.sha256(b).hexdigest() != hashes[m]:
            raise ValueError(m)
        return b
    for m in targets:
        clean(m)
    print('Stripped sources matched', len(targets),flush=True)
    if '--files' in sys.argv:
        return
    paths = [str(Path(x).resolve()) for x in os.environ['LEAN_PATH'].split(os.pathsep) if x]
    base = next(Path(x) for x in paths if (Path(x)/obj('MathGenome.ExponentialMapsRigidity')).is_file())
    prefix = Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())
    lean = prefix/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    with tempfile.TemporaryDirectory(prefix='nilf-stripped-') as tmp:
        tmp = Path(tmp)
        env = dict(os.environ,LEAN_PATH=os.pathsep.join([str(tmp),*paths]))
        for m in order:
            (tmp/obj(m)).parent.mkdir(parents=True,exist_ok=True)
            if m in changed:
                (tmp/source(m)).write_bytes(clean(m))
            else:
                shutil.copyfile(base/obj(m),tmp/obj(m))
        for i,m in enumerate(targets,1):
            print(i,m,flush=True)
            subprocess.run([lean,'-j2','-o',obj(m),source(m)],cwd=tmp,env=env,check=True)
    print('PASS',len(targets))
if __name__ == '__main__':
    main()
