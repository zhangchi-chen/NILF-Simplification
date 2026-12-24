"""Run with Python 3.10+ and the challenge's unchanged count_lines.py in this folder.
Usage: python measure.py PATH_TO_RC1_LEAN PATH_TO_CANDIDATE_LEAN OUTPUT_FOLDER"""
import sys,hashlib,json,csv
from pathlib import Path
import count_lines as c
I='MathGenome.ExponentialMapsRigidity'
II='MathGenome.RationalMapsRigidity'
extra=['MathGenome.Internal.ExponentialMapsRigidity.Formalized','MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.JuliaPlane','MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRadiusStep','MathGenome.Internal.RationalMapsRigidity.Formalized']
def group(m):
    return 'I' if 'ExponentialMapsRigidity' in m else 'II' if 'RationalMapsRigidity' in m else 'base'
def stats(root):
    info={};imports={};modules={};output={}
    for entry in [I,II,*extra]:
        if entry in info:continue
        if entry in [I,II]:
            res=c.count(str(root),entry)
            print(root,entry,res.totals(),flush=True)
            modules[group(entry)]=set(res.stripped)
            output[group(entry)]=res.totals()
            for s in res.files:
                if s.module in info:continue
                p=root/s.path
                info[s.module]=[s.score,s.code_lines,s.physical,hashlib.sha256(p.read_bytes()).hexdigest()]
                imports[s.module]=c.parse_imports(res.stripped[s.module])
            del res
        else:
            p=root/Path(c.module_path('',entry));s=c.normalize(p.read_bytes(),entry)
            raw=c.strip_comments(s)
            imports[entry]=c.parse_imports(raw)
            costs=[c.line_cost(l) for l in raw.split('\n')]
            info[entry]=[sum(costs),sum(x>0 for x in costs),len(s.splitlines()),hashlib.sha256(p.read_bytes()).hexdigest()]
    modules['union']=modules['I']|modules['II']
    for q in ['I','II','union']:
        modules['own-'+q]={m for m in modules[q] if group(m)!='base'}
    modules['all-checked']=set(info)
    for q in ['I','II','union']:
        modules['checked-'+q]={m for m in info if group(m)!='base' and (q=='union' or q==group(m))}
    for part,targets in [('I',['YeChenExp.NoInvariantLineFields','YeChenExp.OpenDenseHyperbolic']),('II',['YeChenII.Rigidity.MainRigidity','YeChenII.Rigidity.EnMain'])]:
        todo=[next(m for m in info if m.endswith('.'+n) and '.Specs.' not in m and '.Internal.' in m) for n in targets]
        seen=set()
        while todo:
            k=todo.pop()
            if k in seen:continue
            seen.add(k);todo.extend(n for n in imports[k] if n.startswith('MathGenome.'))
        modules['focus-'+part]=seen
    modules['focus-union']=modules['focus-I']|modules['focus-II']
    for q in ['I','II','union']:modules['own-focus-'+q]={m for m in modules['focus-'+q] if group(m)!='base'}
    for k,ms in modules.items():
        r=dict(score=sum(info[m][0] for m in ms),files=len(ms),code_lines=sum(info[m][1] for m in ms),physical_lines=sum(info[m][2] for m in ms))
        if k in output:assert all(output[k][i]==r[i] for i in r)
        output[k]=r
    return info,output
def main(a,b,o):
    blob=Path(c.__file__).read_bytes().replace(b'\r\n',b'\n')
    assert hashlib.sha1(b'blob '+str(len(blob)).encode()+b'\0'+blob).hexdigest()=='eacf4ba9d68cd8c84f8e49aa5832574d07aa2014'
    old,so=stats(a);new,sn=stats(b)
    o.mkdir(exist_ok=True,parents=True)
    changed={m for m in new if old[m][3]!=new[m][3]}
    assert not set(new)-set(old) and all(group(m)=='base' for m in set(old)-set(new))
    for k in ['I','II','union']:
        part={m for m in changed if k=='union' or group(m)==k}
        for d,s in [(old,so),(new,sn)]:
            s['changed-'+k]=dict(files=len(part),score=sum(d[m][0] for m in part),code_lines=sum(d[m][1] for m in part),physical_lines=sum(d[m][2] for m in part))
    table={}
    for k in so:
        table[k]={v:[n,sn[k][v],n-sn[k][v],round(100*(n-sn[k][v])/n,5) if n else None] for v,n in so[k].items()}
        print(k,table[k]['score'])
    (o/'scores.json').write_text(json.dumps(table,indent=1),encoding='utf8')
    with (o/'changes.csv').open('w',newline='',encoding='utf8') as f:
        w=csv.writer(f);w.writerow(['part','module','score_old','score_new','saved','code_lines_old','code_lines_new','lines_old','lines_new','sha256_old','sha256_new'])
        for m in sorted(changed):
            x,y=old[m],new[m]
            w.writerow([group(m),m,x[0],y[0],x[0]-y[0],x[1],y[1],x[2],y[2],x[3],y[3]])
    with (o/'not-imported.csv').open('w',newline='',encoding='utf8') as f:
        w=csv.writer(f);w.writerow(['module','score','code_lines','lines','sha256'])
        for m in sorted(set(old)-set(new)):w.writerow([m,*old[m]])
if __name__=='__main__':main(*map(Path,sys.argv[1:]))
