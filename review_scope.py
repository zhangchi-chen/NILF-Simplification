"""Independently recalculate a reviewed import reduction from Git objects, without checkout."""
import argparse, io, json, tarfile, re
import board

NAMES = "BarycentricSubdivision BrouwerConvex BrouwerSimplex FacetIncidence MetricProjection SimplexTriangulation Sperner"
DROPPED = {"MathGenome.Internal.PointSetTopology."+prefix+"D10Topology.Ch17."+n
           for prefix in ("","Specs.") for n in NAMES.split()}
ENTRY = 'MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M123'
ROOT = "NILF-Short/lean/"

def review(ref):
    require=board.require
    require(re.fullmatch('[0-9a-f]{40}',ref),"Full SHA required")
    changed=board.changes(board.BASE,ref)
    require(ENTRY in changed,"Missing structural change")
    roots=board.blob(board.BASE,'NILF-Short/audit/roots.txt').decode().splitlines()
    require(len(roots)==6,"Unexpected audit scope")
    counter=board.load_counter()
    def facts(data,m):
        s=counter.strip_comments(counter.normalize(data,m))
        deps={x for x in counter.parse_imports(s) if x not in counter.TRUSTED_MODULES and
              x.split('.')[0] not in counter.EXTERNAL_ROOTS}
        cost=[counter.line_cost(l) for l in s.split('\n')]
        return deps,sum(cost),sum(x>0 for x in cost)
    new={}
    with tarfile.open(fileobj=io.BytesIO(board.git("archive","--format=tar",ref,ROOT+"MathGenome/")),mode='r:') as archive:
        for f in archive:
            if not f.name.endswith('.lean'):continue
            require(f.isfile() and f.name.startswith(ROOT),"Unexpected source type")
            m=f.name[len(ROOT):-5].replace('/','.')
            require(m not in new,"Duplicate module")
            new[m]=facts(archive.extractfile(f).read(),m)
    old=dict(new)
    for m,p in changed.items():old[m]=facts(board.blob(board.BASE,p),m)
    require(len(new)==3411 and set(old)==set(new),"Module inventory changed")
    def reach(info,r):
        todo=list(r)
        seen=set()
        while todo:
            x=todo.pop()
            if x not in seen:
                seen.add(x)
                todo.extend(info[x][0]-seen)
        return seen
    def project(s):
        return {m for m in s if m.startswith(("MathGenome.ExponentialMapsRigidity",
            "MathGenome.RationalMapsRigidity","MathGenome.Internal.ExponentialMapsRigidity",
            "MathGenome.Internal.RationalMapsRigidity"))}
    def scopes(g):
        a=reach(g,[roots[0]])
        b=reach(g,[roots[4]])
        all_=reach(g,roots)
        return {"I":a,"II":b,"union":a|b,"own-I":project(a),"own-II":project(b),
                "own-union":project(a|b),"all-checked":all_,"checked-union":project(all_)}
    before,after=scopes(old),scopes(new)
    require(before["all-checked"]==set(old),"Baseline coverage")
    # Restoring this single import must recover exactly the previous closure.
    restored=dict(new)
    m=ENTRY
    restored[m]=(new[m][0]|{"MathGenome.Internal.PointSetTopology.D10Topology.Ch17.BrouwerConvex"},*new[m][1:])
    require(scopes(restored)==before,"Other imports changed scope")
    base=json.loads(board.blob(board.BASE,"NILF-Short/metrics/scores.json"))
    def stats(g,t):
        return dict(files=len(t),score=sum(g[m][1] for m in t),code_lines=sum(g[m][2] for m in t))
    for k in before:
        missing=DROPPED if k in ('I','union','all-checked') else set()
        require(before[k]-after[k]==missing and after[k]<=before[k],"Unexpected import change in "+k)
        for field,value in stats(old,before[k]).items():
            require(base[k][field][1]==value,"Baseline mismatch "+k+" "+field)
    return dict(commit=ref, dropped=sorted(DROPPED),reduction=stats(old,DROPPED),
                stats={k:stats(new,t) for k,t in after.items()})

def log(result):
    base=json.loads(board.blob(board.BASE,"NILF-Short/metrics/scores.json"))
    out=["Reviewed "+result["commit"]]
    for k,name in [("I","ExponentialMapsRigidity"),("II","RationalMapsRigidity")]:
        out.append("MathGenome."+name+" "+str(result["stats"][k]))
    for k in ["own-union","union","checked-union"]:
        orig=base[k]["score"][1]
        now=result["stats"][k]["score"]
        out.append(f"{k:16} {orig:10,d}  {now:10,d}  {orig-now:+10,d}")
    return "\n".join(out)+"\n"

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("sha")
    p.add_argument("--audit",type=board.Path)
    a=p.parse_args()
    result=review(a.sha)
    print(log(result),result["reduction"])
    if a.audit:
        (a.audit/'scope.json').write_bytes((json.dumps(result,indent=2)+"\n").encode())
        (a.audit/'score.log').write_bytes(log(result).encode())
