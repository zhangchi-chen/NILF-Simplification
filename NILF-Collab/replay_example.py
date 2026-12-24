"""Reproduce the historical two-edit selection from the sealed NILF-Short bundle."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from selector import Score, Proposal, choose, digest, enumerate_plans, export_overlay, fingerprint

def load(p):
    return json.loads(p.read_bytes())

def require(condition,label):
    if not condition:
        raise ValueError(label)

def archive(p,metrics):
    rec=load(p/'result.json')
    require(rec['rc']==0 and rec['modules']==3411 and
            rec['input']==digest((p/'inputs.json').read_bytes()) and
            rec['log']==digest((p/'Kernel.log').read_bytes()) and
            'PASS modules 3411,' in (p/'Kernel.log').read_text(encoding='utf8'),p)
    raw=load(p/'inputs.json')
    require(len(raw)==3411,'wrong module count')
    score=load(metrics/'scores.json')
    return ({m:v[0] for m,v in raw.items()},
            Score(*(score[k]['score'][1] for k in ('own-union','union','checked-union'))))

def replay(root,output):
    base,old=archive(root/'alternative',root/'alternative')
    final,new=archive(root/'audit/kernel',root/'metrics')
    require(base.keys()==final.keys(),'module set changed')
    diff=sorted(m for m in final if final[m]!=base[m])
    require([m.split('.')[-1] for m in diff]==['GenExp','RtCriticalTargets'],'unexpected edit set')
    blobs={}
    for m,h in final.items():
        source=(root/'lean'/(m.replace('.','/')+'.lean')).read_bytes()
        require(digest(source)==h,m)
        if m in diff:
            require(digest((root/'alternative'/(m.split('.')[-1]+'.lean')).read_bytes())==base[m],m)
            blobs[h]=source
    proposals=[Proposal(m.split('.')[-1], final[m],(m.split('.')[-1],),{m:final[m]}) for m in diff]
    plans=list(enumerate_plans(base,fingerprint(base),'offline-example-v1',proposals))
    # This historical replay grants a score only to a source-identical archived tree.
    # In production records must come from the trusted judge, never the PR.
    records={p.key:new for p in plans if p.source==fingerprint(final)}
    best,score,pending=choose(old,plans,records)
    require(best is not None and score==new,'selection failed')
    export_overlay(best,base,blobs,output)
    observed=dict(base)
    for mod,_ in best.edits:
        observed[mod]=digest((output/'lean'/(mod.replace('.','/')+'.lean')).read_bytes())
    require(observed==final,'materialization mismatch')
    return dict(mode='offline archive replay; no remote write or new Lean run',
                baseline='NILF-Short/alternative', base_score=vars(old),
                candidates=len(plans), archived_candidates=len(records),
                selected=list(best.names), resulting_score=vars(score),
                own_saved=old.own-score.own, total_saved=old.total-score.total,
                sources_verified=len(observed), archive_match=True,
                pending_without_bundle_receipts=pending, best_in_all_combinations_proved=not pending)
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('root',type=Path,nargs='?',default=Path(__file__).resolve().parent.parent/'NILF-Short')
    parser.add_argument('--export',type=Path,help='write a demonstration overlay to a new directory')
    args=parser.parse_args()
    with TemporaryDirectory() as t:
        result=replay(args.root,args.export or Path(t)/'winner')
    print(json.dumps(result,ensure_ascii=False,indent=2))
