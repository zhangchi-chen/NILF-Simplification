"""Regenerate the progress branch from reviewed local Lean checks. Never run candidate code."""
from pathlib import Path
import argparse, hashlib, json, re, subprocess, sys, tempfile, importlib.util
from chart import plot

HERE = Path(__file__).resolve().parent
BASE = "83d743aa50654fe62cfe37ae260fd33ab77c4896"
URL = "https://github.com/zhangchi-chen/NILF-Simplification"
SCORE_SHA = "260dfc663e2f013bcb3b09d63328dc61f4ab74c34a758b4ac23abeaadeb6903e"
DATA = HERE / "rounds.json"
def require(ok, msg):
    if not ok: raise ValueError(msg)
def git(*args):
    return subprocess.check_output(["git",*args], cwd=HERE)
def sha(data):return hashlib.sha256(data).hexdigest()
def read(p):return p.read_text(encoding="utf-8-sig")
def blob(ref,path):return git("show",ref+":"+path)
def stamp(ref):return git("log","-1","--format=%cI",ref).decode().strip()

def baseline():
    score=json.loads(blob(BASE,"NILF-Short/metrics/scores.json"))
    def value(key):return score[key]["score"][1]
    return dict(commit=BASE, date=stamp(BASE), i=value("own-I"), ii=value("own-II"),
        p=value("own-union"), t=value("union"), a=value("checked-union"),
        reachable=18633, replay=3411, notes=["入库基线。两篇论文共用一套依赖，四个主定理和六个核验入口均已检查。"])

def load_counter():
    data=blob(BASE,"NILF-Short/metrics/count_lines.py")
    require(sha(data)==SCORE_SHA,"Baseline counter mismatch")
    with tempfile.TemporaryDirectory() as t:
        script=Path(t)/"counter.py"
        script.write_bytes(data)
        spec=importlib.util.spec_from_file_location("nilf_frozen_counter",script)
        mod=importlib.util.module_from_spec(spec)
        sys.modules[spec.name]=mod
        spec.loader.exec_module(mod)
        return mod

def changes(since,tip):
    files=git("diff","--no-renames","--name-status",since,tip).decode().splitlines()
    out={}
    for line in files:
        match=re.fullmatch(r"M\tNILF-Short/lean/(MathGenome/Internal/(ExponentialMapsRigidity/YeChenExp|RationalMapsRigidity/YeChenII)/[\w/]+)\.lean",line)
        require(match,"New files, specs, infrastructure and other paths require separate review: "+line)
        out[match[1].replace("/",".")]=line[2:]
    return out

def collect(prev,ref,d,notes,build_logs):
    require(re.fullmatch("[0-9a-f]{40}",ref),"Use a full commit SHA")
    require(prev['commit']!=ref and git("merge-base",prev["commit"],ref).decode().strip()==prev["commit"],
            "Need a new descendant of the last verified point. Review competing branches separately.")
    require(notes and all(0<len(note)<=280 and not re.search(r"[\r\n<>|!\[\]]",note) for note in notes),"Provide a short reviewed summary")
    all_files=changes(BASE,ref)
    new_files=changes(prev["commit"],ref)
    require(new_files,"No new proof changes")
    report={}
    def log(name):
        p=d/(name+".log")
        report[name]=sha(p.read_bytes())
        return read(p)
    audit=log("audit").strip().splitlines()
    required="kernel I/Strict II/FullCheck I/AllTerms II/AllTerms joint/Joint joint/Reach I/Routes II/Routes I/Consumer II/Consumer"
    require(audit[-1]=="PASS" and all(k+" 0" in audit for k in required.split()),"Incomplete audit")
    kernel=log("kernel")
    m=re.search(r"^PASS modules (\d+), safe entries (\d+).*no links from safe declarations\.$",kernel,re.M)
    require(m,"Replay has not passed")
    count=int(m[1])
    queue=set(read(d/"kernel/queue.txt").splitlines())
    require(len(queue)==count and set(all_files)<=queue and
        any(s.startswith(f"changes {len(all_files)} affected {count} todo 0") for s in audit) and
        f"unchanged objects matched {3411-count}" in audit,"Inconsistent replay queue")
    require("1775 types and 533 values, mismatches 0" in log("I-Strict"),"Part I mismatch")
    check=log("II-FullCheck")
    require("violations 0" in check and "Types 2220, values 887" in check,"Part II mismatch")
    for part in ["I","II"]:
        require("AllProject, reachable constants" in log(part+"-AllTerms"),"Missing term scan")
    joint=log("joint-Joint")
    for root in ["YeChenExp.no_invariant_line_fields","YeChenExp.isOpen_dense_hyperbolic",
                 "YeChenII.main_rigidity","YeChenII.hyperbolic_open_and_dense"]:
        require(f"'{root}' depends on axioms: [propext, Classical.choice, Quot.sound]" in joint,"Check "+root)
    reach=re.search(r"^ROOT Combined \d+ \d+ \d+ (\d+) ", log("joint-Reach"),re.M)
    require(reach,"Missing reachability check")
    stripped=set(log("strip").splitlines())
    require(all("PASS "+key in stripped for key in new_files),"Stripped checks missing")
    metrics=log("score")
    def metric(key):
        match=re.search("^"+key+r"\s+[\d,]+\s+([\d,]+)\s+",metrics,re.M)
        require(match,"Missing score "+key)
        return int(match[1].replace(",",""))
    c=load_counter()
    def cost(data):return sum(c.line_cost(l) for l in c.strip_comments(data.decode()).splitlines())
    base=baseline()
    parts={"i":base["i"],"ii":base["ii"]}
    sources={}
    for name,path in all_files.items():
        data=blob(ref,path)
        build=json.loads(read(build_logs/("next2."+name+".json")))
        require(build["module"]==name and build["rc"]==0 and build["src"]==sha(data),"Build differs from Git: "+name)
        sources[name]=build["src"]
        key="i" if ".YeChenExp." in name else "ii"
        parts[key]+=cost(data)-cost(blob(BASE,path))
    p,t,a=map(metric,["own-union","union","checked-union"])
    require(parts["i"]+parts["ii"]==p and base["p"]-p==base["t"]-t==base["a"]-a,"Scope changed, review separately")
    require(p<prev["p"] and t<=prev["t"] and a<=prev["a"],"Not a verified improvement for this series")
    return dict(commit=ref,date=stamp(ref),**parts,p=p,t=t,a=a,reachable=int(reach[1]),
        replay=count,entries=int(m[2]),notes=notes,source_sha256=sources,evidence_sha256=report)

def render(rows):
    b,r=rows[0],rows[-1]
    delta=b["p"]-r["p"]
    latest=f"{URL}/tree/{r['commit']}"
    lines=["# NILF 证明简化进度", "",
        f"**已验证候选 · 第 {len(rows)} 轮**　{r['date'][:16].replace('T',' ')} UTC{r['date'][19:]}　[查看源码]({latest})　[与基线对比]({URL}/compare/{BASE}...{r['commit']})　[主分支]({URL}/tree/main)", "",
        "![各轮相对入库基线的累计净省分数。下表提供完整数据。](trend.png)", "",
        f"两篇自有源码从 **{b['p']:,}** 降至 **{r['p']:,}**，净省 **{delta:,} 分**（{delta/b['p']:.4%}）。四个主定理合并去重后，可达的项目定理声明从 {b['reachable']:,} 降至 {r['reachable']:,}，含自动生成的辅助定理。", "",
        "## 最新简化", ""]
    lines.extend("- "+s for s in r["notes"])
    lines+=["", "## 逐轮核验", "",
        "每个点对应一次完整候选的本地核验。下表的净省分数均相对于入库基线。同一条路线的后续修改按最新整库净值计算。", "",
        "| 轮次 · 提交 | Part I 净省 | Part II 净省 | 总净省 | 自有分 | 含依赖分 | 审计分 | 可达定理 | 重放模块 |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for j,x in reversed(list(enumerate(rows,1))):
        lines.append(f"| {j} · [{x['commit'][:7]}]({URL}/commit/{x['commit']}) | {b['i']-x['i']:,} | {b['ii']-x['ii']:,} | **{b['p']-x['p']:,}** | {x['p']:,} | {x['t']:,} | {x['a']:,} | {x['reachable']:,} | {x['replay']:,} |")
    lines+=["","## 改动记录",""]
    for j in range(len(rows)-1,0,-1):
        x,old=rows[j],rows[j-1]
        lines+=[f"**第 {j+1} 轮**　{x['date'][:10]}　净省 {old['p']-x['p']:,} 分　[逐项查看提交及作者]({URL}/compare/{old['commit']}...{x['commit']})",""]
        if j!=len(rows)-1:lines.extend("- "+s for s in x["notes"])
        lines+=[f"- 相对基线累计重放 {x['replay']:,} 个模块，检查 {x['entries']:,} 个安全条目。",""]
    lines+=[f"[第 1 轮 · 基线中的八段证明改写]({URL}/blob/{BASE}/NILF-Short/proofs.md)　·　[原始核验记录]({URL}/tree/{BASE}/NILF-Short/audit)","",
        "## 如何解读", "",
        "- 图中曲线向上表示相对基线节省的分数增加。横坐标按核验轮次等距排列。每行去注释和行尾空白后，每 100 个字符或不足 100 个字符计 1 分。",
        "- 自有分按两个公开入口去重。含依赖分计入本地公共模块。审计分覆盖六个核验入口的自有源码。百分比只衡量 Lean 源码规模。",
        "- 基线全量重放 3,411 个模块。后续轮次重放受影响模块，其余缓存核对指纹。展示已验证的候选链，是否正式合并请查主分支。",
        "- 维护者在本地审核后同步。刷新本页即可看到新一轮。未核验的推送、平行备选和失败的尝试不入图。","",
        "[机器可读记录与校验摘要](rounds.json)　·　[维护说明](UPDATE.md)",""]
    return "\n".join(lines)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--append",metavar="SHA")
    parser.add_argument("--audit",type=Path)
    parser.add_argument("--logs",type=Path)
    parser.add_argument("--note",action="append")
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    require(git("branch","--show-current").strip()==b"progress","Use the progress worktree")
    rows=json.loads(read(DATA)) if DATA.exists() else [baseline()]
    require(rows[0]==baseline(),"Wrong baseline")
    if args.append:
        require(args.audit and not args.check,"Provide an audit directory")
        rows.append(collect(rows[-1],args.append,args.audit,args.note,args.logs or args.audit.parent/"logs"))
    md=render(rows)
    if args.check:
        from PIL import Image, ImageChops
        require(read(HERE/"README.md")==md,"Stale README")
        require(not ImageChops.difference(plot(rows),Image.open(HERE/"trend.png")).getbbox(),"Stale chart")
    else:
        plot(rows).save(HERE/"trend.png")
        (HERE/"README.md").write_bytes(md.encode())
        DATA.write_bytes((json.dumps(rows,ensure_ascii=False,indent=2)+"\n").encode())
    print(len(rows),rows[-1]['commit'],rows[-1]['p'])
if __name__=="__main__":main()
