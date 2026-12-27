"""Regenerate the progress branch from reviewed local Lean checks. Never run candidate code."""
from pathlib import Path
import argparse, hashlib, json, re, subprocess, sys, tempfile, importlib.util
from chart import plot
import live
import lengths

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

def chain_stats(path):
    if not path.exists():return {}
    data=path.read_bytes()
    paths=lengths.path_data(data)
    return dict(depth={n:len(p) for n,p in paths.items()},edges_sha256=sha(data))

def measure(ref,report,metrics=None,c=None,files=None,shared_i=0):
    score=json.loads(blob(BASE,"NILF-Short/metrics/scores.json"))
    totals={k:score['own-'+k]['code_lines'][1] for k in ('I','II')}
    if ref!=BASE:
        if c is None:c=load_counter()
        for name,path in (changes(BASE,ref) if files is None else files).items():
            key="I" if ".YeChenExp." in name else "II"
            totals[key]+=lengths.line_stats(c,blob(ref,path))[1]-lengths.line_stats(c,blob(BASE,path))[1]
        if metrics is None:
            raise ValueError("Missing line counts")
        for k,label in [('I','ExponentialMapsRigidity'),('II','RationalMapsRigidity')]:
            hit=re.search(r"MathGenome\."+label+r" .*?'code_lines': (\d+)",metrics)
            require(hit and int(hit[1])-score[k]['code_lines'][1]+(shared_i if k=='I' else 0)==totals[k]-score['own-'+k]['code_lines'][1],"Line mismatch "+k)
    return dict(lines_i=totals['I'],lines_ii=totals['II'],lines=sum(totals.values()),
                roots=lengths.counts(report))

def core_stats(path,roots):
    if not path.exists():return {}
    hits=re.findall(r"^ROOT Core \d+ \d+ \d+ (\d+) false false$",read(path),re.M)
    require(len(hits)==1,"Missing or ambiguous core audit")
    n=int(hits[0])
    a,b=(roots[lengths.ROOTS[i]] for i in (0,2))
    require(max(a,b)<=n<=min(a+b,roots["Combined"]),"Invalid core union")
    return dict(core=n,core_sha256=sha(path.read_bytes()))

def baseline():
    score=json.loads(blob(BASE,"NILF-Short/metrics/scores.json"))
    def value(key):return score[key]["score"][1]
    return dict(commit=BASE, date=stamp(BASE), i=value("own-I"), ii=value("own-II"),
        p=value("own-union"), t=value("union"), a=value("checked-union"),
        **measure(BASE,blob(BASE,"NILF-Short/audit/joint/Reach.log").decode()),
        depth=dict(zip(lengths.ROOTS,[97,98,85,84])),
        edges_sha256="0402470d05bb2c47461b6bbe631679dfe75d1a24f00dbd5c0d9e8481581cd3a0",
        core=16778,core_sha256="5dc7cbb5f8b87fb3aa50b1d8015f2aa37ab7c082948173f93ae30a4cf95a8af5",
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
    reach_log=log("joint-Reach")
    reach=re.search(r"^ROOT Combined \d+ \d+ \d+ (\d+) ", reach_log,re.M)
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
    extra={}
    shared=lines=0
    if (d/"scope.json").exists():
        import review_scope
        result=review_scope.review(ref)
        require(json.loads(read(d/"scope.json"))==result and metrics==review_scope.log(result),"Scope mismatch")
        report["scope"]=sha((d/"scope.json").read_bytes())
        shared=result["reduction"]["score"]
        lines=result["reduction"]["code_lines"]
        extra["unused_imports"]=result["reduction"]
    require(parts["i"]+parts["ii"]==p and base["p"]-p==base["t"]-t-shared==base["a"]-a,"Scope changed, review separately")
    require(p<prev["p"] and t<=prev["t"] and a<=prev["a"],"Not a verified improvement for this series")
    return dict(commit=ref,date=stamp(ref),**parts,p=p,t=t,a=a,reachable=int(reach[1]),
        **extra,**measure(ref,reach_log,metrics,c,all_files,lines),**chain_stats(d/"theorem-edges.tsv"),
        **core_stats(d/"Core.log",lengths.counts(reach_log)),
        replay=count,entries=int(m[2]),notes=notes,source_sha256=sources,evidence_sha256=report)

def core_chains(start,end):
    def change(idx):
        root=lengths.ROOTS[idx]
        old=start.get("depth",{}).get(root)
        new=end.get("depth",{}).get(root)
        if new is None:
            return "未测"
        if old is None or old==new:
            return str(new)
        return f"{old} → {new}"
    return f"Part I **{change(0)}**，Part II **{change(2)}**"

def render(rows):
    b,r=rows[0],rows[-1]
    delta=b["lines"]-r["lines"]
    drop=b["reachable"]-r["reachable"]
    for x in rows:
        require(x['lines']==x['lines_i']+x['lines_ii'] and x['reachable']==x['roots']['Combined'],"Bad totals")
    latest=f"{URL}/tree/{r['commit']}"
    lines=["# NILF 证明简化进度", "",
        f"[**阶段回顾与数学简化**](REVIEW.md)　·　[**合作者启动提示**](START.md)　·　[研究任务]({URL}/issues)　·　[待整合 PR]({URL}/pulls)　·　[实时队列与署名规则](INTEGRATE.md)", "",
        f"**第 {len(rows)} 轮已核验**　{r['date'][:16].replace('T',' ')} UTC{r['date'][19:]}　[候选源码]({latest})　[与入库基线对比]({URL}/compare/{BASE}...{r['commit']})　[主分支]({URL}/tree/main)", "",
        "**研究目标为 Part I 无不变线场和 Part II 可测刚性。** 两个双曲开稠密结论继续接受回归检查。","",
        f"核心证明的最长直接依赖链按定理节点计。相对入库基线，{core_chains(b,r)}。","",
        f"两个核心结论可达的项目定理声明合并去重后，基线为 **{b['core']:,}**，"+(f"当前为 **{r['core']:,}**，净减 **{b['core']-r['core']:,}**。" if 'core' in r else "本轮未独立复测。"),"",
        f"两篇全部自有 Lean 代码从 **{b['lines']:,} 行**减至 **{r['lines']:,} 行**，净减 **{delta:,} 行**（{delta/b['lines']:.3%}）。四项回归合计可达定理数净减 {drop:,}。","",
        "![相对基线累计减少的 Lean 有效行数。逐轮数据见下表。](trend.png)", "",
        "## 最新简化",""]
    lines.extend("- "+s for s in r["notes"])
    lines+=["","[独立研究稿](research/README.md) · [Part II §17 已核验的另一条证明](research/Part-II/affine/README.md) 相对第 5 轮，刚性证明少依赖 377 个项目定理，增加 528 行自有代码，独立记录，不计入折线图。"]
    if r.get("unused_imports"):
        removed=r["unused_imports"]
        lines+=["",f"另有 **{removed['files']} 个公共拓扑模块**退出导入范围，共 {removed['code_lines']:,} 行。文件及指纹仍保留。两篇连同所需公共依赖相对基线共减少 **{delta+removed['code_lines']:,} 行**。折线图仅展示自有代码。"]
    lines+=["", "## 逐轮核验", "",
        "| 轮次 · 提交 | Part I 行数 | Part II 行数 | 合计行数 | 本轮净减行数 | 累计净减行数 | 双核心可达定理数 | 重放模块数 |",
        "|---|---:|---:|---:|---:|---:|---:|---:|"]
    for j,x in reversed(list(enumerate(rows,1))):
        core=f"{x['core']:,}" if 'core' in x else '未测'
        step=rows[max(j-2,0)]['lines']-x['lines']
        lines.append(f"| {j} · [{x['commit'][:7]}]({URL}/commit/{x['commit']}) | {x['lines_i']:,} | {x['lines_ii']:,} | {x['lines']:,} | {step:,} | **{b['lines']-x['lines']:,}** | {core} | {x['replay']:,} |")
    lines+=["","## 证明依赖与论文篇幅","",
        "| 主定理 | 基线可达定理数 | 当前可达定理数 | 基线最长链 | 当前最长链 |",
        "|---|---:|---:|---:|---:|"]
    for idx in [0,2,1,3]:
        name,title=lengths.ROOTS[idx],lengths.TITLES[idx]
        title=("核心 · " if idx in [0,2] else "回归 · ")+title
        lines.append(f"| {title} | {b['roots'][name]:,} | {r['roots'][name]:,} | {b['depth'][name]} | {r.get('depth',{}).get(name,'未测')} |")
    lines+=["","可达定理数按联合审计统计，含 Lean 自动生成的辅助定理。各主定理共用部分结果，不能直接相加。最长链只沿项目定理的类型或证明项对其他项目定理的直接引用计数，包括两端，遇到定义或外部库即止。它能反映部分证明结构，无法衡量所有数学推理步骤。","",
        "| 论文 | 全文页数 | 正文引理数 | Lean 累计净减行数 |","|---|---:|---:|---:|"]
    for k,paper in zip(['i','ii'],lengths.papers(lambda path:blob(BASE,path))):
        key="lines_"+k
        lines.append(f"| [Part {k.upper()}]({latest}/NILF-Short/papers/Part-{k.upper()}) | {paper['pages']} | {paper['lemmas']} | {b[key]-r[key]:,} |")
    lines+=["","本系列只修改 Lean 文件。PDF 页数含参考文献，引理数按 main.tex 中未注释的 lemma 环境统计。两项均与入库基线相同。","",
        "## 改动记录",""]
    for j in range(len(rows)-1,0,-1):
        x,old=rows[j],rows[j-1]
        lines+=[f"**第 {j+1} 轮**　{x['date'][:10]}　净减 {old['lines']-x['lines']:,} 行、{old['reachable']-x['reachable']:,} 个四项合并可达定理声明　[查看改动及作者]({URL}/compare/{old['commit']}...{x['commit']})",""]
        if "depth" in x:
            chains=core_chains(old,x)
            caption="箭头表示相对上轮的变化。" if "→" in chains else ""
            lines.append(f"- 本轮核心最长链为 {chains}。{caption}")
        for source in x.get("sources",[]):
            s=live.source(live.stamp(source))
            lines.append(f"- 来源 [PR #{s['pr']}]({URL}/pull/{s['pr']}) · 提交人 [{s['login']}](https://github.com/{s['login']}) · [原始版本 {s['sha'][:10]}]({URL}/commit/{s['sha']})")
        if j!=len(rows)-1:lines.extend("- "+s for s in x["notes"])
        lines+=[f"- 相对基线重放 {x['replay']:,} 个受影响模块，检查 {x['entries']:,} 个安全条目。",""]
    lines+=[f"[第 1 轮 · 基线中的八段证明改写]({URL}/blob/{BASE}/NILF-Short/proofs.md)　·　[原始核验记录]({URL}/tree/{BASE}/NILF-Short/audit)","",
        "## 统计口径", "",
        "- 两篇按公开入口统计自有 Lean 源码，包含规格与实现。去掉注释、空行和共享库，每个剩余物理行只计一次。压行也会影响行数，需要结合上面的数学改动判断。",
        "- 基线全量重放 3,411 个模块。后续轮次重放受影响模块，其余缓存核对指纹。原始计分数据保留在 JSON 中用于复核。",
        "- 这里只列经本地审核并同步的候选。刷新页面可查看更新。未核验的推送、平行备选和失败的尝试不入图。正式合并情况请查主分支。","",
        "[机器可读记录与校验摘要](rounds.json)　·　[维护说明](UPDATE.md)",""]
    return "\n".join(lines)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--append",metavar="SHA")
    parser.add_argument("--audit",type=Path)
    parser.add_argument("--logs",type=Path)
    parser.add_argument("--note",action="append")
    parser.add_argument("--source",action="append",metavar="PR:login:SHA")
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    require(git("branch","--show-current").strip()==b"progress","Use the progress worktree")
    rows=json.loads(read(DATA)) if DATA.exists() else [baseline()]
    require(rows[0]==baseline(),"Wrong baseline")
    require(not args.source or args.append,"Use --source with --append")
    if args.append:
        require(args.audit and not args.check,"Provide an audit directory")
        rows.append(collect(rows[-1],args.append,args.audit,args.note,args.logs or args.audit.parent/"logs"))
        if args.source:
            previous={live.stamp(s) for row in rows[:-1] for s in row.get("sources",[])}
            require(not previous.intersection(args.source),"Already credited this PR revision")
            rows[-1]["sources"]=live.reviewed(args.source,live.open_prs())
    md=render(rows)
    if args.check:
        from PIL import Image, ImageChops
        require(read(HERE/"README.md")==md,"Stale README")
        require(not ImageChops.difference(plot(rows),Image.open(HERE/"trend.png")).getbbox(),"Stale chart")
    else:
        plot(rows).save(HERE/"trend.png")
        (HERE/"README.md").write_bytes(md.encode())
        DATA.write_bytes((json.dumps(rows,ensure_ascii=False,indent=2)+"\n").encode())
    print(len(rows),rows[-1]['commit'],rows[-1]['lines'],rows[-1]['reachable'])
if __name__=="__main__":main()
