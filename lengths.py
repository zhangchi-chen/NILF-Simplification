"""Human-readable metrics for the NILF progress board."""
import graphlib
import re

ROOTS = [
    "YeChenExp.no_invariant_line_fields", "YeChenExp.isOpen_dense_hyperbolic",
    "YeChenII.main_rigidity", "YeChenII.hyperbolic_open_and_dense",
]
TITLES = ["I · NILF", "I · 双曲性开稠密", "II · 刚性", "II · 双曲性开稠密"]

def counts(text):
    result = {}
    for root in ROOTS + ["Combined"]:
        m = re.search(r"^ROOT "+re.escape(root)+r" \d+ \d+ \d+ (\d+) ", text, re.M)
        if not m:
            raise ValueError("Missing audit result for "+root)
        result[root] = int(m[1])
    return result

def path_data(raw):
    graph = {}
    for line in raw.decode("utf8").splitlines():
        name, *deps = line.split("\t")
        if name in graph:
            raise ValueError("Duplicate: "+name)
        graph[name] = sorted(set(deps))
    if any(d not in graph for deps in graph.values() for d in deps):
        raise ValueError("Incomplete theorem graph")
    best = {}
    for name in graphlib.TopologicalSorter(graph).static_order():
        best[name] = [name]+max((best[d] for d in graph[name]), key=len, default=[])
    return {n:best[n] for n in ROOTS}

def line_stats(counter, data):
    lines = counter.strip_comments(counter.normalize(data, "proof.lean")).split("\n")
    costs = [counter.line_cost(line) for line in lines]
    return sum(costs), sum(v > 0 for v in costs)

def papers(read_blob):
    import json, hashlib
    rows=[]
    for part in ("I","II"):
        folder = "NILF-Short/papers/Part-"+part+"/"
        meta = json.loads(read_blob(folder+"pdf-check.json"))
        tex = read_blob(folder+"main.tex")
        if hashlib.sha256(tex).hexdigest() != meta["src"] or hashlib.sha256(read_blob(folder+"main.pdf")).hexdigest() != meta["pdf"]:
            raise ValueError("Check the paper files")
        tex = re.sub(r"(?m)(?<!\\)%.*","",tex.decode())
        rows.append({"pages":meta["pages"],"lemmas":len(re.findall(r"\\begin\{lemma\}",tex))})
    return rows
