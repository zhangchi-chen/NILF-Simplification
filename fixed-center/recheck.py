"""Run from NILF-Short/lean with lake env python ../../fixed-center/recheck.py."""
import graphlib
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
project = here.parent / "NILF-Short"
data = json.loads((here / "evidence.json").read_text(encoding="utf-8"))
environment = os.environ.copy()
environment["LEAN_PATH"] = os.pathsep.join(
    str(Path(p).resolve()) for p in environment["LEAN_PATH"].split(os.pathsep) if p
)


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def run(directory, *args):
    result = subprocess.run(
        ["lean", "-j2", *args], cwd=directory, env=environment,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    )
    output = result.stdout.decode("utf-8")
    check(result.returncode == 0, output[-2000:])
    return output.splitlines()


def count(lines):
    sets = {"Original": set(), "Alternative": set()}
    for line in lines:
        if line.startswith("REACH "):
            _, root, module, name = line.split(" ", 3)
            sets[root].add((module, name))
    old, new = sets.values()
    check([len(old), len(new)] == data["count"], "Reachability changed")
    check(len(old - new) == data["removed"] and len(new - old) == data["added"], "Different theorem sets")
    print("Project theorems", len(old), len(new), "removed", len(old - new), "added", len(new - old))


def depth(file):
    graph = {}
    for line in file.read_text(encoding="utf-8").splitlines():
        name, *deps = line.split("\t")
        check(name not in graph, "Duplicate theorem")
        graph[name] = set(deps)
    heights, ways = {}, {}
    for v in graphlib.TopologicalSorter(graph).static_order():
        heights[v] = 1 + max((heights[w] for w in graph[v]), default=0)
        ways[v] = sum(ways[w] for w in graph[v] if heights[w] + 1 == heights[v]) or 1
    roots = data["old_root"], data["new_root"]
    for values, label in [(heights, "depth"), (ways, "longest_paths")]:
        pair = [values[r] for r in roots]
        check(pair == data[label], "Changed " + label)
        print(label, *pair)


if __name__ == "__main__":
    for m, h in data["proof_sha256"].items():
        check(digest(project / "lean" / (m.replace(".", "/") + ".lean")) == h, m)
    kernel = project / "audit/incremental/Kernel.lean"
    check(digest(kernel) == data["kernel_source_sha256"], "Kernel harness changed")
    result = run(here, "--run", str(kernel))
    check(data["checks"]["full"]["kernel"] in result, "Unexpected kernel replay")
    print(result[-1], flush=True)
    axioms = run(here, "Axioms.lean")
    for name in data["required"]:
        check(any("'" + name + "' depends on axioms: [propext, Classical.choice, Quot.sound]" in line
                  for line in axioms), name)
    print("Checked axioms for", len(data["required"]), "declarations", flush=True)
    comparison = run(here, "CompareProofs.lean")
    check(any("PASS identical statement" in line for line in comparison), "Statement check missing")
    count(comparison)
    with tempfile.TemporaryDirectory() as tmp:
        run(tmp, str(here / "Chain.lean"))
        depth(Path(tmp) / "theorem-edges.tsv")
    print("PASS")
