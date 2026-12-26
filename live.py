"""Read-only collaboration queue. Does not check out or execute pull requests."""
import argparse
import datetime
import json
import os
import re
import subprocess
import time
from pathlib import Path

REPO = "zhangchi-chen/NILF-Simplification"
WEB = "https://github.com/" + REPO
DB = Path(__file__).with_name("rounds.json")
LOGIN = r"[A-Za-z0-9][A-Za-z0-9-]{0,38}"
SHA = r"[0-9a-f]{40}"

def api(endpoint):
    proc = subprocess.run([os.getenv("NILF_GH","gh"), "api", "--hostname","github.com",
        "--paginate","--slurp", "repos/"+REPO+"/"+endpoint],
        check=True, stdout=subprocess.PIPE, timeout=60)
    return [x for page in json.loads(proc.stdout) for x in page]

def source(value):
    if not re.fullmatch(r"[1-9][0-9]*:"+LOGIN+":"+SHA,value):
        raise ValueError("Use PR:login:40-lowercase-hex-SHA")
    number, author, sha = value.split(":")
    return {"pr":int(number),"login":author,"sha":sha}

def pin(p):
    return source(f"{p['number']}:{p['user']['login']}:{p['head']['sha']}")

def stamp(s):
    return "{pr}:{login}:{sha}".format(**s)

def reviewed(values,pulls):
    wanted=[source(x) for x in values]
    actual={p['number']:pin(p) for p in pulls if not p["draft"] and
            p["base"]["ref"]=="main" and (p["head"]["repo"] or {}).get("full_name")==REPO}
    if len(set(s["pr"] for s in wanted))!=len(wanted) or any(actual.get(s["pr"])!=s for s in wanted):
        raise ValueError("Missing, duplicate, draft, external or stale PR. Repeat review on exact head.")
    return wanted

def queue(pulls,issues,rows):
    used={stamp(s) for row in rows for s in row.get("sources",[])}
    for i in issues:
        if "pull_request" in i:continue
        yield f"Issue #{int(i['number'])} · {i['updated_at']} · {WEB}/issues/{int(i['number'])}"
    for p in pulls:
        s=pin(p)
        state=("已记录来源" if stamp(s) in used else
               "草稿" if p["draft"] else
               "单独审阅" if p["base"]["ref"]!="main" or (p["head"]["repo"] or {}).get("full_name")!=REPO else
               "待独立核验")
        yield f"{state} · {stamp(s)} · {WEB}/pull/{s['pr']}"

def open_prs():
    return api("pulls?state=open&per_page=100")

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--watch",type=int,metavar="SECONDS")
    a=parser.parse_args()
    if a.watch is not None and a.watch<60:parser.error("Choose at least 60 seconds")
    while True:
        rows=json.loads(DB.read_bytes())
        items=list(queue(open_prs(),api("issues?state=open&per_page=100"),rows))
        print(datetime.datetime.now().astimezone().isoformat(timespec="seconds"),
              "· 本地看板",rows[-1]["commit"][:10],flush=True)
        print("\n".join(items) or "暂无开放的 Issue 或 PR。",flush=True)
        if a.watch is None:return
        time.sleep(a.watch)
if __name__=="__main__":main()
