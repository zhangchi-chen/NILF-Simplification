"""Offline reference optimizer. Only the controller may supply verdicts.
This module does not authenticate GitHub, run Lean, or authorize a push.
Python 3.10+, standard library only.
"""
from __future__ import annotations
import hashlib
import itertools
import json
import re
from dataclasses import dataclass
from pathlib import Path

PREFIX = ("MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.",
          "MathGenome.Internal.RationalMapsRigidity.YeChenII.")
MAX_HEADS = 6

def digest(data):
    return hashlib.sha256(data).hexdigest()

def fingerprint(obj):
    return digest(json.dumps(obj, sort_keys=True, separators=(',', ':')).encode())

def valid_hash(x):
    return isinstance(x, str) and re.fullmatch('[0-9a-f]{64}', x) is not None

@dataclass(frozen=True, order=True)
class Score:
    own: int
    total: int
    checked_own: int
    def __post_init__(self):
        if not all(type(n) is int and n > 0 for n in (self.own,self.total,self.checked_own)):
            raise ValueError('scores must be positive integers')
        if self.own > min(self.total, self.checked_own):
            raise ValueError('inconsistent scope totals')
    def improves(self, old):
        return (self.own <= old.own and self.total <= old.total
                and self.checked_own <= old.checked_own
                and (self.own, self.total) < (old.own, old.total))

@dataclass(frozen=True)
class Proposal:
    name: str
    head: str
    targets: tuple[str, ...]
    edits: dict[str,str]  # existing implementation module -> new source sha256
    needs: tuple[str, ...] = ()

@dataclass(frozen=True)
class Plan:
    names: tuple[str, ...]
    source: str
    key: str
    edits: tuple[tuple[str, str], ...]

def enumerate_plans(base, base_commit, policy, proposals):
    """Generate an exact small batch. A module cannot be overwritten by two proposals."""
    if not base or not all(valid_hash(x) for x in base.values()):
        raise ValueError('invalid base source manifest')
    if not base_commit or not policy or not 1 <= len(proposals) <= MAX_HEADS:
        raise ValueError('missing binding or unsupported batch size')
    names = {p.name for p in proposals}
    if len(names) != len(proposals):
        raise ValueError('duplicate proposal')
    for p in proposals:
        if not all((p.name,p.head,p.targets,p.edits)) or not all(p.targets):
            raise ValueError('incomplete proposal')
        if not set(p.needs) <= names or p.name in p.needs:
            raise ValueError('invalid dependency')
        for mod, h in p.edits.items():
            if (mod not in base or not mod.startswith(PREFIX)
                or not re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)+',mod)
                or not valid_hash(h) or h==base[mod]):
                raise ValueError(f'invalid implementation edit: {mod}')
    bound=fingerprint([base_commit,fingerprint(base),policy])
    ordered=sorted(proposals,key=lambda p:p.name)
    for n in range(1,len(ordered)+1):
        for subset in itertools.combinations(ordered,n):
            ids=tuple(p.name for p in subset)
            if any(not set(p.needs)<=set(ids) for p in subset):
                continue
            targets=[x for p in subset for x in p.targets]
            mods=[x for p in subset for x in p.edits]
            if len(set(targets))!=len(targets) or len(set(mods))!=len(mods):
                continue
            edits={m:h for p in subset for m,h in p.edits.items()}
            src=fingerprint(base | edits)
            key=fingerprint([bound,[vars(p) for p in subset],src])
            yield Plan(ids,src,key,tuple(sorted(edits.items())))

def choose(current, plans, trusted_results):
    """Rank whole verified trees. The controller supplies Score for PASS, None for FAIL.
    A missing record is pending and cannot make a tree eligible.
    """
    accepted=[]
    missing=[]
    for p in plans:
        if p.key not in trusted_results:
            missing.append(p.names)
            continue
        s=trusted_results[p.key]
        if s is None:
            continue
        if not isinstance(s,Score):
            raise ValueError('unexpected verdict')
        if s.improves(current):
            accepted.append((s,len(p.edits),p.names,p))
    if not accepted:
        return None,current,missing
    s,_,_,p=min(accepted,key=lambda e:e[:3])
    return p,s,missing

def export_overlay(plan, base, blobs, out):
    """Write only the selected Lean files into a new directory, never touch a checkout."""
    if fingerprint(base | dict(plan.edits)) != plan.source:
        raise ValueError('wrong base or modified plan')
    for mod,h in plan.edits:
        if (not mod.startswith(PREFIX) or mod not in base
            or not re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)+',mod)
            or digest(blobs[h])!=h):
            raise ValueError('invalid module or content')
    out=Path(out)
    out.mkdir(parents=True,exist_ok=False)
    for mod,h in plan.edits:
        path=out/'lean'/(mod.replace('.','/')+'.lean')
        path.parent.mkdir(parents=True,exist_ok=True)
        with path.open('xb') as f:
            f.write(blobs[h])
