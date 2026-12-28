#!/usr/bin/env python3
"""Deterministically export the clauses of public U20a25Roots.lean.
This is a NEW CNF obtained from certified roots, NOT the historical SAT input.
No solver is run. Requires the exact pinned source file supplied explicitly.
"""
import argparse, hashlib, pathlib, re, json
P=argparse.ArgumentParser()
P.add_argument("roots", type=pathlib.Path)
P.add_argument("output", type=pathlib.Path)
ns=P.parse_args()
b=ns.roots.read_bytes()
assert hashlib.sha256(b).hexdigest()=="71684cbcaaf7db0ae82d2f87787c6a39b118c04d4648877676b19e51cfb10b52"
s=b.decode("utf-8")
defs=dict(re.findall(r"^def (Roots[LR]*) \(f : Nat → Bool\) : Prop := (.+)$",s,re.M))
assert len(defs)==255
seen=set()
def parse(n):
    assert n in defs and n not in seen
    seen.add(n)
    v=defs[n]
    if re.fullmatch(r"Roots[LR]* f ∧ Roots[LR]* f",v):
        children=re.findall(r"(Roots[LR]*) f",v)
        assert children==[n+"L",n+"R"]
        return parse(children[0])+parse(children[1])
    ms=re.findall(r"Valid f (\d+)",v)
    assert ms and not re.sub(r"[()∧\s]","",re.sub(r"Valid f \d+","",v))
    return [int(m) for m in ms]
ms=parse("Roots")
assert len(seen)==len(defs) and len(ms)==len(re.findall(r"Valid f \d+",s))==3573
assert len(set(ms))==3561
def lits(m):
    assert m>0 and m&3==0
    out=[]
    while m:
        i=(m&-m).bit_length()-1
        m&=m-1
        out.append(i//2 if i%2==0 else -(i//2))
    return out
cl=[lits(m) for m in ms]
assert max(abs(x) for c in cl for x in c)==3564
assert sum(map(len,cl))==13770
assert all(not(set(c)&set(-x for x in c)) for c in cl)
cnf=("p cnf 3564 3573\n"+"\n".join(" ".join(map(str,c))+" 0" for c in cl)+"\n").encode("ascii")
assert hashlib.sha256(cnf).hexdigest()=="4fcae84591e5916e7f13d3cdadebe38870ddc425d2a595cda438946f7a658231"
header,*lines=cnf.decode("ascii").splitlines()
assert header=="p cnf 3564 3573" and len(lines)==len(ms)
for line,m in zip(lines,ms):
    *xs,zero=map(int,line.split())
    assert zero==0 and xs and all(0<abs(x)<=3564 for x in xs)
    assert sum(1<<(2*abs(x)+(x<0)) for x in xs)==m
assert hashlib.sha256(("".join(str(m)+"\n" for m in ms)).encode()).hexdigest()=="4cc7738cae061a24bb50d64522ae0b4904d21624426b79293ded99cd88ae6807"
with ns.output.open("xb") as f:f.write(cnf)
print(json.dumps({"new_cnf_sha256":hashlib.sha256(cnf).hexdigest(),"clauses":len(ms),"variables_bound":3564,"literals":13770,"historical_input":False,"solver_invoked":False}))
