#!/usr/bin/env python3
"""Reproduce a NEW certified-root CNF from explicitly supplied pinned public sources.
No solver, network, certificate search, or Lean invocation. Nothing is historical SAT input.
"""
import argparse, hashlib, json, pathlib, re
def sha(b): return hashlib.sha256(b).hexdigest()
def require(ok, message):
    if not ok: raise ValueError(message)
def parse_shape(s, root, resolve=None):
    i=0; masks=[]; atoms=[]
    def ws():
        nonlocal i
        while i<len(s) and s[i].isspace(): i+=1
    def take(x):
        nonlocal i
        ws(); require(s.startswith(x,i), f"expected {x!r} at {i}"); i+=len(x)
    def expr():
        nonlocal i
        a=go(); ws()
        if root and i<len(s) and s[i]=="∧":
            i+=1; return (a,expr())
        return a
    def go():
        nonlocal i
        ws()
        if root and s.startswith("Valid f ",i):
            i+=8; m=re.match(r"\d+",s[i:]); require(m,"mask")
            masks.append(int(m[0])); i+=len(m[0]); return None
        if root and s.startswith("Roots",i):
            m=re.match(r"(Roots[LR]*) f",s[i:]); require(m and resolve,"root reference")
            i+=len(m[0]); tree,ms=resolve(m[1]); masks.extend(ms); return tree
        if root:
            take("("); a=expr(); take(")"); return a
        if s.startswith("⟨",i):
            take("⟨"); a=go(); take(","); b=go(); take("⟩"); return (a,b)
        take("("); start=i; depth=1
        while i<len(s) and depth:
            depth+=(s[i]=="(")-(s[i]==")"); i+=1
        require(depth==0,"unclosed atomic proof term")
        atom=s[start:i-1]; require(re.match(r"\w+",atom),"unexpected atomic term")
        atoms.append(atom); return None
    tree=expr(); ws(); require(i==len(s),"trailing expression bytes")
    return tree,masks,atoms
def parse_roots(roots, link):
    defs={}; links={}
    for m in re.finditer(r"^def (Roots[LR]*) \(f : Nat → Bool\) : Prop := (.+)$",roots,re.M):
        require(m[1] not in defs,"duplicate root"); defs[m[1]]=m[2]
    for m in re.finditer(r"^theorem link(Roots[LR]*) (.+?) : (Roots[LR]*) \(plus t p d\) :=\n  (.+)$",link,re.M):
        require(m[1]==m[3] and m[1] not in links,"link theorem mismatch")
        links[m[1]]=(m[2],m[4])
    seen=set(); seen_link=set(); all_masks=[]; mapping=[]
    def expand(n):
        require(n in defs and n not in seen,"unreachable or repeated root definition")
        seen.add(n); tree, masks, _=parse_shape(defs[n],True,expand); return tree,masks
    def walk(n):
        require(n in defs and n in links and n not in seen and n not in seen_link,"invalid link tree")
        seen_link.add(n); typ,body=links[n]
        require(typ==links["Roots"][0],"physical hypothesis differs")
        if body==f"⟨link{n}L h ori sub fit, link{n}R h ori sub fit⟩":
            require(defs[n]==f"{n}L f ∧ {n}R f","internal conjunction mismatch")
            seen.add(n); walk(n+"L"); walk(n+"R"); return
        tree,ms=expand(n); other,_,atoms=parse_shape(body,False)
        require(tree==other and len(ms)==len(atoms),"leaf conjunction/proof pair shape mismatch")
        first=len(all_masks)+1; all_masks.extend(ms)
        mapping.append(dict(definition=n,theorem="link"+n,rows=len(ms),first=first,last=len(all_masks)))
    walk("Roots")
    require(len(seen)==len(defs) and len(seen_link)==len(links),"not all root/link definitions consumed")
    require(len(all_masks)==len(re.findall(r"Valid f \d+",roots)),"dropped or extra mask")
    return all_masks,mapping,len(defs),len(links)
def export(ms):
    cls=[]
    for m in ms:
        require(m>0 and m&3==0,"empty mask or variable zero")
        out=[]; v=m
        while v:
            i=(v&-v).bit_length()-1; v&=v-1
            out.append(i//2 if i%2==0 else -(i//2))
        require(out and not set(out)&{-x for x in out},"empty/tautological clause")
        require(sum(1<<(2*abs(x)+(x<0)) for x in out)==m,"mask roundtrip")
        cls.append(out)
    bound=max(abs(x) for c in cls for x in c); low=min(abs(x) for c in cls for x in c)
    cnf=(f"p cnf {bound} {len(ms)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in cls)).encode("ascii")
    header,*lines=cnf.decode("ascii").splitlines()
    require(header==f"p cnf {bound} {len(ms)}" and len(lines)==len(ms),"wrong CNF header")
    for m,line in zip(ms,lines):
        *xs,z=map(int,line.split())
        require(z==0 and xs and len(xs)==len(set(xs)) and all(0<abs(x)<=bound for x in xs),"bad DIMACS row")
        require(sum(1<<(2*abs(x)+(x<0)) for x in xs)==m,"DIMACS roundtrip")
    return cnf,dict(bytes=len(cnf),clauses=len(ms),distinct_clauses=len(set(ms)),literals=sum(map(len,cls)),min_var=low,max_var=bound,tautologies=0,empty_roots=0,roundtrip_exact=len(ms),roundtrip_mismatches=0,sha256=sha(cnf),masks_ordered_sha256=sha("".join(f"{m}\n" for m in ms).encode("ascii")))
def main():
    ap=argparse.ArgumentParser(); ap.add_argument("audit",type=pathlib.Path); ap.add_argument("public_checkout",type=pathlib.Path); ap.add_argument("output",type=pathlib.Path); ns=ap.parse_args()
    a=json.loads(ns.audit.read_text(encoding="utf-8")); g=a["group"]
    require(g in {"U20a13","U20a19","U20a7","U24a11","U24a7","U24a9","U36a13","U36a7","U60a7"},"unknown group")
    require(a["source_commit"]=="380ce655d7e755c415bd973c3cccb572d789b1cc" and not a["historical_input"] and not a["solver_invoked"],"wrong scope")
    def read(p,h):
        b=(ns.public_checkout/p).read_bytes(); require(sha(b)==h,f"source SHA differs: {p}"); return b.decode("utf-8")
    source={name:read(v["path"],v["sha256"]) for name,v in a["source_files"].items()}
    common=read(a["common"]["path"],"eaf292f9594d18d4c3d3eb848c5c3aa3a8e380f1818d717cc2b063d4a0a168fe")
    final=read(a["historical_verified"]["source_path"],"dcac52942f175a0ea95752fde3eefc4e436eac22402671b8233006b64fb58e9c")
    require("∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)" in common,"Valid semantics differ")
    require(f"import {g}Closed" in final and len(re.findall(r"\bchecked"+g+r"\b",final))==2,"FinalSeven theorem mapping differs")
    closed=source[g+"Closed.lean"]
    require(f"theorem Higher.checked{g}" in closed and f"exact {g}.refutes _ (Q7.VReach.{g}Link.linkRoots h ori sub fit)" in closed,"closed theorem mapping differs")
    ms,mapping,nd,nl=parse_roots(source[g+"Roots.lean"],source[g+"Link.lean"])
    cnf,stats=export(ms); stats["visited_definitions"]=nd
    require(stats==a["cnf"],"CNF audit differs")
    require(nl==a["physical_bridge"]["root_link_terms"] and mapping==a["physical_bridge"]["leaf_proof_mapping"],"link coverage differs")
    with ns.output.open("xb") as f: f.write(cnf)
    print(json.dumps({"group":g,**stats,"historical_input":False,"solver_invoked":False},sort_keys=True))
if __name__=="__main__": main()
