"""Offline source conversion of the four C4 odd donor certificates.
Place Q7-four-A.zip, Q7-four-B.zip and Q7-four-C.zip in a private bank directory.
python -B static4.py BANK OUT 4222 4221 4223 42241
Use fresh OUT outside the repository. Never commit generated certificate data.
No solver, no elaborator command in generated Lean. The independent modules
require a modular delivery decision before official submission.
"""
from pathlib import Path
import io, hashlib, json, lzma, re, sys, zipfile
from array import array
from trace4 import sha, graph

here = Path(__file__).resolve().parent
bank, out = map(lambda x:Path(x).resolve(),sys.argv[1:3])
if not __debug__ or out.is_relative_to(here.parents[3]):
    raise SystemExit("Use checked Python outside the repository")
cases = json.loads((here/"four.json").read_text())
pins = dict(zip(("4221","4222","4223","42241"),(
"51d3350bd8d26f72759d1fa770d55cfc7004e53912cfaafcbdcbb48259c79be9",
"ca9dfd431d26c0df915a1cd862bd7cd6b8e9a9f5ec2a4f935cdc10df41108cc8",
"d13c4ea093b36ee524c68399a9f573894127040d9201d9d6fd9938a87bc03c86",
"6d307dbd6eacfc2730b265f50f9a879a2917334c624e41562b9e4760ebe7e634")))
def convert(k):
    info=cases[k]
    code=info["code"]
    d=out/k
    d.mkdir(parents=True,exist_ok=False)
    ns="Cert"+code
    key="Q7-"+code+".zip"
    files=[]
    for f in bank.glob("Q7-four-?.zip"):
        with zipfile.ZipFile(f) as z:
            if key in z.namelist():
                files.append(z.read(key))
    assert len(files)==1
    with zipfile.ZipFile(io.BytesIO(files[0])) as z:
        for item in z.read("SOURCE.sha256").decode().splitlines():
            h,n=item.split()
            assert hashlib.sha256(z.read(n)).hexdigest()==h
        for n in ("p.cnf","trim.log","root_ids","PARTS.sha256"):
            (d/n).write_bytes(z.read(n))
        (d/"p.lrat").write_bytes(lzma.decompress(z.read("p.lrat.xz")))
    assert sha(d/"p.lrat")==pins[k] and sha(d/"PARTS.sha256")==info["manifest"]
    src=(here/f"Bridge{k}.lean").read_text()
    definitions=dict(re.findall(r'^def (Roots[LR]*) \(f : Nat → Bool\) : Prop := (.+)$',src,re.M))
    def projection(name):
        return re.sub(r'\b(Roots[LR]+) f\b',lambda m:'('+projection(m[1])+')',definitions[name])
    assert list(map(int,re.findall(r"Valid f (\d+)",projection("Roots"))))==[int(s.split()[1]) for s in (d/"root_ids").read_text().splitlines()]
    start=src.index("namespace "+ns+"\ndef Valid")
    stop=src.index("end "+ns,src.index("def Roots (f",start))+len("end "+ns)
    base="Seed"+code
    rootbody=src[start:stop]
    (d/(base+".lean")).write_text("import Std\n"+rootbody+"\n")
    basevals,masks,A,B,K,vis,goal,roots=graph(d,d)
    assert goal==info["goal"] and len(roots)==info["roots"]
    count=array("I",[0])*len(A)
    for i in range(len(basevals),len(A)):
        if vis[i]:
            count[A[i]]+=1
            count[B[i]]+=1
    name=base
    no=0
    size=0
    parts=[]
    seq=[]
    def flush():
        nonlocal no,name,size
        if not parts:return
        no+=1
        nxt=f"P{code}x{no:04d}"
        body=f"import {name}\nnamespace {ns}\n"+"".join(parts)+f"end {ns}\n"
        assert len(body.encode())<=524288
        dest=d/(nxt+".lean")
        dest.write_text(body)
        seq.append((dest.name,sha(dest)))
        name=nxt
        parts.clear()
        size=0
    def emit(s):
        nonlocal size
        n=len(s.encode())
        if size+n>524000:flush()
        parts.append(s)
        size+=n
    emit("theorem rr (k : Nat) {f : Nat → Bool} {a b : Nat} (x : Valid f a) (y : Valid f b) : Valid f ((a ^^^ pos k) ||| (b ^^^ neg k)) := resolve f a b k x y\n")
    def declare(i,m,term):
        emit(f"theorem n{i} (f : Nat → Bool) (h : Roots f) : Valid f {m} := {term}\n")
    def tree(lo,hi,path):
        if hi==lo+1:
            i,m=roots[lo]
            declare(i,m,path)
        else:
            mid=(lo+hi)//2
            tree(lo,mid,path+".1")
            tree(mid,hi,path+".2")
    tree(0,len(roots),"h")
    flush()
    def term(i,top=False):
        if not top and (i<len(basevals) or count[i]!=1):return f"(n{i} f h)"
        a,b,p=A[i],B[i],K[i]
        assert 0<a<i and 0<b<i and masks[i]==((masks[a]^(1<<(2*p)))|(masks[b]^(2<<(2*p))))
        return f"(rr {p} {term(a)} {term(b)})"
    for i in range(len(basevals),len(A)):
        if vis[i] and count[i]!=1:
            declare(i,masks[i],term(i,True))
    emit(f"theorem refutes (f : Nat → Bool) (h : Roots f) : False := empty f (n{goal} f h)\n")
    flush()
    masks.close()
    final=src[:start]+src[stop:]
    final=final.replace("import Std","import "+name,1)
    tgt=src.split("def ",1)[1].split(" : Prop :=")[0]
    final+=f"\ntheorem discharge{code} : {tgt} := bridge{code} {ns}.refutes\n#print axioms discharge{code}\n"
    dest=d/("Discharge"+code+".lean")
    dest.write_text(final)
    manifest=[(base+".lean",sha(d/(base+".lean")))]+seq+[(dest.name,sha(dest))]
    (d/"STATIC.sha256").write_text("".join(h+"  "+n+"\n" for n,h in manifest))
    print(k,goal,len(manifest),sum((d/n).stat().st_size for n,h in manifest),flush=True)
for k in sys.argv[3:]:convert(k)


