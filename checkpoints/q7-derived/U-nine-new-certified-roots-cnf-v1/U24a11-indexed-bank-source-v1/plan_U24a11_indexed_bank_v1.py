#!/usr/bin/env python3
'''Exact chronological RUP bank planning, no solving.'''
import gzip,zipfile,collections,json,hashlib,pathlib,itertools
z=zipfile.ZipFile("U24a11-exact-new-LRAT-52361236499.zip")
assert z.testzip() is None
assert hashlib.sha256(pathlib.Path("U24a11-exact-new-LRAT-52361236499.zip").read_bytes()).hexdigest()=="e4920ce037077755063545aeed7b66f392a1e9f80c937d7acfd8390732a78617"
for line in z.read("receipt.sha256").decode().splitlines():
    h,f=line.split(maxsplit=1);assert hashlib.sha256(z.read(f.removeprefix("./"))).hexdigest()==h
def bits(xs):return tuple(sorted({2*abs(x)+(x<0) for x in xs}))
roots=[bits(map(int,l.split()[:-1])) for l in z.read("U24a11-NEW-certified-roots.cnf").decode().splitlines()[1:]]
orig={};sha=hashlib.sha256()
for l in gzip.GzipFile(fileobj=z.open("U24a11-NEW.lrat.gz")):
    sha.update(l);a=l.split()
    if not a or a[1]==b"d":continue
    j=a.index(b"0",1);ix=int(a[0]);orig[ix]=(bits(map(int,a[1:j])),tuple(map(int,a[j+1:-1])))
assert sha.hexdigest()=="bede3a9c1fde470e6237af36d74ca82c1b050bb2d6603fab6d1acf1760c879d1"
final=[i for i,(m,h) in orig.items() if not m];assert len(final)==1;final=final[0];need=set();stack=[final]
while stack:
    i=stack.pop()
    if i in need:continue
    need.add(i)
    if i in orig:stack.extend(orig[i][1])
nodes=[(i,*orig[i]) for i in sorted(need&orig.keys())]
rids=sorted(need-orig.keys());assert len(nodes)==130759 and len(rids)==3620
data={i:roots[i-1] for i in rids}; data.update({i:m for i,m,h in nodes})
last={i:0 for i in data}
for n,(i,_,h) in enumerate(nodes,1):
    for x in h:last[x]=n
last[final]=len(nodes)+1
def bank(c):
    return sorted((i for i in data if (i<=len(roots) or i<=nodes[c-1][0] if c else i<=len(roots)) and last[i]>c),key=lambda i:(data[i],i))
def varint(n):
    b=bytearray()
    while n>=128:b.append(n%128+128);n//=128
    b.append(n);return b
def pack(rows):
    buf=bytearray(); prev=()
    for cur in rows:
        j=0
        while j<min(len(prev),len(cur)) and prev[j]==cur[j]:j+=1
        buf.extend(varint(j));buf.extend(varint(len(cur)-j));last=cur[j-1] if j else 0
        for k in cur[j:]:buf.extend(varint(k-last));last=k
        prev=cur
    return bytes(buf)
def unpack(buf):
    v=0;sh=0;words=[]
    for b in buf:
        v+=(b&127)<<sh;sh+=7
        if b<128:words.append(v);v=sh=0
    assert sh==0
    it=iter(words);out=[];prev=[]
    for j in it:
        n=next(it);cur=prev[:j];k=cur[-1] if cur else 0
        for _ in range(n):k+=next(it);cur.append(k)
        out.append(tuple(cur));prev=cur
    return out
def stats(c):
    ids=bank(c); pages=[pack([data[i] for i in ids[j:j+64]]) for j in range(0,len(ids),64)]
    assert [r for b in pages for r in unpack(b)]==[data[i] for i in ids]
    return dict(cut=c,count=len(ids),packedBytes=sum(map(len,pages)),leanHexBytes=2*sum(map(len,pages)),idsSHA=hashlib.sha256(','.join(map(str,ids)).encode()).hexdigest(),pages=len(pages))
# Check ordered LRAT exact hint replay, then produce minimal cuts by total hints.
def rup(m,h):
    bad=set(m)
    for pos,x in enumerate(h):
        cl=data[x]; u=[k for k in cl if k not in bad]
        if not u:return pos+1
        assert len(u)==1,(m,h,x,u)
        bad.add(u[0]^1)
    raise AssertionError("no conflict")
for i,m,h in nodes:
    assert all(x<i for x in h)
    assert rup(m,h)==len(h) and all(x>0 for x in h)
# 16k hints per leaf within measured 15.8k pilot-scale; do not yet dispatch.
cuts=[0];n=0
for j,(i,m,h) in enumerate(nodes,1):
    if n+len(h)>16000:cuts.append(j-1);n=0
    n+=len(h)
cuts.append(len(nodes))
meta=[stats(c) for c in cuts]
out=dict(traceSHA=sha.hexdigest(),rootCount=len(rids),adds=len(nodes),hintCount=sum(len(h) for i,m,h in nodes),cuts=meta,leafCount=len(cuts)-1,rootPackedBytes=meta[0]['packedBytes'],peakBank=max(x['count'] for x in meta),maxBankLeanHexBytes=max(x['leanHexBytes'] for x in meta),maxTransitionHints=max(sum(len(h) for i,m,h in nodes[a:b]) for a,b in zip(cuts,cuts[1:])))
# Balanced binary reduction hierarchy: bank at each genuine split.
def hierarchy(a,b):
    if b-a==1:return {'kind':'proof','input':cuts[a],'output':cuts[b]}
    m=(a+b)//2
    return {'kind':'reduction','mid':cuts[m],'input':cuts[a],'output':cuts[b],'children':[hierarchy(a,m),hierarchy(m,b)]}
out['hierarchy']=hierarchy(0,len(cuts)-1)
pathlib.Path('U24a11-indexed-bank-plan-v1.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k not in ('cuts','hierarchy')})
