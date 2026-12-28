#!/usr/bin/env python3
"""U20a19 exact chronological indexed bank plan, adapted from U25 planner.
No solver, no path search, no projection, no Lean. Existing ordered LRAT only.
"""
import array,collections,gzip,hashlib,heapq,json,math,pathlib,sys,zipfile
zpath=pathlib.Path(sys.argv[1]); out=pathlib.Path(sys.argv[2])
def sha(b):return hashlib.sha256(b).hexdigest()
def streamsha(f):
    h=hashlib.sha256()
    for b in iter(lambda:f.read(1<<20),b''):h.update(b)
    return h.hexdigest()
with zpath.open('rb') as f:assert streamsha(f)=="64a30e1e65c7c719786d4e9b4dc25b428b9670abea73a6e9aef6d31d4172afb1"
def bits(xs):
    raw=[2*abs(x)+(x<0) for x in xs]; assert all(1<i<8192 for i in raw)
    return tuple(sorted(set(raw)))
def word(m):
    assert len(m)<=64 and all(1<i<8192 for i in m)
    w=sum(k<<(13*j) for j,k in enumerate(m));v=w;rev=[]
    while v:rev.append(v%8192); v//=8192
    assert tuple(rev)==m;return w
with zipfile.ZipFile(zpath) as z:
    cb=z.read("U20a19-NEW-certified-roots.cnf")
    assert sha(cb)=="9737addd80db4b3b65379f48d44e140b3c90bf66a2f4a4c0fe6c124eb984cbe8"
    roots=[bits(map(int,l.split()[:-1])) for l in cb.decode().splitlines()[1:]]
    assert len(roots)==3579
    orig={}; raw=hashlib.sha256(); lastid=len(roots)
    for l in gzip.GzipFile(fileobj=z.open("U20a19-NEW.lrat.gz")):
        raw.update(l);a=l.split()
        if not a or a[1]==b"d":continue
        j=a.index(b"0",1);ix=int(a[0]);m=bits(map(int,a[1:j]));h=tuple(map(int,a[j+1:-1]))
        assert ix>lastid and all(0<x<ix for x in h);lastid=ix;orig[ix]=(m,h)
    assert raw.hexdigest()=="beeb01cb5f372ea91e4eea6f551f112b5b6a5f2307b8dc7b7dddf05abb0deef2"
    empty=129314
    assert not orig[empty][0]
need=set();stack=[empty]
while stack:
    i=stack.pop()
    if i in need:continue
    need.add(i)
    if i in orig:stack.extend(orig[i][1])
nodes=[(i,*orig[i]) for i in sorted(need&orig.keys())]
rids=sorted(need-orig.keys());assert len(nodes)==100737 and len(rids)==3320
assert sum(len(h) for i,m,h in nodes)==2667320
data={i:roots[i-1] for i in rids};data.update({i:m for i,m,h in nodes})
last={i:0 for i in data}
for n,(i,_,h) in enumerate(nodes,1):
    for x in h:last[x]=n
last[empty]=len(nodes)+1
# Exact same bank order as U25: lexicographic sorted bit tuple, then original clause ID.
def bank(c):
    upper=nodes[c-1][0] if c else len(roots)
    return sorted((i for i in data if i<=upper and last[i]>c),key=lambda i:(data[i],i))
def varint(n):
    b=bytearray()
    while n>=128:b.append(n%128+128);n//=128
    b.append(n);return b
def pack(rows):
    buf=bytearray();prev=()
    for cur in rows:
        j=0
        while j<min(len(prev),len(cur)) and prev[j]==cur[j]:j+=1
        buf.extend(varint(j));buf.extend(varint(len(cur)-j));k=cur[j-1] if j else 0
        for x in cur[j:]:buf.extend(varint(x-k));k=x
        prev=cur
    return bytes(buf)
def unpack(buf):
    v=0;sh=0;words=[]
    for b in buf:
        v+=(b&127)<<sh;sh+=7
        if b<128:words.append(v);v=sh=0
    assert sh==0
    it=iter(words);res=[];prev=[]
    for j in it:
        n=next(it);cur=prev[:j];k=cur[-1] if cur else 0
        for _ in range(n):k+=next(it);cur.append(k)
        res.append(tuple(cur));prev=cur
    return res
def pages(ids):return [pack([data[i] for i in ids[j:j+64]]) for j in range(0,len(ids),64)]
def stats(c,ids):
    ps=pages(ids)
    assert [r for p in ps for r in unpack(p)]==[data[i] for i in ids]
    return dict(cut=c,count=len(ids),packedBytes=sum(map(len,ps)),leanHexBytes=2*sum(map(len,ps)),idsSHA=sha(','.join(map(str,ids)).encode()),rowsSHA=sha(''.join(','.join(map(str,data[i]))+'\n' for i in ids).encode()),pageSHA=[sha(p) for p in ps],pages=len(ps))
# Recheck every retained learned clause against exact ordered antecedents.
early=0
for i,m,h in nodes:
    bad=set(m); conflict=False
    for n,x in enumerate(h):
        u=[k for k in data[x] if k not in bad]
        if not u:
            early+=n+1<len(h);conflict=True;break
        assert len(u)==1,(i,x,len(u));bad.add(u[0]^1)
    assert conflict,(i,"no conflict")
cuts=[0];total=0
for j,(i,m,h) in enumerate(nodes,1):
    assert len(h)<=16000
    if total+len(h)>16000:cuts.append(j-1);total=0
    total+=len(h)
cuts.append(len(nodes));assert cuts==sorted(set(cuts))
meta=[];trans=[];oldids=bank(0);rootids=oldids.copy();meta.append(stats(0,oldids))
for a,b in zip(cuts,cuts[1:]):
    newids=bank(b);newstat=stats(b,newids);meta.append(newstat)
    slots={i:j for j,i in enumerate(oldids)};free=[];nextslot=len(slots);rows=[];hints=0
    for n,(i,m,hh) in enumerate(nodes[a:b],a+1):
        refs=[slots[x] for x in hh];code=sum(v<<(15*j) for j,v in enumerate(refs));v=code
        for r in refs:assert v%32768==r;v//=32768
        assert v==0
        for x in set(hh):
            if last[x]==n:heapq.heappush(free,slots.pop(x))
        slot=heapq.heappop(free) if free else nextslot
        if slot==nextslot:nextslot+=1
        slots[i]=slot
        rows.append((slot,word(m),len(hh),code));hints+=len(hh)
    assert set(slots)==set(newids) and nextslot<32768
    oslots=[slots[i] for i in newids]
    assert [data[i] for i in newids]==[data[next(k for k,v in slots.items() if v==j)] for j in oslots] if len(oslots)<20 else True
    program=',\n'.join(f"⟨{s},{hex(w)},{n},{hex(c)}⟩" for s,w,n,c in rows).encode()
    outpages=[sum(x<<(15*j) for j,x in enumerate(oslots[i:i+64])) for i in range(0,len(oslots),64)]
    assert [((w>>(15*j))&32767) for k,w in enumerate(outpages) for j in range(min(64,len(oslots)-64*k))]==oslots
    depth=math.ceil(math.log(max(nextslot,2),4))
    trans.append(dict(input=a,output=b,adds=b-a,hints=hints,slotCount=nextslot,depth=depth,programBytes=len(program),programSHA=sha(program),outputSlotsSHA=sha(','.join(map(str,oslots)).encode()),outputPackedHexBytes=sum(len(hex(x))-2 for x in outpages),inputBankHexBytes=meta[-2]['leanHexBytes'],outputBankHexBytes=newstat['leanHexBytes']))
    oldids=newids
assert bank(len(nodes))==[empty]
def hierarchy(a,b):
    if b-a==1:return dict(kind='proof',input=cuts[a],output=cuts[b])
    m=(a+b)//2
    return dict(kind='reduction',mid=cuts[m],input=cuts[a],output=cuts[b],children=[hierarchy(a,m),hierarchy(m,b)])
rootpages=pages(rootids)
res=dict(schema="q7.U20a19.chronological-indexed-bank-plan.v1",traceSHA=raw.hexdigest(),cnfSHA=sha(cb),rootCount=len(rootids),adds=len(nodes),hintCount=sum(len(h) for i,m,h in nodes),earlyConflictAdds=early,emptyId=empty,cuts=meta,transitions=trans,leafCount=len(trans),midpointCount=len(trans)-1,rootPackedBytes=meta[0]['packedBytes'],peakBank=max(x['count'] for x in meta),maxBankLeanHexBytes=max(x['leanHexBytes'] for x in meta),maxTransitionHints=max(t['hints'] for t in trans),maxProgramBytes=max(t['programBytes'] for t in trans),maxSlots=max(t['slotCount'] for t in trans),maxEstimatedEncodedPayload=max(t['programBytes']+t['inputBankHexBytes']+t['outputPackedHexBytes'] for t in trans),hierarchy=hierarchy(0,len(cuts)-1),rootBank=dict(ids=rootids,packedPages=[p.hex() for p in rootpages],pageSHA=[sha(p) for p in rootpages],rowsSHA=meta[0]['rowsSHA'],idsSHA=meta[0]['idsSHA']))
out.write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps({k:v for k,v in res.items() if k not in ('cuts','transitions','hierarchy','rootBank')}))
