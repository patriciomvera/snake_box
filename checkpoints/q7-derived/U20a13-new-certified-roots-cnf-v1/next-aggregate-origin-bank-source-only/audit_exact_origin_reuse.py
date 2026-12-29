#!/usr/bin/env python3
'''Exact chronological RUP bank planning, no solving.'''
import gzip,zipfile,collections,json,hashlib,pathlib,itertools
z=zipfile.ZipFile("q7-U20a13-NEW-LRAT-52361236499.zip")
def bits(xs):return tuple(sorted({2*abs(x)+(x<0) for x in xs}))
roots=[bits(map(int,l.split()[:-1])) for l in z.read("U20a13-NEW-certified-roots.cnf").decode().splitlines()[1:]]
orig={};sha=hashlib.sha256()
for l in gzip.GzipFile(fileobj=z.open("U20a13-NEW.lrat.gz")):
    sha.update(l);a=l.split()
    if not a or a[1]==b"d":continue
    j=a.index(b"0",1);ix=int(a[0]);orig[ix]=(bits(map(int,a[1:j])),tuple(map(int,a[j+1:-1])))
assert sha.hexdigest()=="b981b743406c374de75024d2c9c3f9a92ec80e325ef2f4ac53ad80c06da29a52"
need=set();stack=[308152]
while stack:
    i=stack.pop()
    if i in need:continue
    need.add(i)
    if i in orig:stack.extend(orig[i][1])
nodes=[(i,*orig[i]) for i in sorted(need&orig.keys())]
rids=sorted(need-orig.keys());assert len(nodes)==231986 and len(rids)==3492
data={i:roots[i-1] for i in rids}; data.update({i:m for i,m,h in nodes})
last={i:0 for i in data}
for n,(i,_,h) in enumerate(nodes,1):
    for x in h:last[x]=n
last[308152]=len(nodes)+1
def bank(c):
    return sorted((i for i in data if (i<=3628 or i<=nodes[c-1][0] if c else i<=3628) and last[i]>c),key=lambda i:(data[i],i))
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

import pathlib,json,re,hashlib,math
H=lambda x:hashlib.sha256(x).hexdigest();ns=lambda s:'OMA.R_'+s.replace('.','_');imp=lambda s:'import OMAReductions.R_'+s.replace('.','_');opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 900000000 in\n'
def decode(rows):
 pages=[pack([data[i]for i in rows[j:j+64]])for j in range(0,len(rows),64)];assert [r for b in pages for r in unpack(b)]==[data[i]for i in rows]
 def branch(a,b):
  if b-a==1:return '(0x%x,%d)'%(int.from_bytes(pages[a],'little'),len(pages[a]))
  m=(a+b)//2;return f'(if page<{m} then {branch(a,m)} else {branch(m,b)})'
 return '''(fun j : Nat =>
    let page := j/64
    let k := j%%64
    let pair : Nat × Nat := if page<%d then %s else (0,0)
    let words := ((List.range pair.2).foldl (fun (s : Nat × Nat × List Nat) i =>
      let (v,pow,rev) := s
      let x := (pair.1 >>> (8*i)) &&& 255
      if x<128 then (0,1,(v+pow*x)::rev) else (v+pow*(x%%128),128*pow,rev)) (0,1,[])).2.2.reverse
    let st := words.foldl (fun (s : Nat × Nat × List Nat × List Nat × List Nat) x =>
      let (mode,left,prev,cur,out) := s
      if mode=0 then (1,0,prev,prev.take x,out)
      else if mode=1 then
        if x=0 then (0,0,cur,[],(cur.foldl (fun m k=>m ||| (1 <<< k)) 0)::out)
        else (2,x,prev,cur,out)
      else
        let cur := cur++[cur.getLastD 0+x]
        if left=1 then (0,0,cur,[],(cur.foldl (fun m k=>m ||| (1 <<< k)) 0)::out)
        else (2,left-1,prev,cur,out)) (0,0,[],[],[])
    st.2.2.2.2.reverse[k]?.getD 0)'''%(len(pages),branch(0,len(pages)))
def valid(b,n):return f'∀ i<{n}, ∃ k, ((Classical.choose {b}) i : Nat).testBit k = true ∧ f (k/2) = (k%2 == 0)'
def word(i):return sum(k<<(13*j)for j,k in enumerate(data[i]))
def val(w):
 m=0
 while w:m|=1<<(w%8192);w//=8192
 return m
def mask(i):return sum(1<<k for k in data[i])
def fmt(xs,f):return '['+', '.join(f(x)for x in xs)+']'
def packed_ref(name,refs,bits):
 assert all(0<=r<1<<bits for r in refs)
 ps=[refs[j:j+64]for j in range(0,len(refs),64)];ints=[sum(r<<(bits*k)for k,r in enumerate(p))for p in ps]
 assert [((ints[j//64]>>(bits*(j%64)))&((1<<bits)-1))for j in range(len(refs))]==refs
 def go(a,b):
  if b-a==1:return hex(ints[a])
  m=(a+b)//2;return f'(if page<{m} then {go(a,m)} else {go(m,b)})'
 return f'def {name} (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<{len(ps)} then {go(0,len(ps))} else 0; (w >>> ({bits}*(i%64))) &&& {(1<<bits)-1}\n'
def paged(prefix,start,end,decl):
 starts=list(range(start,end,64));pp=[opt+decl(j,min(64,end-j))for j in starts]
 def dispatch(a,b,t):
  if b-a==1:
   j=starts[a];return [' '*t+f'have h := {prefix}Pg{j} ⟨i-{j},by omega⟩',' '*t+f'rw [show {j}+(i-{j})=i by omega] at h',' '*t+'exact h']
  m=(a+b)//2;l=dispatch(a,m,t+2);r=dispatch(m,b,t+2);return [' '*t+f'by_cases hh{starts[m]} : i<{starts[m]}',' '*t+'· '+l[0].lstrip(),*l[1:],' '*t+'· '+r[0].lstrip(),*r[1:]]
 return '\n'.join(pp),'\n'.join(dispatch(0,len(starts),2))


a,b=5379,8867
ins=bank(a);outs=bank(b);steps=nodes[a:b]
assert len(ins)==3909 and len(outs)==4460
canon={};alias={};duproots=0;duprows=0;origHints=0;uniqueHints=0;dupHints=0
for ix in ins:
 m=data[ix]
 if m in canon:duproots+=1
 else:canon[m]=ix
 alias[ix]=canon[m]
known=set(ins);selected=[];stat=[]
for i,m,hs in steps:
 assert all(h in known for h in hs)
 origHints+=len(hs);bad=mask(i)
 for n,h in enumerate(hs):
  u=mask(h)&~bad
  if not u:assert n==len(hs)-1;break
  assert u&(u-1)==0;bad|=1<<((u.bit_length()-1)^1)
 else:raise AssertionError('no conflict')
 if m in canon:
  duprows+=1;dupHints+=len(hs)
 else:
  canon[m]=i;selected.append((i,m,tuple(alias[h] for h in hs)));uniqueHints+=len(hs)
 alias[i]=canon[m];known.add(i)
assert all(x in known and data[alias[x]]==data[x] for x in outs)
# Keep original exact order, canonicalizing only proven equal mask IDs.
seen=set(canon[m] for m in [data[i] for i in ins]);assert all(i in seen for i in set(alias[x] for x in ins))
for i,m,hs in selected:
 assert all(h in seen for h in hs)
 bad=mask(i)
 for n,h in enumerate(hs):
  u=mask(h)&~bad
  if not u:assert n==len(hs)-1;break
  assert u&(u-1)==0;bad|=1<<((u.bit_length()-1)^1)
 else:raise AssertionError('no conflict remap')
 seen.add(i)
assert all(alias[x] in seen for x in outs)
def packet_stats(steps,cap,maxRows):
 pk=[];q=[];hc=0
 for i,m,h in steps:
  if q and (hc+len(h)>cap or len(q)>=maxRows):
   pk.append(q);q=[];hc=0
  q.append((i,m,h));hc+=len(h)
 if q:pk.append(q)
 counts=[];rootsCount=collections.Counter();old=set(ins)
 for q in pk:
  rowids={i for i,m,h in q};seeds={x for i,m,h in q for x in h if x not in rowids};rootsCount.update(seeds&old);counts.append(dict(rows=len(q),hints=sum(len(h)for i,m,h in q),seeds=len(seeds),originalSeeds=len(seeds&old)))
 return dict(packets=len(pk),totalSeedRefs=sum(x['seeds']for x in counts),distinctOriginalSeedRefs=len(rootsCount),repeatedOriginalSeedRefs=sum(rootsCount.values())-len(rootsCount),maxSeeds=max(x['seeds']for x in counts),maxHints=max(x['hints']for x in counts),maxRows=max(x['rows']for x in counts),packetStats=counts)
stats=dict(interval=[a,b],inputRows=len(ins),outputRows=len(outs),originalAdds=len(steps),originalHints=origHints,duplicateInputMasks=duproots,duplicateDerivedMasks=duprows,duplicateRupHintsElided=dupHints,canonicalAdds=len(selected),canonicalHints=uniqueHints,outputDistinctMasks=len(set(data[i]for i in outs)),original900=packet_stats(steps,900,200),canonical900=packet_stats(selected,900,200),original1800=packet_stats(steps,1800,400),canonical1800=packet_stats(selected,1800,400),canonicalAllOutputMasksExact=True,canonicalAllOrderedHintMasksExact=True)
print(json.dumps(stats))
