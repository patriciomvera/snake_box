#!/usr/bin/env python3
'''Source-only next exact U25 chronological transition, shared theorem-only append bank + balanced representative. No solver/checker.'''
import pathlib,json,re,hashlib,math,os
# Required inputs: exact archived trace ZIP, audited plan, accepted first-path sources, and public U25 helper directory. No network or solver.
import sys
payload=json.loads(''.join(x.rstrip('\n')for x in iter(sys.stdin.readline,'END\n'))); TRACE=pathlib.Path('/workspace/scratch/756ef7190fc4/U19-exact-original-18077073521.zip')
#!/usr/bin/env python3
'''Exact chronological RUP bank planning, no solving.'''
import gzip,zipfile,collections,json,hashlib,pathlib,itertools
z=zipfile.ZipFile(TRACE)
def bits(xs):return tuple(sorted({2*abs(x)+(x<0) for x in xs}))
roots=[bits(map(int,l.split()[:-1])) for l in z.read("U20a19-NEW-certified-roots.cnf").decode().splitlines()[1:]]
orig={};sha=hashlib.sha256()
for l in gzip.GzipFile(fileobj=z.open("U20a19-NEW.lrat.gz")):
    sha.update(l);a=l.split()
    if not a or a[1]==b"d":continue
    j=a.index(b"0",1);ix=int(a[0]);orig[ix]=(bits(map(int,a[1:j])),tuple(map(int,a[j+1:-1])))
assert sha.hexdigest()=="beeb01cb5f372ea91e4eea6f551f112b5b6a5f2307b8dc7b7dddf05abb0deef2"
need=set();stack=[129314]
while stack:
    i=stack.pop()
    if i in need:continue
    need.add(i)
    if i in orig:stack.extend(orig[i][1])
nodes=[(i,*orig[i]) for i in sorted(need&orig.keys())]
rids=sorted(need-orig.keys());assert len(nodes)==100737 and len(rids)==3320
data={i:roots[i-1] for i in rids}; data.update({i:m for i,m,h in nodes})
last={i:0 for i in data}
for n,(i,_,h) in enumerate(nodes,1):
    for x in h:last[x]=n
last[129314]=len(nodes)+1
def bank(c):
    return sorted((i for i in data if (i<=3579 or i<=nodes[c-1][0] if c else i<=3579) and last[i]>c),key=lambda i:(data[i],i))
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

H=lambda x:hashlib.sha256(x).hexdigest();ns=lambda s:'OMA.R_'+s.replace('.','_');imp=lambda s:'import OMAReductions.R_'+s.replace('.','_');opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 900000000 in\n'
# Reuse exact V7 local decoder, literal packing and finite-page routing helpers, but do not run first-transition generator.
v7=payload['helper'];exec(v7[v7.index('def decode(rows):'):v7.index('prev=base;prevBank=rootNs;')])

plan=payload['plan'];parent_text=payload['parentSource'];assert H(parent_text.encode())==payload['parentSHA']
def generate(parent_text,prev,hn,a,b,c):
 target=prev+'.H'+str(hn);r=target+'.R1';N=ns(r)
 stmt=re.search(r'^def H'+str(hn)+r' : Prop :=\n(.*?)\n^(?:def H2 : Prop|set_option)',parent_text,re.S|re.M)[1]
 inBank=re.search(r'Classical.choose ([^ )]*u19Bank'+str(a)+r')',stmt)[1];outBank=re.search(r'Classical.choose ([^ )]*u19Bank'+str(c)+r')',stmt)[1]
 inids=bank(a);midids=bank(b);outids=bank(c)
 for cut,bs in [(a,inids),(b,midids),(c,outids)]:
  row=next(x for x in plan['cuts']if x['cut']==cut);assert len(bs)==row['count'] and H(','.join(map(str,bs)).encode())==row['idsSHA']
  pages=[pack([data[i] for i in bs[j:j+64]])for j in range(0,len(bs),64)];assert sum(map(len,pages))==row['packedBytes'] and len(pages)==row['pages'];assert [r for q in pages for r in unpack(q)]==[data[i] for i in bs]
 witness='u19Bank'+str(b);newBank=N+'.'+witness;s=imp(prev)+'\nimport Mathlib\nnamespace '+N+'\n'+opt+f'theorem {witness} : ∃ b : Nat → Nat, b = {decode(midids)} := ⟨_,rfl⟩\n'
 s+=f'def H1 : Prop :=\n∀ f : Nat → Bool, ({valid(inBank,len(inids))}) → {valid(newBank,len(midids))}\ndef H2 : Prop :=\n∀ f : Nat → Bool, ({valid(newBank,len(midids))}) → {valid(outBank,len(outids))}\n'
 s+=opt+f'theorem main : H1 → H2 → {ns(prev)}.H{hn} := by\n  intro h1 h2 f h\n  exact h2 f (h1 f h)\nend {N}\n'
 assert len(s.encode())<524288 and len(r+'.lean')<=255
 return dict(file='reductions/'+r+'.lean',source=s,sha256=H(s.encode()),bytes=len(s.encode()),inputCut=a,midpoint=b,outputCut=c,parentTarget=target,parentSHA=H(parent_text.encode()),bank=next(x for x in plan['cuts']if x['cut']==b))
prev=pathlib.Path(payload['parentFile']).stem;assert decode(bank(5412)) in parent_text
a=generate(parent_text,prev,2,5412,6520,8500)
b=generate(a['source'],pathlib.Path(a['file']).stem,1,5412,5986,6520)
assert b['parentSHA']==a['sha256']
print(json.dumps({'roots':[a,b],'priorFifthSeal':'d4d20fba18199742d1633d7383cc19c241c85270','sixthTransition':{'input':5412,'output':5986,'rows':5986-5412,'hints':sum(len(h)for _,_,h in nodes[5412:5986])}}))
