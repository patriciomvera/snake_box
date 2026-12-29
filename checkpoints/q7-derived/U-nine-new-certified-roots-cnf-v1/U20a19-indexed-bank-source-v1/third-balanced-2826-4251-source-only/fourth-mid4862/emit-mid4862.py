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
plan=payload['plan'];a0,b0=plan['cuts'][3]['cut'],plan['cuts'][4]['cut'];assert (a0,b0)==(4251,4862);rootids=bank(a0);outids=bank(b0);assert len(rootids)==3486 and len(outids)==3579;old=len(rootids);local=nodes[a0:b0];ids=rootids+[i for i,m,h in local];ix={i:j for j,i in enumerate(ids)};assert len(ix)==len(ids)
for c in (a0,b0):
    ids0=bank(c); row=next(x for x in plan['cuts'] if x['cut']==c)
    assert H(','.join(map(str,ids0)).encode())==row['idsSHA']
    pages=[pack([data[i] for i in ids0[j:j+64]]) for j in range(0,len(ids0),64)]
    assert sum(map(len,pages))==row['packedBytes'] and len(pages)==row['pages']
    assert [r for b in pages for r in unpack(b)]==[data[i] for i in ids0]

parent_text=payload['parentSource'];assert H(parent_text.encode())==payload['parentSHA'];prev=pathlib.Path(payload['parentFile']).stem;target=prev+'.H2';r=target+'.R1';N=ns(r)
stmt=re.search(r'^def H2 : Prop :=\n(.*?)\n^set_option',parent_text,re.S|re.M)[1];assert 'u19Bank4251' in stmt and 'u19Bank5412' in stmt
inBank=re.search(r'Classical.choose ([^ )]*u19Bank4251)',stmt)[1];outBank=re.search(r'Classical.choose ([^ )]*u19Bank5412)',stmt)[1]
assert decode(rootids) in parent_text
newBank=N+'.u19Bank4862';s=imp(prev)+'\nimport Mathlib\nnamespace '+N+'\n'+opt+f'theorem u19Bank4862 : ∃ b : Nat → Nat, b = {decode(outids)} := ⟨_,rfl⟩\n'
s+=f'def H1 : Prop :=\n∀ f : Nat → Bool, ({valid(inBank,len(rootids))}) → {valid(newBank,len(outids))}\ndef H2 : Prop :=\n∀ f : Nat → Bool, ({valid(newBank,len(outids))}) → {valid(outBank,3666)}\n'
s+=opt+f'theorem main : H1 → H2 → {ns(prev)}.H2 := by\n  intro h1 h2 f h\n  exact h2 f (h1 f h)\nend {N}\n'
assert len(s.encode())<524288 and len(r+'.lean')<=255
print(json.dumps({'file':'reductions/'+r+'.lean','source':s,'sha256':H(s.encode()),'bytes':len(s.encode()),'inputCut':a0,'outputCut':b0,'parentTarget':target,'parentSHA':payload['parentSHA'],'bank4251ExactDecoder':True,'bank4862':next(x for x in plan['cuts']if x['cut']==4862),'rows':len(local),'hints':sum(len(h)for _,_,h in local),'priorThirdSeal':'f7dc800e112c8de5aba984e9e50447ea2c98ea12'}))
