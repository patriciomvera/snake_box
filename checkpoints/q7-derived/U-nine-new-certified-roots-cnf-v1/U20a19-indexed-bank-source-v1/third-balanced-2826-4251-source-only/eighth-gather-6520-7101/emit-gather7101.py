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

# Genuine cut7101 root, one exact chronological append witness per bounded packet.
prev=pathlib.Path(payload['parentFile']).stem;target=prev+'.H2';r=target+'.R1';N=ns(r)
a,b,c=6520,7101,8500
stmt=re.search(r'^def H2 : Prop :=\n(.*?)\n^set_option',parent_text,re.S|re.M)[1]
inBank=re.search(r'Classical.choose ([^ )]*u19Bank6520)',stmt)[1];outBank=re.search(r'Classical.choose ([^ )]*u19Bank8500)',stmt)[1]
inids=bank(a);midids=bank(b);outids=bank(c);old=len(inids);local=nodes[a:b];ids=inids+[i for i,_,_ in local];ix={i:j for j,i in enumerate(ids)};assert len(ix)==len(ids)
for cut,bs in [(a,inids),(b,midids),(c,outids)]:
 row=next(x for x in plan['cuts']if x['cut']==cut);assert len(bs)==row['count'] and H(','.join(map(str,bs)).encode())==row['idsSHA']
 pages=[pack([data[i]for i in bs[j:j+64]])for j in range(0,len(bs),64)];assert sum(map(len,pages))==row['packedBytes'] and len(pages)==row['pages'];assert [row for p in pages for row in unpack(p)]==[data[i]for i in bs]
packets=[];start=0;nh=0
for i,(_,_,hh) in enumerate(local):
 if i>start and (i-start>=400 or nh+len(hh)>1800):packets.append((start,i));start=i;nh=0
 nh+=len(hh)
packets.append((start,len(local)))
s=imp(prev)+'\nimport Mathlib\nnamespace '+N+'\n';states=[inBank];counts=[old];records=[]
for q,(x,y) in enumerate(packets,1):
 fresh='u19Fresh'+str(q);state='u19State'+str(q);fids=[i for i,_,_ in local[x:y]];cnt=old+x
 s+=f'{opt}theorem {fresh} : ∃ b : Nat → Nat, b = {decode(fids)} := ⟨_,rfl⟩\n{opt}theorem {state} : ∃ b : Nat → Nat, b = (fun i => if i<{cnt} then (Classical.choose {states[-1]}) i else (Classical.choose {fresh}) (i-{cnt})) := ⟨_,rfl⟩\n'
 states.append(N+'.'+state);counts.append(old+y);records.append(dict(packet=q,range=[a+x,a+y],hints=sum(len(h)for _,_,h in local[x:y]),fresh=len(fids)))
assert counts[-1]==len(ids)
refs=[ix[i]for i in midids];assert all(0<=j<len(ids) and ids[j]==i and data[ids[j]]==data[i] for i,j in zip(midids,refs))
# Ref packed exact roundtrip, mod guard is logically sufficient; no outside assumption.
ref=packed_ref('u19Ref',refs,13).split(':= ',1)[1].strip()
s+=f'{opt}theorem u19Ref7101 : ∃ b : Nat → Nat, b = (fun i : Nat => ({ref}) % {len(ids)}) := ⟨_,rfl⟩\n'
s+=f'{opt}theorem u19Bank7101 : ∃ b : Nat → Nat, b = (fun i : Nat => (Classical.choose {states[-1]}) ((Classical.choose u19Ref7101) i)) := ⟨_,rfl⟩\n'
new=N+'.u19Bank7101'
s+=f'def H1 : Prop := ∀ f : Nat → Bool, ({valid(inBank,old)}) → {valid(states[-1],len(ids))}\ndef H2 : Prop := ∀ f : Nat → Bool, ({valid(new,len(midids))}) → {valid(outBank,len(outids))}\n'
s+=opt+f'''theorem main : H1 → H2 → {ns(prev)}.H2 := by
  intro h1 h2 f hf
  have hv := h1 f hf
  apply h2 f
  intro i hi
  rw [Classical.choose_spec u19Bank7101]
  apply hv
  rw [Classical.choose_spec u19Ref7101]
  exact Nat.mod_lt _ (by decide)
end {N}
'''
assert len(s.encode())<=524288 and len(r+'.lean')<=255
audit=dict(status='SOURCE_ONLY_OPTIMIZED_GATHER_ROOT_NO_RUNTIME',parentTarget=target,parentSHA=H(parent_text.encode()),sourceSHA=H(s.encode()),bytes=len(s.encode()),inputCut=a,midpoint=b,outputCut=c,inputRows=old,midRows=len(midids),appendRows=len(ids),inherited=sum(i<old for i in refs),fresh=sum(i>=old for i in refs),rows=len(local),hints=sum(len(h)for _,_,h in local),packets=records,orderedIDAndMaskEquality=True,exactRefSHA=H(','.join(map(str,refs)).encode()),modulus=len(ids),maxRef=max(refs),refPackRoundtrip=True,states=states,counts=counts,expectedMapLeavesRemoved=4,expectedMapSplitRemoved=1,sourceFile='reductions/'+r+'.lean')
print(json.dumps({'audit':audit,'source':s,'refOrdinals':refs}))
