#!/usr/bin/env python3
"""Read-only exact archival dependency/format audit. No SAT and no Lean.
Usage: python3 audit_collective_bank.py /path/to/R7-compact /path/to/DIRECT-EMPTY-AUDIT.json /path/to/exactR7.cnf /path/to/exactR7.lrat
Requires numpy solely for per-target bitset counts (not proof code).
"""
from pathlib import Path
from array import array
import json, math, hashlib, collections, heapq, sys
import numpy as np
bank, audited, cnf, lrat = map(Path,sys.argv[1:])
sha=lambda p:hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
assert sha(cnf)=='b3f7eb0bdbd740628b4f218d60b65139f7fc97c3e5eb1bd1ba91352e2d73e9e5'
assert sha(lrat)=='ee6b458682f9f8d18de2a944841e623295f9070f4bc99cf306ad84dc9585fa6c'
m=json.load((bank/'meta.json').open());d=json.load(audited.open());N=m['nodes'];base=m['base']
assert (N,base,m['goal'])==(6092982,53916,6092981)
L,R,P=(array('I')for _ in range(3))
pins={'left':'e1303ac35200edf87aa8591df8fbf350c70fb8fa6e5a49904572ce00264afd10','right':'f22fec7a4ef2b951c0a3c5d1701f9668b873551187a23d36a35d7ba1c2cab1f0','pivot':'d04803c5af6655a49c6073a9dd617deda2841312988240b65fce513459dddb58'}
for a,k in ((L,'left'),(R,'right'),(P,'pivot')):
 assert sha(bank/k)==pins[k]==m['sha256'][k]
 with (bank/k).open('rb') as f:a.fromfile(f,N)
ids=d['learned_bank_ids'];assert len(ids)==52 and len(set(ids))==52
# Actual earlier-bank dependency closure via 52-bit exact reachability labels.
uses=array('Q',[0])*N;last=array('I',[0])*N;rootfreq=array('I',[0])*base
for j,i in enumerate(ids):uses[i]|=1<<j;last[i]=N
nodes=0
for i in range(N-1,base-1,-1):
 x=uses[i]
 if not x:continue
 nodes+=1
 for v in (L[i],R[i]):
  assert v<i;uses[v]|=x
  if v<base:rootfreq[v]+=1
  if not last[v]:last[v]=i
a=np.frombuffer(uses,dtype=np.uint64)
rows=[]
for j,i in enumerate(ids):
 bit=np.uint64(1)<<np.uint64(j)
 rows.append([i,int(np.count_nonzero(a[base:]&bit)),int(np.count_nonzero(a[1:base]&bit))])
shared=int(np.count_nonzero(a[base:]==2**52-1))
commonroots=int(np.count_nonzero(a[1:base]==2**52-1))
# Exact liveness-safe index assignment; same operation topology as verified Store4.
# Root slots even, immutable; mutable slots odd, smallest released slot. No output
# token rewrite or kernel-verification claim; measure source data budget only.
rids=sorted((i for i in range(1,base) if uses[i]),key=lambda i:(-rootfreq[i],i));slots=array('i',[-1])*N
for j,i in enumerate(rids):slots[i]=2*j
freq=collections.Counter();free=[];nextslot=1;prior=0;maxslot=max(slots[:base]);loads=stores=0
for i in range(base,N):
 if not uses[i]:continue
 l,r=L[i],R[i]
 if prior==l:other=r
 elif prior==r:other=l
 else:
  assert slots[l]>=0
  freq[slots[l]*4+1]+=1;loads+=1;other=r
 assert slots[other]>=0;freq[slots[other]*4+2]+=1
 for v in set((l,r)):
  if v>=base and last[v]==i and slots[v]>=0:heapq.heappush(free,slots[v]);slots[v]=-1
 if last[i]==i+1 and uses[i+1] and i in (L[i+1],R[i+1]):pass
 else:
  if free:k=heapq.heappop(free)
  else:k=nextslot;nextslot+=2
  slots[i]=k;maxslot=max(maxslot,k);freq[k*4+3]+=1;stores+=1
 prior=i
assert all(slots[i]>=0 for i in ids)
n=sum(freq.values());bits=collections.Counter()
for k,c in freq.items():bits[k.bit_length()]+=c
# Huffman coding bit-length category only; not proposed Lean source or proven decoder.
dep=collections.Counter();h=[(c,[k]) for k,c in bits.items()]
while len(h)>1:
 h.sort();(x,k),(y,l)=h[:2];h=h[2:]
 for j in k+l:dep[j]+=1
 h.append((x+y,k+l))
b=sum(c*(k-1+dep[k])for k,c in bits.items())
out=dict(bank_members=52,union_binary_steps=nodes,common_all_binary_steps=shared,common_roots=commonroots,individual_dependency_counts=rows,roots=len(rids),loads=loads,stores=stores,omitted_stores=nodes-stores,token_count=n,max_slot=maxslot,token_bit_histogram=bits,fixed_18bit_hex_chars=math.ceil(n*18/4),fixed_hex_ideal_512KiB_files=math.ceil(n*18/4/524288),var3_payload_hex=sum(c*max(1,math.ceil(k.bit_length()/3))for k,c in freq.items()),var7_payload_hex=sum(c*2*max(1,math.ceil(k.bit_length()/7))for k,c in freq.items()),huffman_bitlength_category_bits=b,huffman_bitlength_hex_chars=math.ceil(b/4),huffman_category_ideal_files=math.ceil(b/4/524288),disclaimer='Data-only size estimates exclude all actual Lean theorem source, root bank, interfaces and resource caps.')
# Direct positive-RUP equal-mask alias audit, preserving exact earlier equality.
def mask(s):return sum(1<<(2*abs(x)+(x<0))for x in set(s))
first={};canon=array('I',[0]);rid=array('I');off=array('I',[0]);refs=array('I');ix=array('i',[-1]);dups=0
with cnf.open() as f:
 n,m0=map(int,next(f).split()[2:])
 for i,line in enumerate(f,1):
  v=mask(map(int,line.split()[:-1]));c=first.setdefault(v,i);canon.append(c);ix.append(-1)
assert len(canon)==m0+1
rootdups=m0-len(first);old=m0;changed=0
for line in lrat.open('rb'):
 s=line.split()
 if s[1]==b'd':continue
 i=int(s[0]);j=s.index(b'0');v=mask(map(int,s[1:j]));q=list(map(int,s[j+1:-1]));assert q and min(q)>0 and max(q)<i and i>old
 if i>=len(canon):canon.extend([0]*(i+1-len(canon)));ix.extend([-1]*(i+1-len(ix)))
 c=first.setdefault(v,i);canon[i]=c;dups+=(c!=i)
 rr=[canon[x]for x in q];assert all(0<x<i for x in rr);changed+=sum(x!=y for x,y in zip(rr,q))
 ix[i]=len(rid);rid.append(i);refs.extend(rr);off.append(len(refs));old=i
assert first[0]==canon[old]
seen=bytearray(len(canon));seen[canon[old]]=1;aa=hh=0
for j in reversed(range(len(rid))):
 i=rid[j]
 if seen[i]:
  aa+=1;rr=refs[off[j]:off[j+1]];hh+=len(rr)
  for x in rr:seen[x]=1
out['equal_mask_rup_rewire']=dict(rootduplicates=rootdups,learnedduplicates=dups,rewritten_hints=changed,old_reachable_adds=262048,old_hints=6420319,new_reachable_adds=aa,new_hints=hh,new_roots=sum(seen)-aa)
print(json.dumps(out,indent=2))
