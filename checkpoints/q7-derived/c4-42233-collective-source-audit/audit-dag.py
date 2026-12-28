#!/usr/bin/env python3
"""Measure exact structural shared DAG across existing public C4 proofs. No search, no kernel invocation.
Hashes are analysis identifiers only, not theorem evidence. Leaves retain their exact source.”
"""
import json,hashlib,re,subprocess,collections,sys,time
from pathlib import Path
R={x['key']:x for x in map(json.loads,open('conv/42233/verified.jsonl'))}
def h(x):return hashlib.blake2b(x,digest_size=16).digest()
def read(r):
 b=subprocess.check_output(['git','--git-dir=conv/candidates.git','cat-file','blob',r['blob']])
 assert hashlib.sha256(b).hexdigest()==r['sha256']
 return b.decode()
def split_tuple(s):
 assert s.startswith('⟨') and s.endswith('⟩'),s[:80]
 out=[];start=1;dep=0
 for i,c in enumerate(s[1:-1],1):
  if c in '(⟨[{':dep+=1
  elif c in ')⟩]}':dep-=1
  elif c==',' and dep==0:out.append(s[start:i].strip());start=i+1
 out.append(s[start:-1].strip());assert len(out)==4,len(out)
 return out
def parse_store(s,proof,canon,ctx):
 toks=re.findall(r'\(|\)|node|lf|\d+',s);i=0
 def rec(p):
  nonlocal i
  assert toks[i]=='(';i+=1;op=toks[i];i+=1
  if op=='node':
   ps=split_tuple(p);a=tuple(rec(x) for x in ps)
  else:
   assert op=='lf';v=int(toks[i]);i+=1
   mask=0;count=0
   while v and count<64:mask|=1<<(v&8191);v>>=13;count+=1
   a=(mask,h(b'ROOT'+ctx+canon(p)))
  assert toks[i]==')';i+=1
  return a
 t=rec(proof);assert i==len(toks)
 return t
def get(t,slot):
 while len(t)==4:
  t=t[slot%4];slot//=4
 return t
def measure(r,shared):
 s=read(r)
 if not r['resolutions']:return {'key':r['key'],'ops':0,'unique':0,'roots':0,'source':len(s.encode()),'data':0}
 ss=re.search(r'^private def s\d+ : Store4 := (.+)$',s,re.M)
 pp=re.search(r'^private def p\d+ : Prog := (.+)$',s,re.M)
 good=re.search(r'^  have good : Claims4 f s\d+ := (.+)$',s,re.M)
 assert ss and pp and good,r['key']
 head=s[s.index('\n')+1:ss.start()]
 head=re.sub(r'set_option maxRecDepth \d+ in\n$','',head)
 body=s[s.index('theorem OMA.solution'):];prefix=body[body.index('\n')+1:body.index('  have Z')]
 ctx=h(head.encode()+prefix.encode())
 env={};z_count=0
 def canon(t):
  return re.sub(r'\b(?:Z|u)\d+\b',lambda m:'$'+env[m[0]].hex(),t).encode()
 for v,expr in re.findall(r'^  have ((?:Z|u)\d+) := (.+)$',body,re.M):
  env[v]=h(canon(expr));z_count+=1
 t=parse_store(ss[1],good[1],canon,ctx);slots={};roots=set();acc=get(t,0)
 def readslot(k):
  if k not in slots:
   slots[k]=get(t,k);roots.add(slots[k][1])
  return slots[k]
 meta=re.search(r"^private theorem ok\d+ : \(runProg (\d+) \(evenMask (\d+)\)",s,re.M);assert meta,r["key"];depth=int(meta[1]);ops=0;unique=0;even=(4**int(meta[2])-1)//3
 # Verify exact packed word contents and resolution count; original per-file word hash can also be checked.
 ws=[]
 for d,v in re.findall(r'ReplayFast\.packedGroup (\d+) (0x[0-9a-f]+)',pp[1]):
  n=int(v,16)
  for _ in range(4*(1<<int(d))):ws.append(n&((1<<60)-1));n>>=60
  assert n==0
 assert hashlib.sha256(b''.join(w.to_bytes(8,'little') for w in ws)).hexdigest()==r['orderedWordsSHA256'],r['key']
 for w in ws:
  for shift in [0,15,30,45]:
   tok=(w>>shift)&32767;op=tok&3;k=tok>>2
   if op:assert k<4**depth,(r["key"],k,depth)
   if op==1:acc=readslot(k)
   elif op==2:
    b=readslot(k);x,y=acc[0],b[0];m=x&(y>>1)&even
    if m:p=m&-m;mask=(x^p)|(y^(p*2))
    else:
     m=(x>>1)&y&even
     if m:p=m&-m;mask=(y^p)|(x^(p*2))
     else:mask=x|y
    tag=h(b'RES'+acc[1]+b[1]);acc=mask,tag;ops+=1
    if tag not in shared:unique+=1;shared.add(tag)
   elif op==3:slots[k]=acc
 assert ops==r['resolutions'] and acc[0]==0,(r['key'],ops,r['resolutions'],acc[0])
 return dict(key=r['key'],ops=ops,unique=unique,roots=len(roots),source=len(s.encode()),data=len(ss[1])+len(pp[1])+len(good[1]),physical_signature=ctx.hex(),z=z_count)
def work(prefix):
 shared=set();rows=[]
 for k,r in R.items():
  if k.startswith(prefix) and r['subgoals']==0:rows.append(measure(r,shared))
 return dict(prefix=prefix,leaves=len(rows),old_ops=sum(r['ops'] for r in rows),unique_ops=sum(r['unique'] for r in rows),root_facts_sum=sum(r['roots'] for r in rows),source_bytes=sum(r['source'] for r in rows),data_bytes=sum(r['data'] for r in rows),physical_signatures=len(set(r.get('physical_signature') for r in rows if r['ops'])),rows=rows)
if __name__=='__main__':
 for prefix in sys.argv[1:]:
  x=work(prefix);print(json.dumps(x),flush=True)
