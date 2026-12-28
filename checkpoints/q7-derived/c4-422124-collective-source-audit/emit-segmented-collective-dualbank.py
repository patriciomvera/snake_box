#!/usr/bin/env python3
"""Exact conditional DAG bank for an existing genuine binary parent.
No search or Lean run. Root hashes are graph IDs only; actual Lean proof terms and
explicit soundness theorem accompany every stored clause. Verify masks/members.
"""
import runpy,hashlib,json,re,sys,collections,subprocess
from pathlib import Path
M=runpy.run_path(str(Path(__file__).with_name('audit-segmented-dag.py')));R=M['R'];read=M['read'];split_tuple=M['split_tuple'];h=M['h']
key=sys.argv[1];out=Path(__file__).parent/('collective-dualbank-'+key);out.mkdir(exist_ok=True)
parent=read(R[key]);src=[read(R[key+i]) for i in '12']
branch=re.search(r'by_cases (h\w+) : f (\d+)\n  · exact g2',parent);assert branch
split_n=int(branch[2]);split_h='h'+str(split_n);target=re.search(r'theorem main : H1 → H2 → (.*?) := by',parent)[1]
N=217;EVEN=(4**N-1)//3
def res(x,y):
 m=x&(y>>1)&EVEN
 if m:b=m&-m;return (x^b)|(y^(b*2))
 m=(x>>1)&y&EVEN
 if m:b=m&-m;return (y^b)|(x^(b*2))
 return x|y
def decode(v):
 mask=0;nn=0
 while v and nn<64:mask|=1<<(v&8191);v>>=13;nn+=1
 assert not v
 return mask
def encode(mask):
 bits=[];z=mask
 while z:b=z&-z;bits.append(b.bit_length()-1);z^=b
 v=sum(b<<(13*i)for i,b in enumerate(bits));assert decode(v)==mask
 return min(str(v),hex(v),key=len)
def extract(s,r):
 ss=re.search(r'^private def s\d+ : Store4 := (.+)$',s,re.M);pp=re.search(r'^private def p\d+ : Prog := (.+)$',s,re.M);segments=re.findall(r'^private def prog(\d+) : Prog := (.+)$',s,re.M)
 good=re.search(r'^  have good : Claims4 f s\d+ := (.+)$',s,re.M);assert ss and (pp or segments) and good
 meta=re.search(r'finish_target (\d+) (\d+)',s);assert meta and int(meta[2])==N;originalDepth=int(meta[1])
 head=s[:ss.start()];head=re.sub(r'set_option maxRecDepth \d+ in\n$','',head)
 tail=s[s.index('theorem endpointIff'):s.index('theorem OMA.solution')];tail=re.sub(r'set_option maxHeartbeats 64000000 in\nset_option maxRecDepth 25000 in\n$','',tail)
 body=s[s.index('theorem OMA.solution'):];prefix=body[body.index('\n')+1:body.index('  have Z')]
 zs={};us={};env={};canonical_seen={};dep={}
 def digest(t):
  b=re.sub(r'\b(?:Z|u)\d+\b',lambda m:'$'+env[m[0]].hex(),t).encode();q=h(b)
  if q in canonical_seen:assert canonical_seen[q]==b
  canonical_seen[q]=b
  return q,b
 def deps(t):
  ds=set(re.findall(r'\bh\d+\b',t))
  for v in re.findall(r'\b(?:Z|u)\d+\b',t):ds|=dep[v]
  return ds
 for v,expr in re.findall(r'^  have ((?:Z|u)\d+) := (.+)$',body,re.M):
  dig,b=digest(expr);dep[v]=deps(expr);env[v]=dig
  (zs if v.startswith('Z') else us)[v]=expr
 allnodes={};roots={};toks=re.findall(r'\(|\)|node|lf|\d+',ss[1]);i=0
 def parse(p):
  nonlocal i
  assert toks[i]=='(';i+=1;op=toks[i];i+=1
  if op=='node':a=tuple(parse(x)for x in split_tuple(p))
  else:
   assert op=='lf';enc=toks[i];i+=1;mask=decode(int(enc));dg,c=digest(p);id=b'r'+h(b'ROOT'+dg+mask.to_bytes(64,'little'))
   q={'mask':mask,'term':p,'canon':c.hex(),'deps':sorted(deps(p))}
   if id in roots:assert all(q[k]==roots[id][k] for k in ["mask","canon","deps"])
   else:roots[id]=q
   a=id
  assert toks[i]==')';i+=1
  return a
 tree=parse(good[1]);assert i==len(toks)
 def root(k):
  t=tree
  while isinstance(t,tuple):t=t[k%4];k//=4
  return t
 slots={};acc=root(0);ops=0
 def get(k):return slots.get(k,root(k))
 def mask(id):return (roots[id] if id.startswith(b'r') else allnodes[id])['mask']
 segments=segments if segments else [('0',pp[1])]
 for ix,(segid,expr) in enumerate(segments):
  assert int(segid)==ix;ws=[int(v,16)for v in re.findall(r'0x[0-9a-f]+',expr)]
  acc=get(0)
  for w in ws:
   for sh in [0,15,30,45]:
    tok=(w>>sh)&32767;op=tok&3;k=tok>>2
    if op:assert k<4**originalDepth
    if op==1:acc=get(k)
    elif op==2:
     b=get(k);a=acc;m=res(mask(a),mask(b));id=b'n'+h(b'RES'+a+b);z={'a':a,'b':b,'mask':m}
     if id in allnodes:assert allnodes[id]==z
     else:allnodes[id]=z
     acc=id;ops+=1
    elif op==3:slots[k]=acc
  if ix+1<len(segments):
   delta=re.search(r'^private def delta'+str(ix)+r' : List \(Nat × Nat\) := \[(.*)\]$',s,re.M);assert delta
   carries={}
   for k,w in re.findall(r'\((\d+),(\d+)\)',delta[1]):
    k=int(k);v=get(k);assert mask(v)==decode(int(w));carries[k]=v
   assert ('private def bank'+str(ix)+' : Store4 := carry4 '+str(originalDepth)+' '+re.search(r'^private def (s\d+) : Store4',s,re.M)[1]+' delta'+str(ix))in s
   slots=carries
 assert ops==r['resolutions'] and mask(acc)==0
 return dict(head=head,tail=tail,prefix=prefix,zs=zs,us=us,env=env,dep=dep,canonical_seen=canonical_seen,roots=roots,nodes=allnodes,final=acc,intro=re.search(r'^  intro h[^\n]+$',body,re.M)[0],ops=ops)
A,B=[extract(s,R[key+i])for s,i in zip(src,'12')];assert A['head'].split('\n',1)[1]==B['head'].split('\n',1)[1] and A['prefix']==B['prefix'] and A['tail']==B['tail']
for d,b in A['canonical_seen'].items():
 if d in B['canonical_seen']:assert b==B['canonical_seen'][d]
for id in set(A['nodes'])&set(B['nodes']):assert A['nodes'][id]==B['nodes'][id]
for id in set(A['roots'])&set(B['roots']):assert all(A['roots'][id][k]==B['roots'][id][k] for k in ['mask','canon','deps'])
def closure(g,outputs,stop=set()):
 seen=set();stack=list(outputs)
 while stack:
  id=stack.pop()
  if id in seen or id in stop:continue
  seen.add(id)
  if id in g['nodes']:x=g['nodes'][id];stack.extend([x['a'],x['b']])
  else:assert id in g['roots']
 return seen
ac=closure(A,[A['final']]);bc=closure(B,[B['final']]);common=ac&bc&set(A['nodes'])
boundary=set()
for g,cl in [(A,ac),(B,bc)]:
 for id in cl&set(g['nodes'])-common:
  x=g['nodes'][id]
  boundary|={z for z in [x['a'],x['b']] if z in common}
assert boundary
cc=closure(A,boundary);assert cc&set(A['nodes'])<=common
for id in cc&set(A['roots']):assert split_h not in A['roots'][id]['deps']
def emit(g,outputs,stop={}):
 reached=closure(g,outputs,set(stop));rn=sorted((reached&set(g['roots']))|set(stop))
 nd=[id for id in g['nodes'] if id in reached and id not in stop];assert rn
 def m(id):return (stop[id] if id in stop else g['roots'][id] if id in g['roots'] else g['nodes'][id])['mask']
 terms={id:(stop[id]['term'] if id in stop else g['roots'][id]['term']) for id in rn};root_slots={};initial={}
 padid=min(rn,key=lambda id:len(encode(m(id)))+len(terms[id]));
 def tree(ids,path=0,depth=0,residue=0):
  if len(ids)==1:
   id=ids[0];root_slots[id]=4*path+residue;initial[4*path+residue]=m(id);return '(lf '+encode(m(id))+')',terms[id]
  c=(len(ids)+3)//4;parts=[ids[i:i+c] for i in range(0,len(ids),c)]
  while len(parts)<4:parts.append([ids[0]])
  ts=[]
  for j,sub in enumerate(parts):
   if j*c>=len(ids):ts.append(('(lf '+encode(m(padid))+')',terms[padid]))
   else:ts.append(tree(sub,path+j*4**depth,depth+1,residue))
  return '(node '+' '.join(x[0]for x in ts)+')','⟨'+','.join(x[1]for x in ts)+'⟩'
 nn=(len(rn)+1)//2;tr,pr=tree(rn[:nn]);pad='(lf '+encode(m(padid))+')';padp=terms[padid];tr2,pr2=tree(rn[nn:],residue=2) if rn[nn:] else (pad,padp);tr='(node '+tr+' '+pad+' '+tr2+' '+pad+')';pr='⟨'+','.join([pr,padp,pr2,padp])+'⟩'
 last={}
 for j,id in enumerate(nd):
  x=g['nodes'][id];last[x['a']]=j;last[x['b']]=j
 for id in outputs:last[id]=len(nd)
 live=dict(root_slots);free=[];nextslot=1;vals=dict(initial);acc=initial[0];tokens=[];maxslot=max(vals);maxlive=0
 def use(id,op):
  nonlocal acc
  k=live[id];assert vals[k]==m(id)
  tokens.append(4*k+op)
  acc=vals[k] if op==1 else res(acc,vals[k])
 for j,id in enumerate(nd):
  x=g['nodes'][id];a,b=x['a'],x['b'];M=m(id)
  if acc==m(a) and b in live:use(b,2)
  elif acc==m(b) and a in live and res(acc,m(a))==M:use(a,2)
  else:use(a,1);use(b,2)
  assert acc==M
  for z in set([a,b]):
   if z in g['nodes'] and z not in stop and last[z]==j and z in live:free.append(live.pop(z))
  nx=g['nodes'][nd[j+1]] if j+1<len(nd) else None
  onlynext=last.get(id)==j+1 and nx and ((nx['a']==id and nx['b']!=id)or(nx['b']==id and nx['a']!=id and res(M,m(nx['a']))==m(nd[j+1])))
  if last.get(id) is not None and not onlynext:
   k=free.pop() if free else nextslot
   if k==nextslot:nextslot+=4
   live[id]=k;vals[k]=M;tokens.append(4*k+3);maxslot=max(maxslot,k);maxlive=max(maxlive,len(live)-len(root_slots))
 slots={id:live[id]for id in outputs};assert maxslot<8192 and all(vals[k]==m(id) for id,k in slots.items())
 depth=1
 while 4**depth<=maxslot:depth+=1
 tokens += [0]*(-len(tokens)%16);words=[sum(tokens[i+j]<<(15*j)for j in range(4))for i in range(0,len(tokens),4)]
 groups=[];decoded=[];i=0
 while i<len(words):
  d=min(6,((len(words)-i)//4).bit_length()-1);n=4<<d;num=sum(words[i+j]<<(60*j)for j in range(n));groups.append('(ReplayFast.packedGroup '+str(d)+' 0x'+format(num,'x')+')');z=num
  for j in range(n):decoded.append(z&((1<<60)-1));z>>=60
  assert z==0;i+=n
 assert decoded==words
 # Independent numeric replay checking every operation and every final slot, not proof acceptance.
 vf=dict(initial);va=vf[0];nres=0
 for w in decoded:
  for sh in [0,15,30,45]:
   tok=(w>>sh)&32767;op=tok&3;k=tok>>2
   if op==1:va=vf[k]
   elif op==2:va=res(va,vf[k]);assert va==m(nd[nres]);nres+=1
   elif op==3:vf[k]=va
 assert nres==len(nd) and all(vf[k]==m(id) for id,k in slots.items())
 def join(g):
  if not g:return '(w 0 0 0 0)'
  if len(g)==1:return g[0]
  i=len(g)//2;return '(q '+join(g[:i])+' '+join(g[i:])+')'
 return dict(store=tr,proof=pr,program=join(groups),depth=depth,outputs=slots,ops=len(nd),roots=len(rn),maxslot=maxslot,maxlive=maxlive,root_ids=rn)
C=emit(A,sorted(boundary));boundary_list=sorted(boundary);stop={id:{'mask':A['nodes'][id]['mask'],'term':'(B '+str(i)+')'}for i,id in enumerate(boundary_list)}
# supply only precise boundary outputs used by each branch, avoiding unrelated hypotheses
outs=[]
for g,cl in [(A,ac),(B,bc)]:
 used=set()
 for id in cl&set(g['nodes'])-common:
  x=g['nodes'][id];used|={z for z in [x['a'],x['b']]if z in stop}
 outs.append(emit(g,[g['final']],{id:stop[id]for id in used}))
Z=dict(A['zs'])
for v,expr in B['zs'].items():
 if v in Z:assert Z[v]==expr
 else:Z[v]=expr
commonU={v for v in A['us'] if v in B['us'] and A['env'][v]==B['env'][v] and split_h not in A['dep'][v]}
for id in C['root_ids']:
 assert set(re.findall(r'\bu\d+\b',A['roots'][id]['term']))<=commonU
intro=A['intro'].replace(' '+split_h,'');assert intro==B['intro'].replace(' '+split_h,'')
header=parent.split('\n',1)[0]+'\n'+A['head'].split('\n',1)[1]
if 'def packedGroup' not in header:
 decoder='''def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))
'''
 assert header.count('end ReplayFast')==1;header=header.replace('end ReplayFast',decoder+'\nend ReplayFast')

def data(label,g):
 return ('set_option maxRecDepth 524288 in\nprivate def s'+label+' : Store4 := '+g['store'].replace('(node ','(n4 ').replace('(lf ','(l ')+'\n'
 'set_option maxRecDepth 524288 in\nprivate def p'+label+' : Prog := '+g['program']+'\n')
lst='['+','.join('('+str(C['outputs'][id])+','+encode(A['nodes'][id]['mask'])+')'for id in boundary_list)+']'
txt=header+'private abbrev n4 := ReplayFast.Store4.node\nprivate abbrev l := ReplayFast.lf\n'+data('Shared',C)+'private def commonOut : List (Nat × Nat) := '+lst+'\n'
txt+=('set_option maxRecDepth 524288 in\nset_option maxHeartbeats 2000000000 in\nprivate theorem commonOk : (fits4 (runProg '+str(C['depth'])+' (evenMask 217) (sShared,get4 sShared 0) pShared).1 commonOut) = true := by rfl\n')
for label,g in zip(['Neg','Pos'],outs):
 txt+=data(label,g)+'set_option maxRecDepth 524288 in\nset_option maxHeartbeats 2000000000 in\nprivate theorem ok'+label+' : (runProg '+str(g['depth'])+' (evenMask 217) (s'+label+',get4 s'+label+' 0) p'+label+').2 = 0 := by rfl\n'
txt+=A['tail']+"""
theorem readAllFits {f : Nat → Bool} {s : Store4} {a : List (Nat × Nat)}
    (valid : Good4 f s) (ok : fits4 s a = true) {d : Nat}
    (hd : Sat f (mkLits 64 d)) : ∀ i, Sat f (mkLits 64 ((a.getD i (0,d)).2)) := by
  induction a with
  | nil => intro i; exact hd
  | cons p tl ih =>
    rcases p with ⟨j,w⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    intro i
    cases i with
    | zero =>
      change Sat f (mkLits 64 w)
      rw [← ok.1]
      exact valid j
    | succ i => exact ih ok.2 i

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : """+target+' := by\n'+A['prefix']
used_Z=set(re.findall(r'\bZ\d+\b',' '.join([C['proof']]+[g['proof'] for g in outs]+list(A['us'].values())+list(B['us'].values()))));txt+='\n'.join('  have '+v+' := '+expr for v,expr in Z.items() if v in used_Z)+'\n'+intro+'\n'
txt+='\n'.join('  have '+v+' := '+expr for v,expr in A['us'].items() if v in commonU)+'\n'
txt+='  have sharedGood : Claims4 f sShared := '+C['proof']+'\n'
txt+='  have sharedFinal := (runProg_sound (st := (sShared, get4 sShared 0)) '+str(C['depth'])+' 217 (init4 sharedGood) ((init4 sharedGood) 0) pShared).1\n'
default=next(id for id in C['root_ids']);defaultmask=encode(A['roots'][default]['mask']);defaultterm=A['roots'][default]['term']
txt+='  have defaultValid : Sat f (mkLits 64 '+defaultmask+') := '+defaultterm+'\n'
txt+='  have B := readAllFits sharedFinal commonOk defaultValid\n'
txt+='  let occ := fun n : Nat => if n ≤ 128 then\n    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64\n   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val\n  by_cases '+split_h+' : occ '+str(split_n)+'\n'
for label,g,orig in [('Pos',outs[1],B),('Neg',outs[0],A)]:
 lines=['have '+v+' := '+expr for v,expr in orig['us'].items() if v not in commonU]
 lines+=['have good : Claims4 f s'+label+' := '+g['proof'],'exact refute (finish_target '+str(g['depth'])+' 217 (init4 good) p'+label+' ok'+label+')']
 txt+='  · '+lines[0]+'\n'+'\n'.join('    '+l for l in lines[1:])+'\n'
name='proofs/'+R[key]['target']+'.lean';f=out/name;f.parent.mkdir();f.write_text(txt)
summary=dict(status='STATIC CANDIDATE: NO KERNEL VERDICT',target=R[key]['target'],old_covered=[key,key+'1',key+'2'],source_sha256=hashlib.sha256(txt.encode()).hexdigest(),source_bytes=len(txt.encode()),old_ops=A['ops']+B['ops'],shared_ops=C['ops'],neg_ops=outs[0]['ops'],pos_ops=outs[1]['ops'],unique_ops=C['ops']+sum(x['ops'] for x in outs),boundary_count=len(boundary),shared_roots=C['roots'],branch_roots=[x['roots']for x in outs],root_depths=[C['depth']]+[x['depth']for x in outs],maxslots=[C['maxslot']]+[x['maxslot']for x in outs],conditional_split=split_n,common_U_count=len(commonU),old_source_sha=[R[key+i]['sha256']for i in ['', '1','2']],common_boundary_excludes_split=True,each_original_segment_source_and_carry_mask_verified=True,independent_replay_all_masks=True,output_clause_membership_explicit=True)
(out/'AUDIT.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary))
