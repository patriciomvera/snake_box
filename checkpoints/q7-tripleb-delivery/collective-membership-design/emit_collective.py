#!/usr/bin/env python3
"""Source-only collective membership pack from exact existing sibling Store4 certificates.
No new solver, preserve exact physical premise/old reduction branches, no checker execution.
"""
import re,sys,pathlib,json,hashlib,heapq,collections
sys.path.insert(0,'..')
from decode import decode,res,parse_tree,read_bits,flatten_program,sha
from split import encode,layer_fix,proof_hyps
def splitpair(s):
 assert s.startswith('⟨') and s.endswith('⟩')
 dep=0
 for i,c in enumerate(s[1:-1],1):
  if c in '⟨([':dep+=1
  elif c in '⟩)]':dep-=1
  elif c==','and dep==0:return s[1:i],s[i+1:-1]
 raise ValueError('no exact pair')
def physical_root_terms(s,d):
 block=s[s.index('namespace TripleBLeaf'):s.index('end TripleBLeaf')]
 st={}
 for name,body in re.findall(r'^private def (st[A-Z]+) : Replay.Store := (.+)$',block,re.M):st[name]=parse_tree(body,st)
 b={name:term.strip()for name,term in re.findall(r'^private theorem b([A-Z]+) [^\n]+ :=\n  (.+)$',block,re.M)}
 assert {'st'+x for x in b}==set(st)
 terms={}
 def walk(t,proof,slot,level):
  if t[0]=='leaf':
   assert proof.startswith('(')and proof.endswith(')'),proof[:100]
   for j in range(1<<(2*d['depth']-level)):terms[slot+(j<<level)]=(t[1],proof)
   return
  a,c=splitpair(proof);walk(t[1],a,slot,level+1);walk(t[2],c,slot+(1<<level),level+1)
 for name,t in st.items():
  path=name[2:];slot=sum((c=='R')<<i for i,c in enumerate(path));walk(t,b[path],slot,len(path))
 out={}
 for i,x in enumerate(d['nodes']):
  if i not in d['live']or 'root_slot'not in x:continue
  m,term=terms[x['root_slot']];assert m==x['mask'];out.setdefault(m,term)
 return out
def bitword(m):
 pos=[]
 while m:
  q=m&-m;pos.append(q.bit_length()-1);m^=q
 assert 0<len(pos)<=16 and max(pos)<2048
 w=sum(p<<(11*i)for i,p in enumerate(pos));assert read_bits(w)==sum(1<<p for p in pos)
 return '0x'+format(w,'x')
def expr_tree(entries):
 # LSB-first recursive tree, compact repeated padding root.
 if all(e==entries[0]for e in entries):
  mask,pr=entries[0];return '(leaf '+bitword(mask)+')',pr
 a,pa=expr_tree(entries[0::2]);b,pb=expr_tree(entries[1::2]);return f'(.fork {a} {b})',f'⟨{pa},{pb}⟩'
def root_bank(entries,depth):
 assert len(entries)<=4**depth and entries
 padded=entries+[entries[0]]*(4**depth-len(entries))
 emit=['namespace TripleBCollective','open Wedge CertH7 Q7.OrbitH7 Replay','def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)']
 # Stable prefix-depth five packets keep typechecking bounded.
 def packet(path,ids):
  if len(path)==5:
   st,b=expr_tree(ids);nm=''.join(path)
   emit.extend([f'private def st{nm} : Replay.Store := {st}','set_option maxRecDepth 65536 in','set_option maxHeartbeats 90000000 in',f'private theorem b{nm} {{p : Wedge.Path}} {{d t}} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) st{nm} :=\n  {b}'])
   return 'st'+nm,'(b'+nm+' h)'
  a,pa=packet(path+'L',ids[0::2]);b,pb=packet(path+'R',ids[1::2]);return f'(.fork {a} {b})',f'⟨{pa},{pb}⟩'
 st,b=packet('',padded)
 emit.extend([f'def s0 : Store := {st}','set_option maxRecDepth 65536 in','set_option maxHeartbeats 90000000 in','theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=\n  '+b])
 return '\n'.join(emit)+'\n'
def compile_multi(nodes,live,goals,depth):
 steps=[i for i,x in enumerate(nodes)if i in live and 'parents'in x]
 roots=[i for i in sorted(live)if 'parents'not in nodes[i]]
 # Bit-reversed root slots cluster padding in the LSB-first Store tree.
 root_slots={i:int(f'{j:0{2*depth}b}'[::-1],2) for j,i in enumerate(roots)}
 slots=dict(root_slots);used=set(slots.values());free=[i for i in range(min(4**depth,8192))if i not in used];heapq.heapify(free);last={}
 for si,i in enumerate(steps):
  for a in nodes[i]['parents']:last[a]=si
 for i in goals:last[i]=len(steps)
 toks=[];acc=roots[0];maxslot=max(root_slots.values())+1
 for si,i in enumerate(steps):
  a,b=nodes[i]['parents'];av,bv,w=nodes[a]['mask'],nodes[b]['mask'],nodes[i]['mask']
  assert res(av,bv,MASK)[0]==w
  if acc==a:toks.append((slots[b]<<2)|2)
  elif acc==b and res(bv,av,MASK)[0]==w:toks.append((slots[a]<<2)|2)
  else:toks.extend([(slots[a]<<2)|1,(slots[b]<<2)|2])
  acc=i
  for j in set((a,b)):
   if last[j]==si and j in slots:heapq.heappush(free,slots.pop(j))
  assert i in last
  only_next=False
  if last[i]==si+1 and si+1<len(steps):
   nxt=nodes[steps[si+1]];a1,b1=nxt['parents'];other=b1 if a1==i else a1
   only_next=(a1==i and b1!=i)or(b1==i and a1!=i and res(nodes[i]['mask'],nodes[other]['mask'],MASK)[0]==nxt['mask'])
  if not only_next:
   assert free
   x=heapq.heappop(free);slots[i]=x;toks.append((x<<2)|3);maxslot=max(maxslot,x+1)
 outslots=[slots[i]for i in goals]
 expr=encode(toks);rt=flatten_program(expr);store={j:nodes[i]['mask']for i,j in root_slots.items()};acc=store[0];actual=0
 for t in rt:
  tag=t&3;i=t>>2
  if tag==0:assert t==0;continue
  assert i<8192
  if tag==1:acc=store[i]
  elif tag==2:acc=res(acc,store[i],MASK)[0];actual+=1
  else:store[i]=acc
 assert actual==len(steps)and [store[i]for i in outslots]==[nodes[i]['mask']for i in goals]
 return expr,outslots,roots,maxslot,actual,root_slots
cfg=json.loads(pathlib.Path('smallest-input.json').read_text());parent=pathlib.Path('smallest-parent.lean').read_text()
src=[(pathlib.Path('samples')/(sha(k.encode())[:20]+'.lean')).read_text()for k in cfg['children']]
headers=[s[:s.index('namespace TripleBLeaf')].split('\n',1)[1]for s in src];assert len(set(headers))==1
d=[decode(s)for s in src];assert len({(x['n'],x['mask'])for x in d})==1;MASK=d[0]['mask'];N=d[0]['n']
termmap={}
for s,z in zip(src,d):
 for m,p in physical_root_terms(s,z).items():termmap.setdefault(m,p)
roots=sorted(termmap);intern={m:i for i,m in enumerate(roots)};nodes=[{'mask':m}for m in roots];goals=[]
for z in d:
 mp={}
 for i,x in enumerate(z['nodes']):
  if i not in z['live']:continue
  m=x['mask']
  if m in intern:mp[i]=intern[m];continue
  assert 'parents'in x;a,b=(mp[j]for j in x['parents']);assert res(nodes[a]['mask'],nodes[b]['mask'],MASK)[0]==m
  mp[i]=intern[m]=len(nodes);nodes.append({'mask':m,'parents':(a,b)})
 goals.append(mp[z['goal_id']])
live=set();todo=list(goals)
while todo:
 q=todo.pop()
 if q in live:continue
 live.add(q);todo.extend(nodes[q].get('parents',()))
depth=6
try:expr,output,roots,maxslot,steps,root_slots=compile_multi(nodes,live,goals,depth)
except AssertionError:
 depth=7;expr,output,roots,maxslot,steps,root_slots=compile_multi(nodes,live,goals,depth)
assert steps==cfg['collective'] and len(roots)==cfg['collective_roots']
entries=[(nodes[roots[0]]['mask'],termmap[nodes[roots[0]]['mask']])]*(4**depth)
for i in roots:entries[root_slots[i]]=(nodes[i]['mask'],termmap[nodes[i]['mask']])
bank=root_bank(entries,depth)
masks=['0x'+format(nodes[i]['mask'],'x')for i in goals]
mstr='['+', '.join(masks)+']';vals='['+', '.join(f'get4 done.1 {i}'for i in output)+']'
mechanism=f'''private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := {expr}
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg {depth} (ReplayFast.evenMask {N}) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : {vals.replace('get4','ReplayFast.get4')} = {mstr} := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ {mstr}, Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) {depth} {N} hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with {' | '.join(['rfl']*len(goals))}
'''+''.join(f'  · exact hg {i}\n'for i in output)+'end TripleBCollective\n'
helpers=[]
for i,s in enumerate(src,1):
 body,_=proof_hyps(parent,i);h='open Wedge CertH7 Q7.OrbitH7 in\ntheorem OMA.solution'
 bb=s[s.index(h):]
 bb=bb.replace(h,'set_option maxHeartbeats 4000000 in\nopen Wedge CertH7 Q7.OrbitH7 in\nprivate theorem collectiveBranch'+str(i),1)
 bb=re.sub(r'^private theorem collectiveBranch'+str(i)+r' : .+ := by$',f'private theorem collectiveBranch{i} :\n{body} := by',bb,count=1,flags=re.M)
 bb=bb.replace('TripleBLeaf.link','TripleBCollective.link').replace('TripleBLeaf.s0','TripleBCollective.s0')
 bb=bb.replace('TripleBLeaf.last (Q7.OrbitH7.ext p d) hc',f'TripleBCollective.collect (Q7.OrbitH7.ext p d) hc {masks[i-1]} (by simp)')
 assert 'TripleBLeaf'not in bb
 bb=re.sub(r'^  · change[\s\S]*?(?=^  · change|\Z)',lambda q:layer_fix(q[0]),bb,flags=re.M)
 helpers.append(bb)
main=re.search(r'^theorem main : H1 → H2 → (.+) := by\n([\s\S]*?)\nend OMA\.',parent,re.M);assert main
pr=main[2].replace('intro h1 h2 ','intro ',1)
pr=re.sub(r'\bh1\b','collectiveBranch1',pr);pr=re.sub(r'\bh2\b','collectiveBranch2',pr)
first=parent.splitlines()[0];assert first.startswith('import OMAReductions.')
out=first+'\n'+headers[0]+bank+mechanism+'\n'+'\n'.join(helpers)+f'\ntheorem OMA.solution : {main[1]} := by\n'+pr+'\n'
pathlib.Path('collective-parent.lean').write_text(out)
meta=dict(target=cfg['root'],status='static source candidate only, no kernel',bytes=len(out.encode()),sha256=sha(out.encode()),actual_collective_steps=steps,old_steps=cfg['old'],root_masks=len(roots),max_slot=maxslot,output_slots=output,output_masks=masks,root_bank_bytes=len(bank.encode()),program_bytes=len(expr.encode()),header_bytes=len(headers[0].encode()),exact_old_children=cfg['children'])
pathlib.Path('collective-parent-meta.json').write_text(json.dumps(meta,indent=2));print(json.dumps(meta,indent=2))

