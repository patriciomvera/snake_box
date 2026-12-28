import pathlib,json,re,importlib.util,hashlib
D=pathlib.Path(__file__).parent;spec=importlib.util.spec_from_file_location('enc',D/'variable-width-balanced-bank.py');enc=importlib.util.module_from_spec(spec);spec.loader.exec_module(enc);primitive=enc.sparse_code;enc.sparse_code=lambda x:primitive(x,max_lits=512)
J=(D/'P40331-Joint-Root-Midpoint.lean').read_text();root=re.search(r'^namespace (\S+)',J,re.M)[1];rootpid='SnakeInBox.snake_small_dimensions'+root.removeprefix('OMA.R_').replace('_','.').split('SnakeInBox.snake.small.dimensions',1)[1];resolve=root+'.p40331Resolve';catalog=json.loads((D/'balanced-tree-contexts-private.json').read_text());contexts=catalog['contexts'];plan=json.loads((D/'full-balanced-plan.json').read_text())['plan'];q={z['name']:z for z in plan};out=D/'balanced-internal-source';out.mkdir(exist_ok=True);used={}
# Record every bank predicate/target from actual parent context, preserving the existing exact right spine.
def loadpacket(name):return json.load(open(D/'balanced-packets-private'/(name+'.json')))
def mkdec(n):return f'fun w : Nat => (List.range {n}).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0'
def sat(x):return f'∃ k, ({x} : Nat).testBit k ∧ f (k/2) = (k%2 == 0)'
def val(thm,n,dec):return f'(∀ j < {n}, {sat(f"{dec} ((Classical.choose {thm}) j)")})'
meta={'R':dict(ns=root,pid=rootpid,limit=32,cut=5169,all=5269,helper=root+'.p40331MidPacket')};byname={};manifest=[]
for z in plan:
 name=z['name'];ctx=contexts[name]
 if name=='R':continue
 par=name[:-1];m=meta[par];hyp=('H2' if name[-1]=='1' else 'H3') if par=='R' else ('H1' if name[-1]=='1' else 'H2');target=m['ns']+'.'+hyp
 if z['kind']=='terminal':
  manifest.append(dict(name=name,kind='terminal',target=target,file=m['pid']+'.'+hyp+'.lean',input=ctx['input'],output=ctx['output'],rows=z['rows']));continue
 ns=m['ns']+'_'+hyp+'_R1';pid=m['pid']+'.'+hyp+'.R1';p=loadpacket(name);c=enc.emit(p);cut=p['cut'];rows=p['rows'];bank=cut+rows;ids={x['id']:i for i,x in enumerate(bank)};masks=[int(x['mask'],16) for x in bank];codes=[enc.sparse_code(x)for x in masks];n=len(cut);N=len(bank);refs=c['refs'];limit=max(32,max(x.bit_count()for x in masks));dec=mkdec(limit);meta[name]=dict(ns=ns,pid=pid,limit=limit,cut=n,all=N,helper=ns+'.packet')
 if name.rstrip('2')=='R':
  existing=D/'pure-right-spine'/(pid+'.lean');s=existing.read_text();assert len(s.encode())<=524288
 else:
  def var(i):return f'c{i}' if i<n else f'r{i-n}'
  rr=' ∨ '.join(f'j={i}'for i in range(n,N));s=f'''import OMAReductions.{m['ns'].removeprefix('OMA.')}
import Mathlib

namespace {ns}
set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem bankLookup : ∃ b : Nat → Nat,
  b = {c['bankExpr']} ∧
  (∀ i : Fin {len(refs)}, let pair := ({c['lookupPairsExpr']} : List (Nat × Nat))[i.val]?.getD (0,0)
    b pair.1 = pair.2) := by
  refine ⟨_,rfl,?_⟩
  decide

set_option maxHeartbeats 10000000 in
theorem newRange (j : Nat) (h : {n} ≤ j) (hj : j < {N}) : {rr} := by omega

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem packet : ∃ b : Nat → Nat, b = (Classical.choose bankLookup) ∧
  (∀ f : Nat → Bool, let dec := {dec}
    (∀ j < {n}, {sat('dec (b j)')}) → ∀ j < {N}, {sat('dec (b j)')}) := by
  refine ⟨_,rfl,?_⟩
  intro f dec pref
  have indexed := (Classical.choose_spec bankLookup).2
'''
  for ix,i in enumerate(refs):s+=f'  have e{i} : (Classical.choose bankLookup) {i} = 0x{codes[i]:x} := indexed ⟨{ix},by decide⟩\n'
  for i in refs:
   if i<n:s+=f'  have c{i} : {sat(f"0x{masks[i]:x}")} := by\n    have h := pref {i} (by decide)\n    rw [e{i}] at h\n    exact h\n'
  for i,x in enumerate(rows):
   a,b,k=ids[x['a']],ids[x['b']],x['pivot'];s+=f'  have r{i} : {sat(f"0x{masks[n+i]:x}")} := {resolve} f 0x{masks[a]:x} 0x{masks[b]:x} {k} {var(a)} {var(b)}\n'
  s+=f'  intro j hj\n  by_cases h : j < {n}\n  · exact pref j h\n  · have e := newRange j (by omega) hj\n    rcases e with '+'|'.join(['rfl']*len(rows))+'\n'
  for i in range(n,N):s+=f'    · rw [e{i}]\n      exact r{i-n}\n'
  # All H targets use opaque ancestor bank witnesses, never sibling imports.
  rv=val(root+'.p40331RootLookup',5054,'rd');nv=val('packet',n,'nd');av=val('packet',N,'nd');ins=ctx['input'];outs=ctx['output'];rline='  ∀ f : Nat → Bool, let rd := '+mkdec(32)+'\n';nline='  let nd := '+dec+'\n'
  iline='';iv='';oline='';ov='False';args=''
  if ins:
   mm=meta[ins[0]];assert ins[1]=='all';iline='  let idc := '+mkdec(mm['limit'])+'\n';iv=val(mm['helper'],mm['all'],'idc')+' → ';args=' hi'
  if outs:
   mm=meta[outs[0]];assert outs[1]=='prefix';oline='  let odc := '+mkdec(mm['limit'])+'\n';ov=val(mm['helper'],mm['cut'],'odc')
  h1=rline+iline+nline+'  '+rv+' → '+iv+nv;h2=rline+nline+oline+'  '+rv+' → '+av+' → '+ov
  s+=f'''\ndef H1 : Prop :=
{h1}

def H2 : Prop :=
{h2}

theorem main : H1 → H2 → {target} := by
  intro h1 h2
  unfold {target}
  intro f
  dsimp only
  intro hr{args}
  have old := h1 f hr{args}
  have all := (Classical.choose_spec packet).2 f old
  exact h2 f hr all
end {ns}
'''
  assert max(len(h1),len(h2))<=2000,(name,len(h1),len(h2))
 size=len(s.encode());path=out/(pid+'.lean');assert size<=524288,(name,size);path.write_text(s);manifest.append(dict(name=name,kind='packet',target=target,file=path.name,sha=hashlib.sha256(s.encode()).hexdigest(),bytes=size,input=ctx['input'],output=ctx['output'],rows=len(rows),bankCount=N,maxLits=limit));byname[name]=path
(out/'manifest.json').write_text(json.dumps(dict(graphSHA=catalog['graphSHA'],nodes=manifest,exactCoverage=True,allPacketsSourceReady=True,terminalSourcesPending=True),indent=2)+'\n');print('packets',len(byname),'terminals',sum(x['kind']=='terminal'for x in manifest),'maxbytes',max(x.get('bytes',0)for x in manifest),'sourceBytes',sum(x.get('bytes',0)for x in manifest))
