import pathlib,json,re,importlib.util,hashlib
D=pathlib.Path(__file__).parent;spec=importlib.util.spec_from_file_location('enc',D/'variable-width-balanced-bank.py');enc=importlib.util.module_from_spec(spec);spec.loader.exec_module(enc)
primitive=enc.sparse_code
enc.sparse_code=lambda x:primitive(x,max_lits=64)
J=(D/'P40331-Joint-Root-Midpoint.lean').read_text();stem=re.search(r'^namespace (\S+)',J,re.M)[1];root=stem+'.p40331RootLookup';resolve=stem+'.p40331Resolve';prev=stem;prevCount=5269;prevHyp='H3';pid=stem.removeprefix('OMA.R_').replace('_','.');# preserve known underscores in prefix
pid='SnakeInBox.snake_small_dimensions'+pid.split('SnakeInBox.snake.small.dimensions',1)[1]
out=D/'pure-right-spine';out.mkdir(exist_ok=True);manifest=[];prevLimit=32
for depth in range(1,7):
 p=json.loads((D/f'right-R{"2"*depth}-private.json').read_text());c=enc.emit(p);cut=p['cut'];rows=p['rows'];bank=cut+rows;ids={x['id']:i for i,x in enumerate(bank)};masks=[int(x['mask'],16) for x in bank];codes=[enc.sparse_code(x) for x in masks];n=len(cut);N=len(bank);refs=c['refs'];limit=max(32,max(x.bit_count() for x in masks));dec=c['decodeExpr'].replace('List.range 32',f'List.range {limit}');ns=prev+'_'+prevHyp+'_R1';newpid=pid+'.'+prevHyp+'.R1';lookup=f'''set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem bankLookup : ∃ b : Nat → Nat,
  b = {c['bankExpr']} ∧
  (∀ i : Fin {len(refs)}, let pair := ({c['lookupPairsExpr']} : List (Nat × Nat))[i.val]?.getD (0,0)
    b pair.1 = pair.2) := by
  refine ⟨_,rfl,?_⟩
  decide

'''
 def sat(m):return f'∃ k, ({m} : Nat).testBit k ∧ f (k/2) = (k%2 == 0)'
 def val(b,k,d='dec'):return f'(∀ j < {k}, {sat(f"{d} ((Classical.choose {b}) j)")})'
 def v(i):return f'c{i}' if i<n else f'r{i-n}'
 rr=' ∨ '.join(f'j={i}' for i in range(n,N));s=f'''import OMAReductions.{prev.removeprefix('OMA.')}
import Mathlib

namespace {ns}

{lookup}set_option maxHeartbeats 10000000 in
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
  a,b,k=ids[x['a']],ids[x['b']],x['pivot'];s+=f'  have r{i} : {sat(f"0x{masks[n+i]:x}")} := {resolve} f 0x{masks[a]:x} 0x{masks[b]:x} {k} {v(a)} {v(b)}\n'
 s+=f'  intro j hj\n  by_cases h : j < {n}\n  · exact pref j h\n  · have e := newRange j (by omega) hj\n    rcases e with '+ '|'.join(['rfl']*len(rows))+'\n'
 for i in range(n,N):s+=f'    · rw [e{i}]\n      exact r{i-n}\n'
 oldpacket=prev+('.p40331MidPacket' if depth==1 else '.packet');rv=val(root,5054,'rd');uv=val(oldpacket,prevCount,'od');nv=val('packet',n,'nd');av=val('packet',N,'nd');rdec=c['decodeExpr'];odec=rdec.replace('List.range 32',f'List.range {prevLimit}');intro='intro f dec hr hi' if depth==1 else 'intro f rd nd hr hi'
 s+=f'''\ndef H1 : Prop :=
  ∀ f : Nat → Bool, let rd := {rdec}
  let od := {odec}
  let nd := {dec}
  {rv} → {uv} → {nv}

def H2 : Prop :=
  ∀ f : Nat → Bool, let rd := {rdec}
  let nd := {dec}
  {rv} → {av} → False

theorem main : H1 → H2 → {prev}.{prevHyp} := by
  intro h1 h2
  unfold {prev}.{prevHyp}
  {intro}
  have old := h1 f hr hi
  have all := (Classical.choose_spec packet).2 f old
  exact h2 f hr all
end {ns}
'''
 path=out/(newpid+'.lean');path.write_text(s);assert len(s.encode())<=524288;assert not any(x in s for x in ('sorry','admit','native_decide'));manifest.append(dict(depth=depth,source=path.name,sha=hashlib.sha256(s.encode()).hexdigest(),bytes=len(s.encode()),target=prev+'.'+prevHyp,oldCount=prevCount,cut=n,outputCount=N,exactRows=len(rows)));prev=ns;prevHyp='H2';prevCount=N;pid=newpid;prevLimit=limit
(out/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps(manifest))
