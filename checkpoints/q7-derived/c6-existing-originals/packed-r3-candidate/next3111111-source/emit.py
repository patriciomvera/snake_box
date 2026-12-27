import json,pathlib,math,re,hashlib
P=pathlib.Path('.')
meta=json.loads(pathlib.Path('meta.json').read_text())
rules=json.load(open('descriptors/R7-descriptors.json'))
header=(P/'model-bridge-stock.lean').read_text().rstrip()+'\n'+(P/'rows-sound.lean').read_text().rstrip()+'\n'
def nestor(xs):return ' ||| '.join(xs[:1]) if len(xs)==1 else xs[0]+' ||| ('+nestor(xs[1:])+')'
def mask(xs):return sum(1<<(2*abs(x)+(x<0)) for x in xs)
def proofcase(g,j):
 d=json.load(open(f'packed-{g["k"]}-{j}.json'));info=d['info'];cut=mask(info['target'])
 rows=list(zip(d['root_ids'],d['root_words']));rr=[];s=[f'namespace Case{j}',f'def cut : Nat := {hex(cut)}']
 for i in range(0,len(rows),32):
  idx=i//32;rn=f'rows{idx}';rr.append(rn)
  s.append(f'private def {rn} : List C6Projection.Row := ['+',\n'.join(f'({rules[r-1]}, {w})'for r,w in rows[i:i+32])+']')
  s.append(f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 32768 in\nprivate theorem {rn}OK : C6Projection.checkRows cut {rn} = true := by decide +kernel')
 def tree(xs):
  if len(xs)==1:return xs[0],xs[0]+'OK'
  a,pa=tree(xs[:len(xs)//2]);b,pb=tree(xs[len(xs)//2:]);return '('+a+' ++ '+b+')',f'(C6Projection.checkJoin cut {a} {b} {pa} {pb})'
 rrExpr,rrProof=tree(rr)
 s.append('private def rows : List C6Projection.Row := '+rrExpr)
 s.append('set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 32768 in\nprivate theorem rowsOK : C6Projection.checkRows cut rows = true := '+rrProof)
 depth2=math.ceil(math.log2(len(rows)));depth4=math.ceil(math.log(info['maxslots'],4));width=info['width']
 s.append(f'private def store : Replay.Store := C6Projection.mkStore {depth2} (rows.map Prod.snd)')
 s.append('private def prog : ReplayFast.Prog := '+d['program'])
 s.append(f'''set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert :
    (ReplayFast.runProg {depth4} (ReplayFast.evenMask {width}) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem close {{p : Wedge.Path}} {{w d : List Nat}} (hs : Wedge.Sheet p 6 w d) (hc : Higher.crossings p = 6)
    (sub : C6Projection.root ⊆ d) (hf : ∀ k, cut.testBit k = true → Higher.Six.model p d w (k/2) ≠ (k%2 == 0)) : False := by
  have r := C6Projection.rowsSound hs hc sub cut rows rowsOK hf
  have claims : Replay.Claims (Higher.Six.model p d w) store :=
    C6Projection.mkClaims {depth2} (rows.map Prod.snd) (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target {depth4} {width} good prog cert
  simp at hi
end Case{j}
''')
 return '\n'.join(s)
def proveAssumptions(clause,j,indent,prefix=()):
 # each literal in the desired clause is false by a genuine original occupancy assumption.
 a=[]
 for x in clause:
  n=abs(x); var=f'h{n}'; sign='false'if x>0 else 'true'; model=f'Higher.Six.model (C6Projection.ofZ z) d\' w\' {n}'
  if x>0:
   a.append(f"have m{n} : {model} = false := Bool.eq_false_iff.mpr (fun e => {var} ((C6Projection.modelSeenZ z d' w' {n} (by decide)).mp e))")
  else:
   a.append(f"have m{n} : {model} = true := (C6Projection.modelSeenZ z d' w' {n} (by decide)).mpr {var}")
 a.append(f'apply Case{j}.close hs hc sub')
 a.append('intro k hk')
 inds=[2*abs(x)+(x<0)for x in clause];cn=hex(mask(clause));expr=nestor([f'(2^{i})'for i in inds])
 a.append(f'change ({cn} : Nat).testBit k = true at hk')
 a.append(f'rw [show ({cn} : Nat) = {expr} by decide +kernel] at hk')
 a.append('simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk')
 a.append('rcases hk with '+'|'.join('rfl'for _ in inds)+' <;> simp ['+','.join('m'+str(abs(x))for x in clause)+']')
 return '\n'.join(indent+x for x in a)
def body(g):
 a=['  intro z w d h','  obtain ⟨w\',d\',hs,hc,sub⟩ := C6Projection.sheetZ z w d h','  dsimp only']
 cs=g['clauses']
 if len(cs)==1:
  a.append('  intro '+' '.join('h'+str(abs(x))for x in cs[0]));a.append(proveAssumptions(cs[0],0,'  '))
 else:
  assert len(cs)==2 and cs[0][:2]==cs[1][:2]==[-64,-112]
  a+=['  intro h64 h112','  constructor']
  for j,cl in enumerate(cs):
   a.append('  · intro '+' '.join('h'+str(abs(x))for x in cl[2:]));a.append(proveAssumptions(cl,j,'    '))
 return '\n'.join(a)+'\n'
out=pathlib.Path('nine-source');out.mkdir(exist_ok=True)
report=[]
for g in meta:
 t=g['target'];ns='OMA.R_'+t.rsplit('.H',1)[0].replace('.','_');hh='H'+t.rsplit('.H',1)[1]
 source=header+'\nnamespace C6R7Projected\n'+''.join(proofcase(g,j)for j in range(len(g['clauses'])))+'\nend C6R7Projected\nopen C6R7Projected\n'
 theorem='set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 65536 in\ntheorem OMA.solution : '+ns+'.'+hh+' := by\n'+body(g)
 source='import OMAReductions.'+ns.removeprefix('OMA.')+'\nimport Mathlib\n'+source.removeprefix('import Lean\n')+theorem
 pp=out/(t+'.lean');pp.write_text(source)
 # Measure before any final transformations
 report.append(dict(k=g['k'],target=t,sourceBytes=pp.stat().st_size,sha256=hashlib.file_digest(pp.open('rb'),'sha256').hexdigest()))
 # For first smallest full terminal use precise literal original statement in stock Lean; no missing ancestry claim.
 if g['k'].endswith('41113'):
  stock='import Lean\n'+source.split('import Mathlib\n',1)[1].replace(theorem,'set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 65536 in\ntheorem exactProjectedH3 : '+g['body']+' := by\n'+body(g)+'\n#print axioms exactProjectedH3\n')
  pathlib.Path('projected-H3-stock.lean').write_text(stock)
 print(report[-1],flush=True)
pathlib.Path('nine-source-manifest.json').write_text(json.dumps(report,indent=2)+'\n')
