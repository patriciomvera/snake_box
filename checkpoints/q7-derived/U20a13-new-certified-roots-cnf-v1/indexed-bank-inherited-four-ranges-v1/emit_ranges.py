import pathlib as P,re,json,hashlib
base=P.Path(__file__).resolve().parent.parent
src=base/'U13-first-transition-complementary-carry-v5'
dst=P.Path(__file__).resolve().parent
for d in ['proofs','reductions']:(dst/d).mkdir(exist_ok=True)
oldp=next((src/'proofs').glob('*.H1.lean'));oldr=next((src/'reductions').glob('*.lean'))
sha=lambda s:hashlib.sha256(s).hexdigest()
assert sha(oldp.read_bytes())=='99bdbb215537b365b33aeb475d14ceabe41fb1aceb2eb5bc82b90eda52c0a734'
assert sha(oldr.read_bytes())=='306ebee6023ec250c30425beb610c15ecf1b4a99e204a87ee54838b973c551b0'
p=oldp.read_text();r=oldr.read_text()
oldNS='OMA.R_'+oldr.stem.replace('.','_');target=oldp.stem
ns='OMA.R_'+(target+'.R1').replace('.','_')
h=re.search(r'^def H1 : Prop := (.*)$',r,re.M)[1]
h=h.replace('Classical.choose u13TaggedBank','Classical.choose '+oldNS+'.u13TaggedBank')
assert h.count('∀ i<3296,')==1
bounds=[0,832,1664,2496,3296]
hyp=[]
for i,(lo,hi) in enumerate(zip(bounds,bounds[1:]),1):
 body=h.replace('∀ i<3296,',f'∀ i : Nat, {lo} ≤ i → i < {hi} →')
 hyp.append(f'def H{i} : Prop := '+body)
main=f'theorem main : H1 → H2 → H3 → H4 → {oldNS}.H1 := by\n  intro h1 h2 h3 h4 f hf i hi e\n  by_cases a : i < 832\n  · exact h1 f hf i (by omega) a e\n  · by_cases b : i < 1664\n    · exact h2 f hf i (by omega) b e\n    · by_cases c : i < 2496\n      · exact h3 f hf i (by omega) c e\n      · exact h4 f hf i (by omega) hi e\n'
out=['import OMAReductions.R_'+oldr.stem.replace('.','_'),'import Mathlib']+['namespace '+ns]+hyp+[main.rstrip(),'end '+ns]
red=dst/'reductions'/(target+'.R1.lean');red.write_text('\n'.join(out)+'\n')
start=p.index('set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\ntheorem inhPg0')
end=p.index('set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\ntheorem inhEq')
header=p[:start].replace(p.splitlines()[0],'import OMAReductions.R_'+red.stem.replace('.','_'),1)
chunks=re.split(r'(?=set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\ntheorem inhPg)',p[start:end])
pages={int(re.search(r'theorem inhPg(\d+) :',x)[1]):x for x in chunks if x.strip()}
assert list(pages)==list(range(0,3296,64))
# Preserve the exact bank definitions and page proofs. Only route by ordinal range; no replay.
for i,(lo,hi) in enumerate(zip(bounds,bounds[1:]),1):
 selected=[a for a in pages if lo<=a<hi]
 s=header+''.join(pages[a] for a in selected)
 s+='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\n'
 s+='theorem inhEq (i : Nat) (hl : '+str(lo)+' ≤ i) (hh : i < '+str(hi)+') : outRef i % 2 = 0 → outRef i / 2 < 3492 ∧ wantedMask i = bankIn (outRef i / 2) := by\n  intro e\n'
 def route(xs,indent):
  if len(xs)>1:
   j=len(xs)//2; cut=xs[j]
   return f'{indent}by_cases hr : i < {cut}\n'+route(xs[:j],indent+'  · ')+route(xs[j:],indent+'  · ')
  a=xs[0];n=min(64,3296-a); pad=indent.replace('· ','  ')
  return f'{indent}have hk : i - {a} < {n} := by omega\n{pad}have h := inhPg{a} ⟨i - {a}, hk⟩\n{pad}have ha : {a} + (i - {a}) = i := by omega\n{pad}rw [ha] at h\n{pad}exact h e\n'
 # Build bullet indentation without embedded bullets in intermediate lines.
 def go(xs,indent,bullet=''):
  lead=indent+bullet;pad=indent+('  ' if bullet else '')
  if len(xs)>1:
   j=len(xs)//2;cut=xs[j]
   return f'{lead}by_cases hr : i < {cut}\n'+go(xs[:j],pad,'· ')+go(xs[j:],pad,'· ')
  a=xs[0];n=min(64,3296-a)
  return f'{lead}have hk : i - {a} < {n} := by omega\n{pad}have h := inhPg{a} ⟨i - {a}, hk⟩\n{pad}have ha : {a} + (i - {a}) = i := by omega\n{pad}rw [ha] at h\n{pad}exact h e\n'
 s+=go(selected,'  ')
 tail=p[p.index('end U13Inherited'):].replace(oldNS+'.H1',ns+f'.H{i}').replace('intro f h i hi e','intro f h i hl hh e').replace('inhEq i hi ee','inhEq i hl hh ee')
 s+=tail
 f=dst/'proofs'/(target+f'.R1.H{i}.lean');f.write_text(s)
 assert sum(s.count('theorem inhPg'+str(a)+' :') for a in selected)==len(selected)
files={}
for f in sorted(dst.glob('*/*.lean')):files[str(f.relative_to(dst))]={'sha':sha(f.read_bytes()),'bytes':f.stat().st_size}
audit=dict(status='SOURCE_ONLY_NOT_KERNEL_ACCEPTED',originalInheritedSHA=sha(oldp.read_bytes()),acceptedComplementarySHA=sha(oldr.read_bytes()),ranges=list(zip(bounds,bounds[1:])),pages=[13]*4,unchangedBankAndExactPageProofs=True,files=files)
(dst/'SOURCE-AUDIT.json').write_text(json.dumps(audit,indent=2)+'\n')
print(json.dumps(audit,indent=2))
