#!/usr/bin/env python3
'''Source-only four disjoint exact inherited-index ranges. No archived RUP replay.'''
import pathlib,re,json,hashlib
p=pathlib.Path('/tmp/q7-u9-readback.Z02MIETK/u19-complementary-carry-v2');m=json.loads((p/'SOURCE-AUDIT.json').read_text());t=m['target']+'.R1';T=t+'.H1';R=T+'.R1';ns=lambda n:'OMA.R_'+n.replace('.','_');mod=lambda n:'OMAReductions.R_'+n.replace('.','_');f=p/'proofs'/(T+'.lean');s=f.read_text();g=(p/'reductions'/(t+'.lean')).read_text();h=re.search(r'^def H1 : Prop := (.*)$',g,re.M)[1].replace('Classical.choose u19TaggedBank','Classical.choose '+ns(t)+'.u19TaggedBank');assert h.count('∀ i<3372,')==1
ranges=[(0,832),(832,1664),(1664,2496),(2496,3372)]
parts=[h.replace('∀ i<3372,',f'∀ i : Nat, {a} ≤ i → i < {b} →') for a,b in ranges]
d=p.parent/'u19-inherited-ranges-source-only';(d/'reductions').mkdir(parents=True,exist_ok=True);(d/'proofs').mkdir(exist_ok=True)
root=f'import {mod(t)}\nimport Mathlib\nnamespace {ns(R)}\n'+''.join(f'def H{i+1} : Prop := {q}\n'for i,q in enumerate(parts))+f'theorem main : H1 → H2 → H3 → H4 → {ns(t)}.H1 := by\n  intro a b c d f h i hi e\n  by_cases q1 : i < 832\n  · exact a f h i (by omega) q1 e\n  by_cases q2 : i < 1664\n  · exact b f h i (by omega) q2 e\n  by_cases q3 : i < 2496\n  · exact c f h i (by omega) q3 e\n  exact d f h i (by omega) hi e\nend {ns(R)}\n';(d/'reductions'/(R+'.lean')).write_text(root)
pat=r'(set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\ntheorem inhPg(\d+) : .*?\n  decide \+kernel\n)'
pages={int(q):block for block,q in re.findall(pat,s,re.S)};assert sorted(pages)==list(range(0,3372,64))
head=s[:s.index(pages[0])].replace('import '+mod(t),'import '+mod(R));tail=s[s.index('end U19Inherited'):];options='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000000 in\n'
cond=re.search(r'theorem inhEq \(i : Nat\) \(hi : i<3372\) : (.*) := by',s)[1]
files={}
for k,(a,b) in enumerate(ranges,1):
 pg=list(range(a,b,64));assert all(x in pages for x in pg)
 def go(x,y,t):
  if y-x==1:
   j=pg[x];return [' '*t+f'have h := inhPg{j} ⟨i-{j},by omega⟩',' '*t+f'rw [show {j}+(i-{j})=i by omega] at h',' '*t+'exact h']
  m=(x+y)//2;l=go(x,m,t+2);r=go(m,y,t+2);return [' '*t+f'by_cases hh{pg[m]} : i<{pg[m]}',' '*t+'· '+l[0].lstrip(),*l[1:],' '*t+'· '+r[0].lstrip(),*r[1:]]
 st=head+''.join(pages[j]for j in pg)+options+f'theorem inhEq (i : Nat) (hl : {a} ≤ i) (hi : i < {b}) : {cond} := by\n'+'\n'.join(go(0,len(pg),2))+'\n'+tail.replace('theorem OMA.solution : '+ns(t)+'.H1','theorem OMA.solution : '+ns(R)+f'.H{k}').replace('intro f h i hi e','intro f h i hl hi e').replace('inhEq i hi ee','inhEq i hl hi ee')
 o=d/'proofs'/(R+f'.H{k}.lean');o.write_text(st);files[str(o.relative_to(d))]=dict(sha256=hashlib.sha256(o.read_bytes()).hexdigest(),bytes=o.stat().st_size,range=[a,b],pages=len(pg))
f=d/'reductions'/(R+'.lean');files[str(f.relative_to(d))]=dict(sha256=hashlib.sha256(f.read_bytes()).hexdigest(),bytes=f.stat().st_size,range=[0,3372])
assert all(x['bytes']<=524288 for x in files.values());assert sum(x['pages']for x in files.values()if 'pages'in x)==53
(d/'SOURCE-AUDIT.json').write_text(json.dumps(dict(status='source-only no full Lean, no replay',parent=T,coverage=ranges,exactOldPageTheorems=True,sourceFileSHA=hashlib.sha256(s.encode()).hexdigest(),files=files),indent=2)+'\n');print({k.split('dimensions.')[-1]:v for k,v in files.items()})
