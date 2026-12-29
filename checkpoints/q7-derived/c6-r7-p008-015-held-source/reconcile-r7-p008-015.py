from pathlib import Path
import json,hashlib,re,shutil,collections,subprocess,os
p=Path.cwd();b=p.parent/'c6-r7-restored-2355/verify';H=lambda x:hashlib.sha256(x).hexdigest();rt='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R4.H2.R1.H1.R1.H1.R1.H1.R1.H2'
D=collections.defaultdict(dict)
for f in b.rglob('ACTUAL-RESULT.json'):
 a=json.load(open(f));t=a.get('target','')
 if not t.startswith(rt) or not a.get('accepted'):continue
 v=json.load(open(f.parent/'verdict.json'));line=json.load(open(f.parent/'tests/lineage.json'));an=json.load(open(f.parent/'tests/ancestors.json'));assert v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and an['ok'] and line['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and line['sha256']==a['source_sha256'];assert set(a['axioms'])<=set(['propext','Classical.choice','Quot.sound'])
 for k,h in a['raw_file_shas'].items():assert H((f.parent/k).read_bytes())==h,k
 D[t][a['source_sha256']]=(a,v,f.parent)
seen={};miss={}
def walk(t,pa):
 cand=[(h,a,v,f)for h,(a,v,f)in D.get(t,{}).items() if a['ordered_ancestor_shas']==pa]
 if not cand:miss[t]=pa;return
 assert len(cand)==1,(t,cand);h,a,v,f=cand[0];seen[t]=dict(target=t,sourceSHA=h,sourceRef=a['source_ref'],key=a['key'],job=a['job'],orderedAncestorSHAs=pa,verdictSHA=a['verdict_sha256'],rawSHA=a['raw_file_shas'],axioms=a['axioms'],guard=True,children=[])
 if v['type']=='reduction':
  base=Path(v['file']).stem
  for i in range(1,len(v['hypotheses'])+1):
   c=base+f'.H{i}';seen[t]['children'].append(c);walk(c,pa+[h])
walk(rt,next(iter(D[rt].values()))[0]['ordered_ancestor_shas']);assert len(seen)==62 and len(miss)==17
s1=b/'next337162-last4-inherited-next-stage';s2=b/'next407923-h1-old4-small-stage';c1=json.load(open(s1/'cases.json'));c2=json.load(open(s2/'cases.json'));pins1=json.load(open(s1/'PARENTS.json'));pins2=json.load(open(s2/'PARENTS.json'));bad=c2['r7_next407923_h1_small4'];assert set(miss)=={x['target']for x in c1.values()}|{bad['target']};assert bad['sha256']=='e7a71d025f0718270ff5b993a936675a9ceebbb71ed1568bd4b0c564fb884696'
out=p/'R7-p008-015-missing-inherited-source-only';out.mkdir(exist_ok=True);files={};cases={};pins={};ns=lambda t:'OMA.R_'+t.replace('.','_');header=lambda t:'import OMAReductions.R_'+t.replace('.','_')+'\nimport Mathlib\n\n';opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 90000000 in\n'
def copy(src,f,h):
 x=src/f;buf=x.read_bytes();assert H(buf)==h;z=out/f;z.parent.mkdir(parents=True,exist_ok=True)
 if z.exists():assert z.read_bytes()==buf
 else:z.write_bytes(buf)
 pins[f]=h
def addCase(k,c,stage,ps):
 assert c['target'] in miss and [ps[f]for f in c['inputs']]==miss[c['target']]
 for f in c['inputs']:copy(stage,f,ps[f])
 copy(stage,c['file'],c['sha256'])
 cases[k]=dict(**c,ordered_proposed_ancestor_sha256=[ps[f]for f in c['inputs']],status='EXACT_PREEXISTING_SOURCE_PENDING_PROVIDER_DEDUP')
 files[c['file']]=c['sha256']
for k,c in c1.items():addCase(k,c,s1,pins1)
for f in bad['inputs']:copy(s2,f,pins2[f])
def save(k,t,f,s,parents,n):
 z=out/f;b=s.encode();assert len(b)<=524288;z.parent.mkdir(parents=True,exist_ok=True);z.write_bytes(b);h=H(b);pins[f]=h;files[f]=h;cases[k]=dict(target=t,file=f,sha256=h,subgoals=n,inputs=parents,ordered_proposed_ancestor_sha256=[pins[x]for x in parents],status='SOURCE_ONLY_NEW_RANGE_SPLIT_OR_EXACT_MEMBERSHIP')
def pagecase(a,b,pre,n=2):
 t=' '*n
 if b-a==1:
  k=a*64;return t+f'have h := {pre}{a} ⟨i-{k},by omega⟩\n'+t+f'rw [show {k}+(i-{k})=i by omega] at h\n'+t+'exact h\n'
 m=(a+b)//2;return t+f'by_cases hr{a}_{m} : i < {64*m}\n'+t+'· '+pagecase(a,m,pre,n+2).lstrip()+t+'· '+pagecase(m,b,pre,n+2).lstrip()
def bounds(h):
 m=re.search(r'∀ i : Nat, (\d+)\s*≤\s*i\s*→\s*i\s*<\s*(\d+)\s*→',h);assert m,h;return tuple(map(int,m.groups()))
def makeLeaf(k,parent,hn,stmt,template,inputs):
 lo,hi=bounds(stmt);assert lo%64==0 and lo<hi
 src=template;start=src.index('set_option maxRecDepth',src.index('noncomputable def wantedMask'));end=src.index('set_option maxRecDepth',src.index('theorem oldPg',start));pg=src[start:end]
 first=re.search(r'theorem oldPg(\d+) : ∀ i : Fin (\d+),',pg);assert first
 oldk=int(first[1])*64;pg=pg.replace('('+str(oldk)+'+i.val)','({OFF}+i.val)').replace('oldPg'+first[1]+' :','oldPg{IDX} :').replace('Fin '+first[2]+',','Fin {LEN},')
 pre=src[:start];pre=header(parent)+pre[pre.index('namespace C6NextOld'):]
 tail=src[src.index('end C6NextOld'):];tail=re.sub(r'theorem OMA.solution : [^\n]+',f'theorem OMA.solution : {ns(parent)}.H{hn} := by',tail,count=1)
 oldroute=re.search(r'theorem oldRoute \(i : Nat\) \(hl : \d+\s*≤\s*i\) \(hi : i\s*<\s*\d+\) : (.*?) := by',src)
 assert oldroute
 s=pre+''.join(pg.replace('{OFF}',str(j*64)).replace('{IDX}',str(j)).replace('{LEN}',str(min(64,hi-j*64)))for j in range(lo//64,(hi+63)//64))+opt+f'theorem oldRoute (i : Nat) (hl : {lo} ≤ i) (hi : i < {hi}) : {oldroute[1]} := by\n'+pagecase(lo//64,(hi+63)//64,'oldPg')+'\n'+tail
 save(k,parent+f'.H{hn}','proofs/'+parent+f'.H{hn}.lean',s,inputs,0)
# Four accepted inherited roots, exact existing H4 split definitions. Keep the 16 original immediate cases unchanged; derive only genuinely needed smaller child sources.
for k,c in c1.items():
 if c['subgoals']!=4:continue
 root=Path(c['file']).stem;s=(out/c['file']).read_text();template=(s1/c1[k[:-1]+'1']['file']).read_text();hs=[re.search(rf'^def H{i} : Prop := (.*)$',s,re.M)[1]for i in range(1,5)]
 for i,h in enumerate(hs,1):makeLeaf(k+'_small'+str(i),root,i,h,template,c['inputs']+[c['file']])
# Timeout old small4, preserve original rejection and actual parent; four genuine smaller page ranges.
parent=bad['target'].rsplit('.H',1)[0];parentfile=next(f for f in bad['inputs']if Path(f).stem==parent);assert pins[parentfile].startswith('42e444af')
s=(out/parentfile).read_text();h=re.search(r'^def H4 : Prop := (.*)$',s,re.M)[1];lo,hi=bounds(h);assert lo%64==0;pages=(hi-lo+63)//64
cuts=[lo,lo+64*(pages//4),lo+64*(pages//2),lo+64*(3*pages//4),hi];assert all(a<b for a,b in zip(cuts,cuts[1:]));root=bad['target']+'.R1';N=ns(root)
hs=[re.sub(r'∀ i : Nat, \d+\s*≤\s*i\s*→\s*i\s*<\s*\d+\s*→',f'∀ i : Nat, {a} ≤ i → i < {b} →',h,count=1)for a,b in zip(cuts,cuts[1:])]
src=header(parent)+f'namespace {N}\n'+''.join(f'def H{i} : Prop := {hh}\n'for i,hh in enumerate(hs,1))+f'theorem main : H1 → H2 → H3 → H4 → {ns(parent)}.H4 := by\n  intro a b c d f h i hl hi e\n'
for j,cut in enumerate(cuts[1:4]):src+=f'  by_cases q{j} : i < {cut}\n  · exact {"abcd"[j]} f h i (by omega) q{j} e\n'
src+=f'  exact d f h i (by omega) hi e\nend {N}\n';rf='reductions/'+root+'.lean';save('r7_next407923_h1_small4_split',bad['target'],rf,src,bad['inputs'],4)
template=(s2/bad['file']).read_text()
for i,hh in enumerate(hs,1):makeLeaf('r7_next407923_h1_small4_split_h'+str(i),root,i,hh,template,bad['inputs']+[rf])
# Exact currently reachable raw frontier. No accepted target re-emitted; sources for ancestors included only for verification.
assert len(cases)==37 and all(c['target'] not in seen for c in cases.values())
graph={k:v for k,v in cases.items()};(out/'cases.json').write_text(json.dumps(graph,indent=2)+'\n');(out/'PARENTS.json').write_text(json.dumps(pins,indent=2)+'\n')
d=dict(status='SOURCE_ONLY exact residual membership, zero archived resolution replay, prior actual preserved',target=rt,rootActualSHA=seen[rt]['sourceSHA'],actualNodes=62,actualRows=list(seen.values()),pendingFrontier=miss,existing16ExactSources=True,timeout=dict(oldSource=bad['sha256'],target=bad['target'],rawRef='1ad75491f1db69575dde48e5833b75f3851fbd26',run='52508887554/162449281319',ranges=cuts),immediate17=[k for k,c in cases.items()if c['target'] in miss],future20=[k for k,c in cases.items()if c['target']not in miss],allSourceCases=37,sourceSHAs=files,sourceOnly=True)
(out/'SOURCE-AUDIT.json').write_text(json.dumps(d,indent=2)+'\n');print('residual',len(cases),'immediate',len(d['immediate17']),'future',len(d['future20']),'timeout ranges',cuts)
