import pathlib,json,hashlib,re,sys
p=pathlib.Path(sys.argv[1]); group=sys.argv[2]
J=lambda n:json.loads((p/n).read_bytes())
sha=lambda b:hashlib.sha256(b).hexdigest()
C=J('cases.json'); G=J('GROUPS.json'); L=J('SOURCE-LINT.json'); A=J('ACTUAL-EXTERNAL-PINS.json'); R=J('ROOT-ACTUAL.json')
assert sha((p/'SOURCE-SHA256SUMS').read_bytes())=='02a93ef86230c63bb342e65a0aa371f093aeea9a73a9785c86371ae5080505fd'
for line in (p/'SOURCE-SHA256SUMS').read_text().splitlines():
 h,f=line.split(None,1);assert sha((p/f.strip()).read_bytes())==h
assert R['actual']==2 and R['run']==52549934878 and R['status']=='ALL2_ACTUAL_ACCEPTED'
rootkeys={v['root'] for v in G.values()}; assert rootkeys=={'g33v6_other_00','g33v6_other_01'}
assert set(r['key']for r in R['rows'])==rootkeys
def receipt(q,h,ordered,vd):
 v=json.loads((q/'verdict.json').read_bytes()); l=json.loads((q/'tests/lineage.json').read_bytes()); a=json.loads((q/'tests/ancestors.json').read_bytes()); t=json.loads((q/'tests/lint.json').read_bytes())
 assert sha((q/'verdict.json').read_bytes())==vd and v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and 'Client exit 0' in (q/'check.log').read_text()
 axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']); assert axes and all(set(z.strip()for z in ax.split(',')if z.strip())<={'propext','Classical.choice','Quot.sound'}for ax in axes)
 assert l['sha256']==h and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not l['present']
 assert re.findall(r'^Proposed ancestor \S+ ([a-f0-9]{64})$',(q/'lint.log').read_text(),re.M)==ordered and a['ok'] and len(a['checked'])==len(ordered)+4
 assert all(v.get(f)==t.get(f) for f in ('file','target','theorem','imports','prerequisite','hypotheses','type','polarity'))
 for line in (q/'checked.sha256').read_text().splitlines():
  h2,f=line.split(None,1);assert sha((q/f.strip()).read_bytes())==h2
 return v
known=set()
for h,m in A.items():
 assert h==m['source_sha256'];receipt(p/'accepted-ancestors'/h,h,m['proposed_ancestry'],m['verdict_sha256']);known.add(h)
for r in R['rows']:
 k=r['key'];c=C[k];q=p/'root-receipts'/k
 assert r['sourceSHA']==c['sha256'] and r['target']==c['target'] and r['file']==c['file'] and r['guard']
 for f,h in r['raw'].items():assert sha((q/f).read_bytes())==h
 ordered=c['ordered_proposed_ancestor_sha256']
 assert [x['sha256']for x in r['orderedAncestors']]==ordered
 v=receipt(q,c['sha256'],ordered,r['verdictSHA'])
 assert v['file']==c['file'] and v['target']==L[k]['lint']['target']
 known.add(c['sha256'])
P={f:sha((p/f).read_bytes())for c in C.values()for f in c['inputs']}
known|={h for f,h in P.items()if f.startswith('parents/')}
groups={f'{lab}_{i+1}':rows for lab,d in G.items()for i,rows in enumerate(d['warm_groups_after_root'])}
assert len(groups)==4 and all(len(ks)==19 for ks in groups.values())
allkeys=sum(groups.values(),[]);assert len(allkeys)==len(set(allkeys))==76 and set(allkeys)==set(C)-rootkeys
for name,keys in groups.items():
 have=set(known)
 for k in keys:
  c=C[k]; paths=c['inputs']; hashes=[P[f]for f in paths]
  assert hashes==c['ordered_proposed_ancestor_sha256'] and all(h in have for h in hashes)
  for i,f in enumerate(paths):
   if i: assert ('import OMAReductions.R_'+pathlib.Path(paths[i-1]).stem.replace('.','_')+'\n').encode()in (p/f).read_bytes()
  b=(p/c['file']).read_bytes(); assert sha(b)==c['sha256']==L[k]['sha256'] and len(b)<=524288
  assert ('import OMAReductions.R_'+pathlib.Path(paths[-1]).stem.replace('.','_')+'\n').encode()in b
  t=c['target'];nn=c['subgoals'];assert c['file']==('reductions/'+t+'.R1.lean' if nn else 'proofs/'+t+'.lean')
  a,j=t.rsplit('.H',1);v=L[k]['lint'];assert v['ok'] and v['file']==c['file'] and v['target']=='OMA.R_'+a.replace('.','_')+'.H'+j and v['prerequisite']=='reductions/'+a+'.lean' and len(v.get('hypotheses',[]))==nn
  assert c['sha256'] not in have
  have.add(c['sha256'])
  if name==group:print('EXACT_G33_DESC_PLAN',name,k,c['sha256'],len(paths),flush=True)
assert group in groups

