import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess,re
p=pathlib.Path(sys.argv[1]);g=sys.argv[2];mode=sys.argv[3];assert mode in ('--actual','--source-only');J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest();P=J('COHORT.json');C=J('cases.json');O=J('ORIGINAL-CASES.json');A=J('DEPTH4-CASE.json');S=J('SOURCE-cases.json');G=J('SOURCE-GROUPS.json')['eight_packet_cohorts'][g];assert g==P['cohort'] and list(C)==P['keys'] and set(C)==set(O) and not set(C)&(set(P['accepted'])|set(P['activeExcluded'])|set(P['newAccepted'])|set(P['heldV3'])) and not P['v3Patches'] and not P['h1Patches']
# The stopped run is materialized and exact, not inferred from provider order alone.
L=J('STOPPED-RECEIPT.json');F=L['begunWithoutVerdict'];rows={r['key']:r for r in L['actualAccepted']};assert L['status']=='PARTIAL_ACTUAL_TWO_MAPS_ACCEPTED_ONE_SCOPE_KILLED_28_UNBEGUN' and L['source']['g']==g=='32' and L['source']['run']==P['stoppedRun'] and L['source']['job']==P['stoppedJob'] and L['provider']['status']=='completed' and L['provider']['conclusion']=='failure' and F['key']==P['stoppedFailure'] and F['key'] in P['heldV3'] and F['providerExit']==137 and set(rows)==set(P['newAccepted']) and L['priorAccepted']==P['accepted'] and L['excludedEarlierPilot']==P['activeExcluded'];old=P['originalResidualKeys'];assert list(rows)==old[:2] and old[2]==F['key'] and [r['key']for r in L['unbegun']]==old[3:] and set(C)=={r['key']for r in L['unbegun']} and set(old)==set(G['keys'])-set(P['accepted'])-set(P['activeExcluded']) and sha((p/'STOPPED-RAW.zip').read_bytes())==P['stoppedArtifactSHA']==L['artifactSHA256']
for r in L['unbegun']:assert C[r['key']]=={a:b for a,b in r.items()if a in C[r['key']]}
with zipfile.ZipFile(p/'STOPPED-RAW.zip')as z:
 assert z.testzip()is None;get=lambda k,f:z.read(next(n for n in z.namelist()if n.endswith('/'+k+'/'+f)));assert not any(n.endswith('/'+F['key']+'/verdict.json')for n in z.namelist());l=json.loads(get(F['key'],'tests/lineage.json'));assert l['sha256']==F['sha256'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not l['present'] and not get(F['key'],'metrics.txt');assert any('Q7_END '+F['key']+' 137' in x for x in F['beginEnd'])
 for f,h in F['rawSHA'].items():assert sha(get(F['key'],f))==h
 for k,r in rows.items():
  for f,h in r['rawSHA'].items():assert sha(get(k,f))==h
for f,x in P['pins'].items():assert sha((p/f).read_bytes())==x['sha256']
Ls={k:J('ledger-'+k+'.json')for k in P['ledgers']};E={r['key']:r for d in Ls.values()for r in d['rows']};assert set(P['accepted'])==set(E)&set(G['keys']) and all(d['actualAccepted']==len(d['rows'])for d in Ls.values());hs={c['sha256']:k for k,c in S.items()};seen=set();ext=set();files=set()
for k,c in C.items():
 o=O[k];assert o==S[k];deps=[hs[h]for h in c['ordered_proposed_ancestor_sha256'] if h in hs];req=[a for a in deps if a in C];other=[a for a in deps if a not in C];assert c['requires']==req and c['external_requires']==other and set(req)<=seen and set(other)<=set(E);ext.update(other);seen.add(k);assert {a:b for a,b in c.items()if a not in ('requires','external_requires')}==o;assert c['file']==('reductions/'+c['target']+'.R1.lean'if c['subgoals']else 'proofs/'+c['target']+'.lean')
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):
  b=(p/f).read_bytes();x=P['sourceFiles'][f];assert sha(b)==h==x['sha256']==x['oldSHA'] and x['patch']=='none';files.add(f)
 for f,prev in zip(c['inputs'][1:]+[c['file']],c['inputs']):assert ('import OMAReductions.R_'+pathlib.Path(prev).stem.replace('.','_')+'\n').encode()in (p/f).read_bytes()
assert files==set(P['sourceFiles']) and ext==set(A)==set(P['external'])
for k in A:assert A[k]==S[k] and E[k]['sourceSHA']==A[k]['sha256']
if mode=='--source-only':print('NONFINAL_SOURCE_ONLY',g,len(C));sys.exit(0)
for k,a in A.items():
 r=E[k];assert r['sourceSHA']==a['sha256'] and r['guard']=='OMA guard: ok' and r['subgoals']==a['subgoals'] and r['orderedAncestors']==[dict(path=f,sha256=h)for f,h in zip(a['inputs'],a['ordered_proposed_ancestor_sha256'])];z=p/f'provider-{r["artifact"]}.zip';assert sha(z.read_bytes())==r['zipSHA']
 with zipfile.ZipFile(z)as Z,tempfile.TemporaryDirectory()as t:
  assert Z.testzip()is None;T=pathlib.Path(t)
  for f,h in r['rawSHA'].items():
   n=[n for n in Z.namelist()if n.endswith('/'+k+'/'+f)];assert len(n)==1;b=Z.read(n[0]);assert sha(b)==h;dest=T/f;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(T)],check=True)
print('COHORT_ACTUAL_PLAN',g,len(C),'whole nonfinal sibling DFS',P['selectedRoots'],'held maps',len(P['heldV3']))
