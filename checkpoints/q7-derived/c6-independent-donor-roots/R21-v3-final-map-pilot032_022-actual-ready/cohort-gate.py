import pathlib,json,hashlib,sys,zipfile,tempfile,re,subprocess
p=pathlib.Path(sys.argv[1]);g=sys.argv[2];mode=sys.argv[3];assert mode in ('--actual','--source-only');J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest();P=J('COHORT.json');C=J('cases.json');A=J('DEPTH4-CASE.json');assert g==P['cohort']=='r21_eighth032_022' and P['keys']==[g] and list(C)==[g];c=C[g];R=J('OVERLAY.json')['records'][g];o=R['original'];assert c==dict(o,sha256=R['newSha256'],bytes=R['newBytes'],requires=[]) and R['pages']==68 and o['sha256']==P['oldSHA'] and c['sha256']==P['newSHA'] and c['file']=='proofs/'+c['target']+'.lean'
for f,x in P['sources'].items():assert sha((p/f).read_bytes())==x['sha256']
for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):assert sha((p/f).read_bytes())==h==P['sourceFiles'][f]['sha256']
with tempfile.TemporaryDirectory() as t:
 d=pathlib.Path(t)/'fixed.lean';subprocess.run([sys.executable,'-I',str(p/'emit-final-map-overlay.py'),str(p/'ORIGINAL.lean'),str(d),o['sha256'],c['sha256']],check=True);assert d.read_bytes()==(p/c['file']).read_bytes()
for f,prev in zip(c['inputs'][1:]+[c['file']],c['inputs']):assert ('import OMAReductions.R_'+pathlib.Path(prev).stem.replace('.','_')+'\n').encode()in (p/f).read_bytes()
if mode=='--source-only':print('FINAL_MAP_SOURCE_ONLY',g);sys.exit(0)
assert set(A)=={'r21_eighth032_000','r21_eighth032_002','r21_eighth032_008'};F=J('ACTUAL-FAILURE.json');assert F['failure']['key']==g and F['failure']['case']['sha256']==o['sha256'] and g not in {r['key']for r in F['rows']} and 'maxErrors100' in F['failure']['reason'];assert F['rows'][0]['zipSHA']==P['sources']['provider-18170837683.zip']['sha256']
with zipfile.ZipFile(p/'provider-18170837683.zip')as z:
 assert z.testzip() is None
 get=lambda f:z.read(next(n for n in z.namelist()if n.endswith('/'+g+'/'+f)))
 v=json.loads(get('verdict.json'));l=json.loads(get('tests/lineage.json'));assert v.get('verdict')!='accepted' and l['sha256']==o['sha256'] and b'c6FinalRef' in get('check.log')
for fn,keys in P['ledgers'].items():
 if not keys:continue
 L=J(fn);assert L['actualAccepted']==len(L['rows'])
 for k in keys:
  row=next(r for r in L['rows']if r['key']==k);a=A[k];assert row['sourceSHA']==a['sha256'] and row['guard']=='OMA guard: ok' and row['subgoals']==a['subgoals'];i=c['inputs'].index(a['file']);assert a['inputs']==c['inputs'][:i] and a['ordered_proposed_ancestor_sha256']==c['ordered_proposed_ancestor_sha256'][:i] and a['sha256']==c['ordered_proposed_ancestor_sha256'][i];assert row['zipSHA']==P['sources'][f'provider-{row["artifact"]}.zip']['sha256'];
  with zipfile.ZipFile(p/f'provider-{row["artifact"]}.zip')as Z,tempfile.TemporaryDirectory()as t:
   assert Z.testzip()is None;T=pathlib.Path(t)
   for f,h in row['rawSHA'].items():
    n=[n for n in Z.namelist()if n.endswith('/'+k+'/'+f)];assert len(n)==1;b=Z.read(n[0]);assert sha(b)==h;o0=T/f;o0.parent.mkdir(parents=True,exist_ok=True);o0.write_bytes(b)
   subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(T)],check=True)
assert c['target'] in next(r for r in J('ACTUAL-PREFIX.json')['rows']if r['key']=='r21_eighth032_008')['expectedChildren'];print('COHORT_ACTUAL_PLAN',g,1,c['sha256'])
