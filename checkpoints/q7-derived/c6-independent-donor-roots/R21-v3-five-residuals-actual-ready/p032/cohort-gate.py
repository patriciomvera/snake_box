import pathlib,json,hashlib,sys,zipfile,tempfile,subprocess,re,importlib.util
p=pathlib.Path(sys.argv[1]);g=sys.argv[2];mode=sys.argv[3];assert mode in ('--actual','--source-only');J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest();P=J('COHORT.json');C=J('cases.json');O=J('ORIGINAL-CASES.json');A=J('DEPTH4-CASE.json');S=J('SOURCE-cases.json');G=J('SOURCE-GROUPS.json')['eight_packet_cohorts'][g];H=J('H1.json')['cases'];V=J('V3.json')['records'];assert g==P['cohort'] and list(C)==P['keys'] and set(C)==set(O) and not set(C)&(set(P['accepted'])|set(P['activeExcluded'])) and P['keys']==[k for k in G['keys']if k not in set(P['accepted'])|set(P['activeExcluded'])]
assert P['activeExcluded']==(['r21_eighth032_022']if g=='32'else [])
Ls={k:J('ledger-'+k+'.json')for k in P['ledgers']};E={r['key']:r for d in Ls.values()for r in d['rows']};F=next(d for k,d in Ls.items()if 'v3'in k);assert F['failure']['key']==P['priorFailure'] and set(C)==({F['failure']['key']}|set(F['failure']['unbegun']))-set(P['activeExcluded']) and set(P['accepted'])==set(E)&set(G['keys']) and all(d['actualAccepted']==len(d['rows'])for d in Ls.values())
for f,x in P['pins'].items():assert sha((p/f).read_bytes())==x['sha256']
V3INV=re.compile(rb'(\(Classical\.choose [\w.]+\.c6MidBank\) )\((\d+\+j\.val)\)(?= =)');HINV=re.compile(rb'(\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6MidBank\)) \((\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6MidBank\))\)') # not used: no H1 remaining
spec=importlib.util.spec_from_file_location('fix',p/'emit-final-map-overlay.py');M=importlib.util.module_from_spec(spec);spec.loader.exec_module(M);hs={c['sha256']:k for k,c in S.items()};seen=set();ext=set();files=set();v3=[]
for k,c in C.items():
 o=O[k];assert o==S[k];deps=[hs[h]for h in c['ordered_proposed_ancestor_sha256']if h in hs];req=[a for a in deps if a in C];other=[a for a in deps if a not in C];assert c['requires']==req and c['external_requires']==other and set(req)<=seen and set(other)<=set(E);ext.update(other);seen.add(k)
 assert {a:b for a,b in c.items()if a not in ('requires','external_requires','sha256','bytes')}=={a:b for a,b in o.items()if a not in ('sha256','bytes')}
 assert c['file']==('reductions/'+c['target']+'.R1.lean'if c['subgoals'] else 'proofs/'+c['target']+'.lean')
 for f,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):
  b=(p/f).read_bytes();x=P['sourceFiles'][f];assert sha(b)==h==x['sha256'];files.add(f)
  if f==c['file'] and k in V:
   r=V[k];assert x['patch']=='v3' and x['oldSHA']==o['sha256']==r['original']['sha256'] and r['original']==o and r['newSha256']==h;old=V3INV.sub(rb'\1\2',b);new,n=M.fix(old);assert sha(old)==o['sha256'] and b==new and n==r['pages'] and len(b)==r['newBytes'];v3.append(k)
  else:assert x['patch']=='none' and x['oldSHA']==h
 for f,prev in zip(c['inputs'][1:]+[c['file']],c['inputs']):assert ('import OMAReductions.R_'+pathlib.Path(prev).stem.replace('.','_')+'\n').encode()in (p/f).read_bytes()
assert files==set(P['sourceFiles']) and sorted(v3)==P['v3Patches'] and not P['h1Patches'] and ext==set(A)==set(P['external'])
for k in A:assert A[k]==S[k] and E[k]['sourceSHA']==A[k]['sha256']
if mode=='--source-only':print('V3_RESIDUAL_SOURCE_ONLY',g,len(C),len(v3));sys.exit(0)
for k,a in A.items():
 r=E[k];assert r['sourceSHA']==a['sha256'] and r['guard']=='OMA guard: ok' and r['subgoals']==a['subgoals'] and r['orderedAncestors']==[dict(path=f,sha256=h)for f,h in zip(a['inputs'],a['ordered_proposed_ancestor_sha256'])];z=p/f'provider-{r["artifact"]}.zip';assert sha(z.read_bytes())==r['zipSHA']
 with zipfile.ZipFile(z)as Z,tempfile.TemporaryDirectory()as t:
  assert Z.testzip()is None;T=pathlib.Path(t)
  for f,h in r['rawSHA'].items():
   n=[n for n in Z.namelist()if n.endswith('/'+k+'/'+f)];assert len(n)==1;b=Z.read(n[0]);assert sha(b)==h;dest=T/f;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
  subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),k,str(T)],check=True)
print('COHORT_ACTUAL_PLAN',g,len(C),len(v3),'accepted excluded',len(P['accepted']),'active excluded',len(P['activeExcluded']))
