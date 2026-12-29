import pathlib,json,hashlib,zipfile,subprocess,re,shutil,sys
d,prior,front,t,p,oma=map(pathlib.Path,sys.argv[1:]);H=lambda b:hashlib.sha256(b).hexdigest();sha=lambda p:H(p.read_bytes())
def git(root,*a):return subprocess.check_output(['git','-C',str(root),*a],text=True).strip()
assert git(d,'rev-parse','HEAD')=='8484d86944dcafa0065d8cf68b2117f26bbf46b1'
assert git(prior,'rev-parse','HEAD')=='28440385fea3f2181d25b1ec4fb4728f68a09660'
assert git(front,'rev-parse','HEAD')=='a9dabfe40c598d66fb4fe325b98611ef01f8b4f0'
assert git(t,'rev-parse','HEAD')=='4e63dfb008aa036d6b8f97c0176c5453a7b826d2'
assert git(oma,'rev-parse','HEAD')=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not git(oma,'status','--porcelain')
base=pathlib.Path('checkpoints/q7-derived/U-nine-new-certified-roots-cnf-v1/U60a7-indexed-bank-source-v1')
src=d/base/'lane6-balanced-continuation-source-only';q=prior/base/'lane1-6-first-packets-stage';h=src/'SOURCE-AUDIT.json';assert sha(h)=='2e2ce522bb0f55fba58622f61b7dc04b2f9826e16c3c04c4cdb787f3025de9b8'
m=json.loads(h.read_bytes());assert m['lane']==6 and len(m['files'])==len(m['roots'])==9 and len(m['cohorts'])==10
for name,a in m['files'].items():assert sha(src/name)==a['sha256'] and (src/name).stat().st_size==a['bytes']
c=m['roots'][0];x=src/c['file'];assert c['file']=='reductions/'+c['target']+'.R1.lean' and sha(x)==c['sourceSHA']=='341d4e3605f49647f3d5049f49c4490b7e051fcd837858258a7d61ecd1206dc7' and c['midCount']==6728 and c['inputCut']==65362 and c['outputCut']==77750
f=front/'checkpoints/q7-derived/acceptance-ledger/u60a7-lane6-composition/FIRST-STAGE-ACTUAL42-FRONTIER.json';assert sha(f)=='d0d411db0c49c35506ba418e5c623c1389893863cf79d3d47f95906f33c7e3da'
j=json.loads(f.read_bytes());assert j['nodes']==42 and len(j['edges'])==41 and len(j['frontier'])==1 and all(j['checks'].values())
r=j['rows'][0];parent=json.loads((q/'REPRESENTATIVE-CASES.json').read_bytes())[r['key']];assert j['frontier'][0]['target']==c['target'] and j['rootSource']==m['parentSource']==parent['sha256']==r['sourceSHA']=='fc5256adaf830d0868c1ae411e038c7d6a5f6367b0e907ca1c57470604b4f634' and c['target']==parent['file'][11:-5]+'.H2'
assert j['frontier'][0]['inputGatherRows']==6938 and j['frontier'][0]['outputCanonicalRows']==6125
assert j['frontier'][0]['requiredStageInputs']==parent['inputs']+[parent['file']] and len(parent['inputs'])==10
assert 'OMAReductions.R_'+pathlib.Path(parent['file']).stem.replace('.','_') in x.read_text().splitlines()[0]
l=json.loads((q/'ACTUAL-REP-g6.json').read_bytes());assert sha(q/'ACTUAL-REP-g6.json')=='8471bbbe6819362da718ec47adb46c11d13e3e562c603fadb3cf29a6f9d9d17e' and l['rows'][0]==r
zpath=q/'REP-g6-RAW.zip';assert sha(zpath)==l['artifactSHA']=='019c42a891fbbd908800ac97cbce4aad5b067b9747e4aa5558636593d8453bca'
with zipfile.ZipFile(zpath) as z:
 assert z.testzip() is None
 raw={}
 for k,hh in r['rawFileSHAs'].items():
  names=[x for x in z.namelist() if x.endswith('/receipts/'+r['key']+'/'+k)];assert len(names)==1;raw[k]=z.read(names[0]);assert H(raw[k])==hh
 for line in raw['checked.sha256'].decode().splitlines():
  hh,k=line.split(maxsplit=1);assert H(raw[k])==hh
 v=json.loads(raw['verdict.json']);lin=json.loads(raw['tests/lineage.json']);aa=json.loads(raw['tests/ancestors.json']);assert H(raw['verdict.json'])==r['verdictSHA']=='b3d6c38fcd2e288668244e214ca3ec58779146214a64573e20d3f02f14753e85' and v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and lin['sha256']==parent['sha256']==r['sourceSHA'] and lin['rev']==r['checker'] and not lin['present'] and aa['ok'] and aa['checked']==r['orderedAncestors'] and len(aa['checked'])==14
 assert aa['checked'][:10]==['OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean' for x in reversed(parent['inputs'])]
 assert set(r['axioms'])<={'propext','Classical.choice','Quot.sound'}
 assert v['file']==parent['file'] and len(v['hypotheses'])==2
pins={a['path']:a['sha256'] for a in json.loads((q/'CHAIN-PINS.json').read_bytes())}
p.mkdir();(p/'reductions').mkdir()
for name in parent['inputs']+[parent['file']]:assert sha(q/name)==pins[name];shutil.copyfile(q/name,p/name)
for name in ['ACTUAL-REP-g6.json','REP-g6-RAW.zip','CHAIN-PINS.json']:shutil.copyfile(q/name,p/name)
shutil.copyfile(f,p/f.name)
assert json.loads(subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--code',str(x)],text=True))['ok']
look=subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--base-paths',c['file']],text=True).splitlines();assert not git(oma,'--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look)
shutil.copyfile(x,p/c['file']);key='u60_lane6_h2_top';cases={key:{**c,'sha256':c['sourceSHA'],'subgoals':2,'inputs':parent['inputs']+[parent['file']],'requires':[]}}
(p/'cases.json').write_text(json.dumps(cases,indent=2)+'\n');(p/'keys.txt').write_text(key+'\n')
t=t/'checkpoints/q7-zh5-h4-h2-h4-mismatch-whole49'
for row in (t/'oma-objects.txt').read_text().splitlines():
 blob,hh,name=row.split();assert git(oma,'rev-parse','HEAD:'+name)==blob and sha(oma/name)==hh
for name in ['check-leaves.sh','validate.py','pins.py','oma-main.txt','oma-objects.txt','fetch-inputs.py']:shutil.copyfile(t/name,p/name)
r=(t/'run-first.sh').read_text();head=r[:r.index("echo 'e961")]+'''test "$(git -C "$oma" rev-parse HEAD)" = "$OMA_LINT_BASE"
test -z "$(git -C "$oma" status --porcelain)"
cp "$pkg/keys.txt" "$run/keys.txt"
if [[ "${PLAN_ONLY:-0}" = 1 ]];then cat "$run/keys.txt";exit 0;fi
'''
tail=r[r.index('lean --version |grep'):].replace('ZH5_MISMATCH49_FIRST6_ACTUAL_ACCEPTED','U60_LANE6_H2_TOP_ACTUAL_ACCEPTED');(p/'run-sole.sh').write_text(head+tail)
(p/'SHA256SUMS').write_text('\n'.join(sha(f)+'  '+str(f.relative_to(p)) for f in sorted(p.rglob('*')) if f.is_file())+'\n');print('EXACT_U60L6_TOP_SOLE_PLAN',sha(p/'SHA256SUMS'))
