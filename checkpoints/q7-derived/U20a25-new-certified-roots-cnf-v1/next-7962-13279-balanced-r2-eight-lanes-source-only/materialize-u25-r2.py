import pathlib,json,hashlib,re,subprocess,shutil,sys
d,prior,t,p,oma=map(pathlib.Path,sys.argv[1:])
sha=lambda q:hashlib.sha256(q.read_bytes()).hexdigest()
def git(root,*a):return subprocess.check_output(['git','-C',str(root),*a],text=True).strip()
assert git(d,'rev-parse','HEAD')=='ec102f49aa598c9cc64ca9a841cb082372e4b770'
assert git(prior,'rev-parse','HEAD')=='7c4fa3f0741ada5a464e3a640a68e3dd19441f5c'
assert git(t,'rev-parse','HEAD')=='4e63dfb008aa036d6b8f97c0176c5453a7b826d2'
assert git(oma,'rev-parse','HEAD')=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not git(oma,'status','--porcelain')
base=pathlib.Path('checkpoints/q7-derived/U20a25-new-certified-roots-cnf-v1')
s=d/base/'next-7962-13279-balanced-r2-eight-lanes-source-only';h=s/'EXACT-HANDOFF.json';v=prior/base/'indexed-bank-aggregate-v2-final-maps-stage'
assert sha(h)=='eadc1e2121e336ace365c1891280b50d285a014f4949dc8a395bd4b4e4532794'
j=json.loads(h.read_bytes());c=j['orderedCases'][0];assert j['sourceOnly'] and len(j['orderedCases'])==7 and len(j['lanes'])==8
x=s/c['file'];assert sha(x)==c['sha256']=='161cc7bbf9044193e320097b0fef9af397175953419e219fabb18079243d084e' and x.stat().st_size==c['bytes']
assert c['file']=='reductions/'+c['target']+'.R2.lean' and c['subgoals']==2 and c['orderedAncestors']==j['priorOrderedPins'] and len(c['orderedAncestors'])==14
assert sha(v/'CHAIN-PINS.json')=='1e053d0afaf4672911c37674714dcd2458735e446a112d4d32a041e239d0b937' and json.loads((v/'CHAIN-PINS.json').read_bytes())[:10]==c['orderedAncestors'][4:]
assert 'OMAReductions.R_'+pathlib.Path(c['orderedAncestors'][-1]['path']).stem.replace('.','_') in x.read_text().splitlines()[0]
p.mkdir();(p/'reductions').mkdir();(p/'actual').mkdir()
for i,a in enumerate(c['orderedAncestors']):
 q=(oma if i<4 else v)/a['path'];assert sha(q)==a['sha256']
 if i>=4:shutil.copyfile(q,p/a['path'])
assert sha(v/'ACTUAL-ANCESTOR-PINS.json')=='ec44edec7d8d6381a0197c9433c9f71ae3b55826afcb48354f3e4507720d4424'
actual=json.loads((v/'ACTUAL-ANCESTOR-PINS.json').read_bytes());outer=json.loads((v/'ACTUAL-OUTER-PINS.json').read_bytes());rows={**outer,'root':actual['root'],**{k:v for k,v in actual['midpoints'].items() if k!='mid05'}}
assert len(rows)==8 and [q['source'] for q in rows.values()]==[a['sha256'] for a in c['orderedAncestors'][6:]]
for k,row in rows.items():
 vd=v/'actual'/k/'verdict.json';ln=v/'actual'/k/'lineage.json';a=json.loads(vd.read_bytes());l=json.loads(ln.read_bytes())
 assert sha(vd)==row['verdictSHA'] and a['ok'] and a['verdict']=='accepted' and 'OMA guard: ok' in a['log'] and l['rev']==git(oma,'rev-parse','HEAD') and l['sha256']==row['source'] and not l['present']
 ax=re.search(r'depends on axioms:\s*\[([^\]]*)\]',a['log']);assert ax and set(re.split(r',\s*',ax[1].strip()))<={'propext','Classical.choice','Quot.sound'}
 (p/'actual'/k).mkdir();shutil.copyfile(vd,p/'actual'/k/vd.name);shutil.copyfile(ln,p/'actual'/k/ln.name)
assert rows['root']['verdictSHA']=='9cb8194adb44144f9e10ee7bd109730fdace55557e2d3fe94fafc694ebd1623f' and rows['mid04']['source']==j['parentSourceSHA'] and rows['mid04']['verdictSHA']=='52c016a52028c1d76312fafcb5021f32c1aa8f51a3c02c9d9082b9e85a878900'
for f in ['ACTUAL-ANCESTOR-PINS.json','ACTUAL-OUTER-PINS.json','CHAIN-PINS.json']:shutil.copyfile(v/f,p/f)
assert json.loads(subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--code',str(x)],text=True))['ok']
look=subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--base-paths',c['file']],text=True).splitlines();assert not git(oma,'--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look)
t=t/'checkpoints/q7-zh5-h4-h2-h4-mismatch-whole49'
for row in (t/'oma-objects.txt').read_text().splitlines():
 blob,hh,name=row.split();assert git(oma,'rev-parse','HEAD:'+name)==blob and sha(oma/name)==hh
for f in ['check-leaves.sh','pins.py','oma-main.txt','oma-objects.txt','fetch-inputs.py']:shutil.copyfile(t/f,p/f)
assert sha(t/'validate.py')=='df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1';val=(t/'validate.py').read_text();assert val.count("target+'.R1.lean'")==1
(p/'validate.py').write_text(val.replace("target+'.R1.lean'","target+'.R2.lean'"))
shutil.copyfile(x,p/c['file']);key='u25_h2_r2_top';cases={key:{**c,'inputs':[a['path'] for a in c['orderedAncestors'][4:]],'requires':[]}};(p/'cases.json').write_text(json.dumps(cases,indent=2)+'\n');(p/'keys.txt').write_text(key+'\n')
r=(t/'run-first.sh').read_text()
head=r[:r.index("echo 'e961")]+'''test "$(git -C "$oma" rev-parse HEAD)" = "$OMA_LINT_BASE"
test -z "$(git -C "$oma" status --porcelain)"
cp "$pkg/keys.txt" "$run/keys.txt"
if [[ "${PLAN_ONLY:-0}" = 1 ]];then cat "$run/keys.txt";exit 0;fi
'''
tail=r[r.index('lean --version |grep'):].replace('ZH5_MISMATCH49_FIRST6_ACTUAL_ACCEPTED','U25_H2_R2_TOP_ACTUAL_ACCEPTED')
(p/'run-sole.sh').write_text(head+tail);(p/'SHA256SUMS').write_text('\n'.join(sha(f)+'  '+str(f.relative_to(p)) for f in sorted(p.rglob('*')) if f.is_file())+'\n')
print('EXACT_SOLE_U25_R2_PLAN',sha(p/'SHA256SUMS'))
