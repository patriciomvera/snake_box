import pathlib,hashlib,json,subprocess,re,shutil,sys
d,p,oma=map(pathlib.Path,sys.argv[1:4])
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
shat=lambda x:hashlib.sha256(x.encode()).hexdigest()
def git(root,*a):return subprocess.check_output(['git','-C',str(root),*a],text=True).strip()
assert git(d,'rev-parse','HEAD')=='17af37535c0eba60eefa63afc1857d4cc4194dec'
assert git(oma,'rev-parse','HEAD')=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not git(oma,'status','--porcelain')
base=d/'checkpoints/q7-derived/U-nine-new-certified-roots-cnf-v1/U20a19-indexed-bank-source-v1'
h=base/'third-balanced-2826-4251-source-only/ninth-gather-seed-7101-7866/EXACT-NINTH-PREFLIGHT-HANDOFF.json'
assert sha(h)=='e541026f92c8ce7015e04592293f1398b4fa2c5fb02d319a73e6c0134387f62e'
j=json.loads(h.read_bytes());c=j['cases'][0];cat=j['ancestor_catalog']
assert j['readySelector']==[c['key']]==['u19_ninth_mid7866'] and not c['requires'] and len(j['heldRepresentative'])==5 and j['claim']['noPendingOrAcceptedOverlap']
x=d/c['source_path'];assert x.stat().st_size==c['source_bytes'] and sha(x)==c['source_sha256']=='57d02d7647292912d5f995a43ed47de6bc69b3a73f679d7b4af9a2f922cb776e'
assert c['file']=='reductions/'+c['target']+'.R1.lean';assert 'OMAReductions.R_'+pathlib.Path(c['ordered_ancestors'][-1]).stem.replace('.','_') in x.read_text().splitlines()[0]
p.mkdir();(p/'reductions').mkdir();(p/'actual').mkdir()
for i,k in enumerate(c['ordered_ancestors']):
 v=cat[k];assert v['actual'] and sha(d/v['sourcePath'])==v['sha256'];assert i==0 or k.startswith(c['ordered_ancestors'][i-1][:-5]+'.H')
 shutil.copyfile(d/v['sourcePath'],p/k)
 if v.get('rawRef'):
  q=d/v['rawRef'].split(':',1)[1];r=json.loads(q.read_text());f=r['raw'];vv=json.loads(f['verdict.json'])
  assert vv['ok'] and vv['verdict']=='accepted' and 'OMA guard: ok' in vv['log'];assert shat(f['verdict.json'])==v['verdictSHA']
  a=re.search(r'depends on axioms:\s*\[([^\]]*)\]',vv['log']);assert a and set(re.split(r',\s*',a[1].strip()))<={'propext','Classical.choice','Quot.sound'}
  assert all(shat(f[k])==digest for k,digest in r['hashes'].items())
  assert all(shat(f[k])==digest for digest,k in (l.split('  ') for l in f['checked.sha256'].splitlines()))
  line=json.loads(f['tests/lineage.json']);assert line['rev']==j['checker'] and line['sha256']==v['sha256']==r['sourceSHA'] and not line['present']
  assert r['ordered_ancestors']==[[k,cat[k]['sha256']] for k in c['ordered_ancestors'][:i]]
  shutil.copyfile(q,p/'actual'/q.name);print('EXACT_PRIOR_RAW',q.name)
assert len(c['ordered_ancestors'])==14
assert json.loads(subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--code',str(x)],text=True))['ok']
look=subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--base-paths',c['file']],text=True).splitlines();assert not git(oma,'--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look)
shutil.copyfile(x,p/c['file'])
t=base/'next-balanced-2176-2826-four-finalmap-stage';rt=base/'third-balanced-2826-4251-source-only'/'run-eighth-gather.sh'
for row in (t/'oma-objects.txt').read_text().splitlines():
 blob,hsh,name=row.split();assert git(oma,'rev-parse','HEAD:'+name)==blob and sha(oma/name)==hsh
for f in ['check-leaves.sh','validate.py','pins.py','oma-main.txt','oma-objects.txt','fetch-inputs.py']:
 shutil.copyfile(t/f,p/f)
cases={c['key']:{**c,'sha256':c['source_sha256'],'inputs':c['ordered_ancestors']}}
(p/'cases.json').write_text(json.dumps(cases,indent=2)+'\n');(p/'keys.txt').write_text(c['key']+'\n')
r=rt.read_text()
head=r[:r.index('echo \'efcd6')]+'''test "$(git -C "$oma" rev-parse HEAD)" = "$OMA_LINT_BASE"
test -z "$(git -C "$oma" status --porcelain)"
cp "$pkg/keys.txt" "$run/keys.txt"
if [[ "${PLAN_ONLY:-0}" = 1 ]];then cat "$run/keys.txt";exit 0;fi
'''
tail=r[r.index('lean --version |grep'):].replace('U19_EIGHTH_GATHER7101_ACTUAL_ACCEPTED','U19_NINTH_MID7866_ACTUAL_ACCEPTED')
(p/'run-sole.sh').write_text(head+tail)
(p/'SHA256SUMS').write_text('\n'.join(sha(f)+'  '+str(f.relative_to(p)) for f in sorted(p.rglob('*')) if f.is_file())+'\n')
print('EXACT_SOLE_PLAN',c['key'],sha(p/'SHA256SUMS'))
