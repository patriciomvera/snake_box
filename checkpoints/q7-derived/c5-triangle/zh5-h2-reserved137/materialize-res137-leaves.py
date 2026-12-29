import pathlib,hashlib,json,subprocess,re,shutil,sys,zipfile
d,s,t,a,p,oma=map(pathlib.Path,sys.argv[1:7]);group=sys.argv[7]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def H(b):return hashlib.sha256(b).hexdigest()
def git(root,*a):return subprocess.check_output(['git','-C',str(root),*a],text=True).strip()
assert git(d,'rev-parse','HEAD')=='9074afb635c8e83720146cba4f38e48f6df2183b'
assert git(s,'rev-parse','HEAD')=='65f16205b5ed77f20a148b411d39c6608fbd5122'
assert git(t,'rev-parse','HEAD')=='4e63dfb008aa036d6b8f97c0176c5453a7b826d2'
assert git(a,'rev-parse','HEAD')=='b3071a1e8fc87d1c6085885eb428d8968131c115'
assert git(oma,'rev-parse','HEAD')=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not git(oma,'status','--porcelain')
h=d/'checkpoints/q7-derived/c5-triangle/zh5-h2-reserved137/EXACT-137-PREFLIGHT-HANDOFF.json';assert sha(h)=='bc513d8cc212d088ae899269d63cf9c3a6137bb4262f3c6b53413a0d0e4a6243'
j=json.loads(h.read_bytes());catalog=j['ancestor_catalog'];g=next(g for g in j['groups'] if g['id']==group)
bykey={c['key']:c for c in g['cases']}
ledger=a/'checkpoints/q7-derived/acceptance-ledger/c5-reserved137-root44-52557697065'/(group+'-ACTUAL-ACCEPTED.json')
l=json.loads(ledger.read_bytes());assert l['schema']=='q7.strict-acceptance-ledger.v1' and l['status']=='ACTUAL_ACCEPTED_ONLY' and l['group']==group and l['actual']==l['expected']==len(g['roots']) and l['sourceRef']==git(s,'rev-parse','HEAD') and l['handoffRef']==git(d,'rev-parse','HEAD') and l['checker']==git(oma,'rev-parse','HEAD')
zpath=a/l['rawZipPath'];assert sha(zpath)==l['zipSHA'];rows={r['key']:r for r in l['rows']};assert set(rows)==set(g['roots'])
p.mkdir();(p/'reductions').mkdir();(p/'proofs').mkdir()
for k,v in catalog.items():
 assert sha(s/v['path'])==v['sha256']
 if v.get('receiptRef'):
  rr=s/v['receiptRef'].split(':',1)[1]
  for f,h in v['rawHashes'].items():assert sha(rr/f)==h
  proof=json.loads((rr/'verdict.json').read_text());assert proof['ok'] and proof['verdict']=='accepted' and 'OMA guard: ok' in proof['log']
  ax=re.search(r'depends on axioms:\s*\[([^\]]*)\]',proof['log']);assert ax and set(re.split(r',\s*',ax[1].strip()))<={'propext','Classical.choice','Quot.sound'}
with zipfile.ZipFile(zpath) as z:
 assert z.testzip() is None and z.read('root-run/keys.txt').decode().splitlines()==g['roots']
 for k in g['roots']:
  r=rows[k];c=bykey[k];assert r['sourceSHA']==c['source_sha256'] and r['target']==c['target'] and r['file']==c['file'] and r['subgoals']==c['subgoals'] and r['guard'] and r['run']==52557697065
  assert r['orderedAncestors']==[{'file':catalog[a]['file'],'sha256':catalog[a]['sha256']} for a in c['ordered_ancestors']]
  f={key:z.read('root-run/receipts/'+k+'/'+key) for key in r['raw']};assert all(H(f[key])==val for key,val in r['raw'].items())
  assert H(f['verdict.json'])==r['verdictSHA']
  for row in f['checked.sha256'].decode().splitlines():
   digest,name=row.split('  ');assert H(f[name])==digest
  v=json.loads(f['verdict.json']);line=json.loads(f['tests/lineage.json']);assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and line['rev']==l['checker'] and line['sha256']==r['sourceSHA'] and not line['present']
  ax=re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log']);assert ax and set(re.split(r',\s*',ax[1].strip()))<={'propext','Classical.choice','Quot.sound'}
  assert z.read('root-run/receipts/'+k+'/tests/candidate').decode().strip()==c['file']
print('EXACT_ACTUAL_ROOTS',group,len(rows),flush=True)
shutil.copyfile(ledger,p/ledger.name);shutil.copyfile(zpath,p/zpath.name)
t=t/'checkpoints/q7-zh5-h4-h2-h4-mismatch-whole49'
for row in (t/'oma-objects.txt').read_text().splitlines():
 blob,h,name=row.split();assert git(oma,'rev-parse','HEAD:'+name)==blob and sha(oma/name)==h
cases={}
for c in g['cases']:
 f=s/c['source_path'];assert sha(f)==c['source_sha256'] and f.stat().st_size==c['source_bytes']
 if c['key'] in g['roots']:continue
 assert c['kind']=='proof' and c['subgoals']==0 and c['file']=='proofs/'+c['target']+'.lean' and set(c['requires'])<=set(rows)
 assert c['inputs']==['reductions/'+a+'.lean' for a in c['ordered_ancestors'][2:]]
 assert 'OMAReductions.R_'+c['ordered_ancestors'][-1].replace('.','_') in f.read_text().splitlines()[0]
 look=subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--base-paths',c['file']],text=True).splitlines()
 assert not git(oma,'--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look)
 assert json.loads(subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--code',str(f)],text=True))['ok']
 for a1 in c['ordered_ancestors'][2:]:
  v=catalog[a1];assert v['actual'] or a1 in [bykey[k]['problem'] for k in c['requires']]
  shutil.copyfile(s/v['path'],p/v['file'])
 shutil.copyfile(f,p/c['file']);cases[c['key']]={**c,'sha256':c['source_sha256'],'requires':[],'actualRootRequires':c['requires']}
assert list(cases)==[k for gg in g['terminalGroups'] for k in gg] and len(cases)=={'reserved1':36,'reserved2':40,'reserved3':17}[group]
(p/'cases.json').write_text(json.dumps(cases,indent=2)+'\n');(p/'keys.txt').write_text('\n'.join(cases)+'\n')
for f in ['check-leaves.sh','validate.py','pins.py','oma-main.txt','oma-objects.txt','fetch-inputs.py']:shutil.copyfile(t/f,p/f)
r=(t/'run-first.sh').read_text()
head=r[:r.index("echo 'e961")]+'''test "$(git -C "$oma" rev-parse HEAD)" = "$OMA_LINT_BASE"
test -z "$(git -C "$oma" status --porcelain)"
cp "$pkg/keys.txt" "$run/keys.txt"
if [[ "${PLAN_ONLY:-0}" = 1 ]];then cat "$run/keys.txt";exit 0;fi
'''
tail=r[r.index('lean --version |grep'):].replace('ZH5_MISMATCH49_FIRST6_ACTUAL_ACCEPTED','ZH5_RESERVED137_TERMINALS_ACTUAL_ACCEPTED')
(p/'run-leaves.sh').write_text(head+tail)
(p/'SHA256SUMS').write_text('\n'.join(sha(f)+'  '+str(f.relative_to(p)) for f in sorted(p.rglob('*')) if f.is_file())+'\n')
print('EXACT_LEAF_PLAN',group,len(cases),sha(p/'SHA256SUMS'),flush=True)
