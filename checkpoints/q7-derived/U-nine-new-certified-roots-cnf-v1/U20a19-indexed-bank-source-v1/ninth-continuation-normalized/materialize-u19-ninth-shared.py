import pathlib,hashlib,json,subprocess,re,shutil,sys,zipfile
d,old,a,p,oma=map(pathlib.Path,sys.argv[1:6]);side=sys.argv[6]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
H=lambda b:hashlib.sha256(b).hexdigest()
def git(root,*args):return subprocess.check_output(['git','-C',str(root),*args],text=True).strip()
assert git(d,'rev-parse','HEAD')=='1bfa59eadd00ad2881ba15aab0bbce584cfdcf19'
assert git(old,'rev-parse','HEAD')=='17af37535c0eba60eefa63afc1857d4cc4194dec'
assert git(a,'rev-parse','HEAD')=='4a6ab54b8939a198abaf1939fb1c60d41ba92e4f'
assert git(oma,'rev-parse','HEAD')=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not git(oma,'status','--porcelain')
base=pathlib.Path('checkpoints/q7-derived/U-nine-new-certified-roots-cnf-v1/U20a19-indexed-bank-source-v1')
s=d/base/'ninth-continuation-normalized'/side;h=s/'EXACT-HANDOFF.json'
assert sha(h)=={'left':'f03a171aeb12ca67b8253767a852484fcef2e8cf5a30c47b5959f5cf59eef211','right':'0874f2114f72cd27c9ad418c4e010a866877f91a33e11f002d3443ac7a92abc1'}[side]
j=json.loads(h.read_bytes());c=j['orderedCases'][0];assert j['priorHandoff']==git(old,'rev-parse','HEAD') and c['sourceOnly'] and j['allExactMasks']
assert c['file']==j['sharedRoot']=='reductions/'+c['target']+'.R1.lean' and c['subgoals']==2
x=s/c['file'];assert sha(x)==c['sha256']=={'left':'84d370f72eac2d8859deb2ad497c69f0386840d2c4625d4d89457e063ec498d3','right':'700b4efee5b22dfe29eea7fe1c5d0b6eb475f02b76359f449d5e9bb1953b0050'}[side] and x.stat().st_size==c['bytes']
prev=old/base/'third-balanced-2826-4251-source-only/ninth-gather-seed-7101-7866/EXACT-NINTH-PREFLIGHT-HANDOFF.json'
assert sha(prev)=='e541026f92c8ce7015e04592293f1398b4fa2c5fb02d319a73e6c0134387f62e'
m=json.loads(prev.read_bytes());pc=m['cases'][0];assert m['readySelector']==['u19_ninth_mid7866'] and pc['source_sha256']==j['parentSourceSHA']
cat=m['ancestor_catalog']
anc=c['orderedAncestors'];assert len(anc)==15 and [a['path'] for a in anc]==pc['ordered_ancestors']+[pc['file']]
p.mkdir();(p/'reductions').mkdir()
for q in anc[:-1]:
 v=cat[q['path']];assert v['actual'] and q['sha256']==v['sha256']==sha(old/v['sourcePath']);shutil.copyfile(old/v['sourcePath'],p/q['path'])
 if v.get('rawRef'):
  z=json.loads((old/v['rawRef'].split(':',1)[1]).read_bytes());f=z['raw'];assert all(H(f[k].encode())==hh for k,hh in z['hashes'].items());assert H(f['verdict.json'].encode())==v['verdictSHA'];vv=json.loads(f['verdict.json']);assert vv['ok'] and vv['verdict']=='accepted' and 'OMA guard: ok' in vv['log']
assert sha(old/pc['source_path'])==anc[-1]['sha256']==pc['source_sha256'];shutil.copyfile(old/pc['source_path'],p/pc['file'])
ledger=a/'checkpoints/q7-derived/acceptance-ledger/u19-ninth-mid7866-52559160970/ACTUAL-ACCEPTED.json';l=json.loads(ledger.read_bytes());assert l['status']=='ACTUAL_ACCEPTED_ONLY' and l['actual']==l['expected']==1 and l['sourceRef']==git(old,'rev-parse','HEAD')
r=l['rows'][0];assert r['key']==pc['key'] and r['sourceSHA']==pc['source_sha256'] and r['file']==pc['file'] and r['orderedAncestors']==[[q['path'],q['sha256']] for q in anc[:-1]] and r['guard'] and r['checker']==git(oma,'rev-parse','HEAD') and c['target'] in r['expectedChildren'] and r['run']==52559160970
zp=a/l['rawZipPath'];assert sha(zp)==l['zipSHA']=='b7da3b5acd1dfbb519b7b066e149d417e7a797246a5c2a70c2e0054c5d957e1a'
with zipfile.ZipFile(zp) as z:
 assert z.testzip() is None and z.read('mid-run/keys.txt').decode().splitlines()==[pc['key']]
 f={k:z.read('mid-run/receipts/'+pc['key']+'/'+k) for k in r['raw']}
 assert all(H(f[k])==hh for k,hh in r['raw'].items())
 for row in f['checked.sha256'].decode().splitlines():
  hh,k=row.split('  ');assert H(f[k])==hh
 assert H(f['verdict.json'])==r['verdictSHA'];v=json.loads(f['verdict.json']);ln=json.loads(f['tests/lineage.json'])
 assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and ln['rev']==r['checker'] and ln['sha256']==r['sourceSHA'] and not ln['present']
 ax=re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log']);assert ax and set(re.split(r',\s*',ax[1].strip()))<={'propext','Classical.choice','Quot.sound'}
shutil.copyfile(ledger,p/ledger.name);shutil.copyfile(zp,p/zp.name)
assert 'OMAReductions.R_'+pathlib.Path(anc[-1]['path']).stem.replace('.','_') in x.read_text().splitlines()[0]
assert json.loads(subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--code',str(x)],text=True))['ok'];look=subprocess.check_output(['python3','-I',str(oma/'tools/lint.py'),'--base-paths',c['file']],text=True).splitlines();assert not git(oma,'--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look)
shutil.copyfile(x,p/c['file']);key='u19_ninth_shared_'+side
cases={key:{**c,'inputs':[q['path'] for q in anc],'requires':[]}}
(p/'cases.json').write_text(json.dumps(cases,indent=2)+'\n');(p/'keys.txt').write_text(key+'\n')
t=old/base/'next-balanced-2176-2826-four-finalmap-stage';rt=old/base/'third-balanced-2826-4251-source-only'/'run-eighth-gather.sh'
for row in (t/'oma-objects.txt').read_text().splitlines():
 blob,hh,name=row.split();assert git(oma,'rev-parse','HEAD:'+name)==blob and sha(oma/name)==hh
for f in ['check-leaves.sh','validate.py','pins.py','oma-main.txt','oma-objects.txt','fetch-inputs.py']:shutil.copyfile(t/f,p/f)
r=rt.read_text()
head=r[:r.index("echo 'efcd6")]+'''test "$(git -C "$oma" rev-parse HEAD)" = "$OMA_LINT_BASE"
test -z "$(git -C "$oma" status --porcelain)"
cp "$pkg/keys.txt" "$run/keys.txt"
if [[ "${PLAN_ONLY:-0}" = 1 ]];then cat "$run/keys.txt";exit 0;fi
'''
tail=r[r.index('lean --version |grep'):].replace('U19_EIGHTH_GATHER7101_ACTUAL_ACCEPTED','U19_NINTH_SHARED_ACTUAL_ACCEPTED')
(p/'run-sole.sh').write_text(head+tail);(p/'SHA256SUMS').write_text('\n'.join(sha(f)+'  '+str(f.relative_to(p)) for f in sorted(p.rglob('*')) if f.is_file())+'\n')
print('EXACT_SHARED_ROOT_DRY_PLAN',side,key,sha(p/'SHA256SUMS'),flush=True)
