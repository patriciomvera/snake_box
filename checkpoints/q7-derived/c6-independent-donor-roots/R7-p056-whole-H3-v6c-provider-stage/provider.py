"""One exact held direct H3 proof; actual stock checker, no submit or new search."""
import argparse,base64,hashlib,io,json,os,pathlib,re,shutil,subprocess,sys,tempfile,time,zipfile,concurrent.futures
D=pathlib.Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
KEY='r7_p056_H3_whole_v6c'
SOURCE_REF='a73da87589bfdb59e2a81cb69623f67f75b72eb3'
SOURCE_PATH='checkpoints/q7-derived/c6-independent-donor-roots/R7-p056-whole-H3-v6c-source-only'
SRC='19253cf624042b2e77a4d3680e857b3ab91eb23dd1076940f5d7c37000faace5'
CHECKER='802f9f5af5322212e4719d7f482b750c29cf6ea6'
FC='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
LEAN='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
ARCHIVE='890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
ENV=dict(os.environ,LEAN_NUM_THREADS='1',MALLOC_ARENA_MAX='2',GIT_TERMINAL_PROMPT='0',OMA_LINT_MERGED='1')
for k in ['HF_TOKEN','GH_TOKEN','GITHUB_TOKEN','HUGGING_FACE_HUB_TOKEN','HUGGINGFACEHUB_API_TOKEN','GIT_ASKPASS','SSH_ASKPASS','OMA_PREVIEW_KEY','LEAN_PATH','LEAN_SRC_PATH','OMA_CHECK_GIT_SOURCE','OMA_FC_TEMPLATE','OMA_FC_SHARED_SOURCES','MATHLIB_CACHE_GET_URL','MATHLIB_CACHE_FROM','OMA_CHECK']:
 ENV.pop(k,None)
def get(url,sha=None):
 r=subprocess.run(['curl','-q','--proto','=https','--retry','3','--retry-all-errors','--retry-max-time','75','--max-time','75','-fsSL',url],check=True,capture_output=True)
 if sha:assert H(r.stdout)==sha,url
 return r.stdout
def rawurl(ref,path):return 'https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+path
def unpack(manifest,read,dest):
 m=json.loads(manifest);parts=[]
 for x in m['parts']:
  t=read(x['path']);assert len(t)==x['textBytes'] and H(t)==x['textSHA256'];b=base64.b64decode(t,validate=True);assert len(b)==x['decodedBytes'] and H(b)==x['decodedSHA256'];parts.append(b)
 b=b''.join(parts);assert len(b)==m['zipBytes'] and H(b)==m['zipSHA256'];z=zipfile.ZipFile(io.BytesIO(b));assert z.testzip() is None
 members=m.get('members') or [{'path':m['member']['path'],'bytes':m['member']['bytes'],'sha256':m['member']['SHA256']}]
 assert sorted(z.namelist())==sorted(x['path'] for x in members)
 for x in members:
  rel=pathlib.PurePosixPath(x['path']);assert not rel.is_absolute() and '..' not in rel.parts
  v=z.read(str(rel));assert len(v)==x['bytes'] and H(v)==x['sha256'];p=dest/rel;p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists();p.write_bytes(v)
 return m
def invoke(args,cwd,check=True,**kw):return subprocess.run(args,cwd=cwd,env=ENV,check=check,**kw)
def verify_support(root,support,proof):
 assert proof['member']['SHA256']==SRC and proof['member']['bytes']==1687814
 a=json.loads((D/'EXACT-WHOLE-AUDIT.json').read_text());assert a['sourceSHA256']==SRC and a['exactTarget']+'.lean'==pathlib.Path(proof['member']['path']).name
 p=json.loads((D/'PHYSICAL-PLAN-IMPORTS.json').read_text())
 assert len(p['importClosurePhysicalRootFirst'])==13 and p['proposedOrdered']==9
 for x in p['importClosurePhysicalRootFirst']:assert H((root/x['path']).read_bytes())==x['sha256']
 assert H((root/'tools/lint.py').read_bytes())=='a96b6f5b5b11804f68b2adcabd533e7a468b22a656eaeebee992ddc023c2be65'
 assert H((root/'tools/check.sh').read_bytes())=='abdf1a2f5d7f981c146e1ac3b7576aaccc53c746022b068c4ee096ae6cb8e7b1'
 assert json.loads((root/'data/catalog.json').read_text())['meta']['upstreamCommit']==FC
 assert (root/'BASE-PATHS.txt').read_text()==''
 return a,p
def plan(root,receipt,support,proof,a,p):
 ENV['OMA_LINT_BASE_FILES']=str(root/'BASE-PATHS.txt')
 candidate=proof['member']['path'];assert H((root/candidate).read_bytes())==SRC
 receipt.mkdir(parents=True,exist_ok=True)
 (receipt/'candidate').write_text(candidate+'\n');(receipt/'identifier').write_text(a['exactTarget']+'\n')
 with (receipt/'lint.log').open('wb')as f:invoke(['bash','tools/check.sh',candidate,str(receipt/'lint.json'),'--batch-lint-only'],root,stdout=f,stderr=subprocess.STDOUT)
 l=json.loads((receipt/'lint.json').read_bytes());assert l['ok'] and l['type']=='step' and l['file']==candidate and l['target'].endswith('.H3') and l['theorem']=='OMA.solution'
 importdir=receipt/'physical';(importdir/'OMAReductions').mkdir(parents=True);(importdir/'OMAStatements').mkdir()
 for x in p['importClosurePhysicalRootFirst']:
  dest=importdir/(x['module'].replace('.','/')+'.lean');shutil.copyfile(root/x['path'],dest);assert H(dest.read_bytes())==x['sha256']
 with (receipt/'ancestors.json').open('wb')as f:invoke(['python3','-I','tools/lint.py','--merged',str(importdir),l['imports']],root,stdout=f)
 z=json.loads((receipt/'ancestors.json').read_bytes());assert z['ok'] and len(z['checked'])==13
 look=invoke(['python3','-I','tools/lint.py','--base-paths',candidate],root,capture_output=True,text=True).stdout.splitlines();assert len(look)==14
 (receipt/'lineage.json').write_text(json.dumps({'checker':CHECKER,'sourceSHA256':SRC,'candidate':candidate,'ordered_proposed_ancestor_sha256':[x['sha256'] for x in a['orderedInputs']],'registered_historical_missing_current':'89fa317bb5ba8fc8e9ca4bfa2ef00b785948df74a559a1aac727cad7630c6417','base_paths':look,'current_base_present':[],'physical_ancestor_count':13},indent=2)+'\n')
 print('Q7_WHOLE_PROVIDER_PLAN',KEY,SRC,1687814,'13 actual physical lint modules, 9 proposed, 4 registered; no kernel yet',flush=True)
 return candidate,l
def gate():
 # No official execution unless all 9 exact proposed and historic 89fa independently sealed.
 j=json.loads((D/'ANCESTOR-GATE.json').read_text())
 a=json.loads((D/'EXACT-WHOLE-AUDIT.json').read_text());want=[x['sha256'] for x in a['orderedInputs']]+['89fa317bb5ba8fc8e9ca4bfa2ef00b785948df74a559a1aac727cad7630c6417']
 assert j['status']=='ALL_REQUIRED_ACTUAL_RAW_VERIFIED' and [x['sourceSHA256'] for x in j['rows']]==want
 blob=lambda b:hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()
 def fetch(r):
  b=get(rawurl(r['ref'],r['path']),r.get('sha256'))
  if 'gitBlob' in r:assert blob(b)==r['gitBlob']
  return b
 prior=json.loads(fetch(j['evidence']));assert prior['ordered9']==want[:9]
 assert [x['sourceSHA'] for x in prior['first3']]==want[:3]
 assert [x['sha'] for x in prior['later6ExistingStrict']]==want[3:9]
 assert prior['historicalMissingBase89fa']['sourceSHA']==want[9]
 def row(x):
  assert x['verdict']=='accepted' and x['guard'] is True and set(x['axioms'])<= {'propext','Classical.choice','Quot.sound'}
  verdict=None
  for r in x['rawPins']:
   b=fetch(r);k=r['kind']
   if k=='verdict':assert H(b)==x['verdictSHA'];verdict=json.loads(b)
   elif k=='zip':
    z=zipfile.ZipFile(io.BytesIO(b));assert z.testzip() is None
    matches=[z.read(f) for f in z.namelist() if f.endswith('verdict.json') and H(z.read(f))==x['verdictSHA']]
    assert len(matches)==1,(r['path'],len(matches));verdict=json.loads(matches[0])
   elif k=='inline-ledger':
    data=json.loads(b);entry=next(x for x in data['rows'] if x['key']==r['key']);raw=entry['rawText']['verdict.json'].encode();assert H(raw)==x['verdictSHA'];verdict=json.loads(raw)
   elif k=='ledger':assert x['sourceSHA256'] in b.decode() and x['verdictSHA'] in b.decode()
   else:raise ValueError(k)
  assert verdict and verdict['verdict']=='accepted' and verdict['ok'] and 'OMA guard: ok' in verdict['log']
  m=re.search(r"depends on axioms:\s*\[([^\]]*)\]",verdict['log']);assert m
  axes=set(re.split(r',\s*',m[1].strip()))- {''};assert axes==set(x['axioms']),(x['sourceSHA256'],axes,x['axioms'])
  return x['sourceSHA256']
 with concurrent.futures.ThreadPoolExecutor(5)as e:actual=list(e.map(row,j['rows']))
 assert actual==want
 print('Q7_WHOLE_STRICT_PRIOR_GATE',len(want),flush=True)
def warm(work):
 assert shutil.disk_usage(work).free>40*2**30
 apt=['apt-get','install','-y','--no-install-recommends','git','time','zstd','xz-utils','ca-certificates','curl']
 invoke(['apt-get','update'],work);invoke(apt,work);assert pathlib.Path('/usr/bin/time').is_file()
 arc=work/'lean.tar.zst';invoke(['curl','-q','--proto','=https','--retry','2','--retry-all-errors','--max-time','110','-fsSL','https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst','-o',str(arc)],work)
 with arc.open('rb')as f:assert hashlib.file_digest(f,'sha256').hexdigest()==ARCHIVE
 invoke(['tar','-I','zstd','-xf',str(arc),'-C',str(work)],work)
 b=work/'lean-4.33.1-linux'/'bin';ENV['PATH']=str(b)+':'+ENV['PATH'];ENV['ELAN_TOOLCHAIN']='leanprover/lean4:v4.33.1'
 v=invoke([str(b/'lean'),'--version'],work,capture_output=True,text=True).stdout;assert '4.33.1' in v and LEAN in v
 print('Q7_STOCK_LEAN',v.strip(),str(b/'lean'),flush=True)
 fc=work/'FC';fc.mkdir();invoke(['git','init','-q'],fc);invoke(['git','remote','add','origin','https://github.com/google-deepmind/formal-conjectures.git'],fc)
 for wait in [0,10,20]:
  time.sleep(wait)
  p=invoke(['git','fetch','--no-tags','--depth=1','origin',FC],fc,check=False)
  if p.returncode==0:break
 assert p.returncode==0
 invoke(['git','checkout','-q','--detach',FC],fc);assert invoke(['git','rev-parse','HEAD'],fc,capture_output=True,text=True).stdout.strip()==FC
 for p,h in {'lake-manifest.json':'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9','lakefile.toml':'738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c','FormalConjectures/Wikipedia/SnakeInTheBox.lean':'3b9c7cff44f5cddc63e3e01d1219c83c9277cdd3903cc66ae8b93ea0dcdb4d83'}.items():assert H((fc/p).read_bytes())==h
 assert (fc/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.33.1'
 ENV['OMA_FC']=str(fc)
 invoke(['lake','exe','cache','get','Mathlib.Data.Nat.Basic'],fc)
 invoke(['python3','-B',str(D/'pins.py')],fc)
 invoke(['lake','build','--no-build','+Mathlib.Data.Nat.Basic'],fc)
 invoke(['lake','exe','cache','get'],fc);invoke(['python3','-B',str(D/'pins.py')],fc)
 invoke(['lake','build','--no-build','+Mathlib'],fc)
 targets=['FormalConjecturesUtil','FormalConjecturesForMathlib','FormalConjectures.Wikipedia.SnakeInTheBox']
 invoke(['lake','build',*targets],fc);invoke(['lake','build','--no-build','+Mathlib',*targets],fc)
 print('Q7_FC_MATHLIB_WARM_READY',FC,flush=True)
 return fc
def run():
 t0=float(os.environ.get('Q7_JOB_START_EPOCH',time.time()));p=argparse.ArgumentParser();p.add_argument('mode',choices=['plan-local','plan','run']);p.add_argument('group');p.add_argument('--local-proof',type=pathlib.Path);p.add_argument('--work',type=pathlib.Path);p.add_argument('--actual-prior',action='store_true')
 # positional beginning -- parsed after -- by wrapper (see README)
 args=p.parse_args();assert args.group==KEY
 work=args.work or pathlib.Path(tempfile.mkdtemp(prefix='q7-p056-whole-'));work=work.resolve();root=work/'oma';root.mkdir(parents=True,exist_ok=False);receipt=work/'receipts';receipt.mkdir()
 sm=unpack((D/'SUPPORT-PARTS-MANIFEST.json').read_bytes(),lambda path:(D/path).read_bytes(),root)
 pm=(D/'PROOF-PARTS-MANIFEST.json').read_bytes()
 read=(lambda path:(args.local_proof/path).read_bytes()) if args.local_proof else (lambda path:get(rawurl(SOURCE_REF,SOURCE_PATH+'/'+path)))
 proof=unpack(pm,read,root)
 a,pp=verify_support(root,sm,proof);candidate,lint=plan(root,receipt,sm,proof,a,pp)
 if args.mode!='run':
  if args.actual_prior:gate()
  return 0
 gate()
 result=1
 try:
  fc=warm(work);remain=min(1800,int(3480-(time.time()-t0)));assert remain>=120
  # Stock checker itself invokes actual native Lean unchanged, guarded for provider memory and overall deadline.
  print('Q7_WHOLE_BEGIN',KEY,remain,flush=True)
  with (receipt/'check.log').open('wb')as f:
   result=invoke(['python3','-I',str(D/'native-memory-guard.py'),'/usr/bin/time','-v','-o',str(receipt/'metrics.txt'),'timeout','--kill-after=10s',str(remain),'bash','tools/check.sh',candidate,str(receipt/'verdict.json')],root,check=False,stdout=f,stderr=subprocess.STDOUT).returncode
  assert H((root/candidate).read_bytes())==SRC
  if result==0:
   v=json.loads((receipt/'verdict.json').read_bytes());assert v['verdict']=='accepted' and v['ok']
   assert all(v.get(k)==lint.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
   m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log']);assert m and 'OMA guard: ok' in v['log'] and set(re.split(r',\s*',m[1].strip()))-{'propext','Classical.choice','Quot.sound',''}==set()
   print('Q7_WHOLE_ACCEPTED',KEY,flush=True)
 finally:
  files=sorted(p for p in receipt.iterdir() if p.is_file() and p.name!='checked.sha256')
  (receipt/'checked.sha256').write_text(''.join(H(p.read_bytes())+'  '+p.name+'\n' for p in files))
  invoke(['python3','-I',str(D/'emit-hf-bundle.py'),str(receipt),str(result)],work)
 return result
if __name__=='__main__':sys.exit(run())
