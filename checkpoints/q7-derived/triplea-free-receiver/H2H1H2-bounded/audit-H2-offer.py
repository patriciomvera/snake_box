from pathlib import Path
import json,hashlib,urllib.request,concurrent.futures,re,time,subprocess,tempfile,shutil
A=json.load(open('activation-plan.json'));ref='c340393491d60de2a023e2a837fe7ce250ebf7d6';root='checkpoints/juanito-c5-c7/c7/tripleA/';manifest_path=root+'KAI_AVAILABLE_COLLECTIVE_MANIFEST.json';claims_path=root+'pending_unverified_v1/LOCAL_CLAIMS.json';cache=Path('H2-offer-cache');cache.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest();blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def get(ref,path):
 u='https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+path
 for i in range(3):
  try:return urllib.request.urlopen(u,timeout=90).read()
  except (OSError,urllib.error.URLError):
   if i==2:raise
   time.sleep(i+1)
mraw=get(ref,manifest_path);m=json.loads(mraw);craw=get(ref,claims_path);cl=json.loads(craw);assert m['checker_pin']==A['checker'] and m['status']=='AVAILABLE_FOR_KAI' and m['package_count']==7
keys=['tripa_0070','tripa_0071','tripa_0073','tripa_0083','tripa_0099','tripa_0116'];res=[x['target']if isinstance(x,dict)else x for x in cl['local_active_or_reserved']];cases={};pins={f:x for f,x in A['pins'].items()if '/'not in f};groups={};pending=[]
for g in m['packages']:
 k=g['leaf_id'];t=g['parent_target']
 if k=='tripa_0119':
  old=json.load(open('hf-priority8-extra-prerequisites.json'))['groups']['H2H3'];assert any(x['id']==t+'.R1'for x in old['parent_reduction_receipts']) and any(x.startswith(t+'.R1.')for x in old['leaves']);assert json.load(open('xl4-H2H3-complete-parent.json'))['all_verified'];continue
 assert k in keys;orig=A['cases'][k];n=len(g['proofs']);assert t==orig['target'] and g['available_for_kai']and not g['local_claimed']and g['guards_passed']and n in(3,4)and t not in set(cl['accepted'])|set(res)
 groups[k]=[];pins.update({f:A['pins'][f]for f in orig['inputs']})
 for idx,z in enumerate([g['reduction'],*g['proofs']]):
  target=t if idx==0 else t+'.R1.H'+str(idx);f='reductions/'+t+'.R1.lean' if idx==0 else 'proofs/'+target+'.lean';assert z['path']==g['package_dir']+'/'+f;assert z['target']==(t+'.R1'if idx==0 else target);assert z['bytes']<=524288 and z.get('live_steps',0)<=23562
  key=f'repair_{k[-4:]}_{idx:02d}_00';groups[k].append(key);cases[key]={'target':target,'file':f,'sha256':z['sha256'],'subgoals':n if idx==0 else 0,'inputs':list(orig['inputs'])+(['reductions/'+t+'.R1.lean']if idx else []),'live_steps':z.get('live_steps',0),'group':k};pending.append((key,z,f))
def fetchsrc(row):
 key,z,f=row;b=get(ref,z['path']);assert len(b)==z['bytes']and sha(b)==z['sha256'];c=cases[key];s=b.decode();t=c['target'];par,h=t.rsplit('.H',1);assert s.splitlines()[0]=='import OMAReductions.R_'+par.replace('.','_');target='OMA.R_'+par.replace('.','_')+'.H'+h;n=c['subgoals']
 if n:
  assert re.search(r'theorem\s+main\s*:\s*'+''.join(r'H'+str(i)+r'\s*→\s*'for i in range(1,n+1))+re.escape(target)+r'\s*:=',s);assert len(re.findall(r'^def H[1-4] : Prop :=',s,re.M))==n
 else:assert re.search(r'theorem\s+OMA\.solution\s*:\s*'+re.escape(target)+r'\s*:=',s)
 q=cache/f;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b);return f,{'ref':ref,'path':z['path'],'sha256':sha(b),'bytes':len(b),'git_blob':blob(b)}
with concurrent.futures.ThreadPoolExecutor(6)as ex:pins.update(dict(ex.map(fetchsrc,pending)))
def fetchpin(row):
 f,x=row;q=cache/f
 if q.exists():return
 b=get(x['ref'],x['path']);assert sha(b)==x['sha256']and len(b)==x['bytes'];q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
with concurrent.futures.ThreadPoolExecutor(6)as ex:list(ex.map(fetchpin,pins.items()))
lint=Path.cwd()/'oma-pinned-lint.py';catalog=Path.cwd().parent/'lintbase/data/catalog.json';results=[]
with tempfile.TemporaryDirectory(prefix='q7-H2-offer-lint-')as tmp:
 d=Path(tmp);shutil.copytree(cache,d,dirs_exist_ok=True)
 for f in (Path.cwd().parent/'lintbase/reductions').glob('SnakeInBox.snake_small_dimensions*.lean'):
  q=d/'reductions'/f.name;q.parent.mkdir(exist_ok=True); 
  if not q.exists():shutil.copyfile(f,q)
 for k,c in cases.items():
  x=subprocess.run(['python','-I',str(lint),c['file'],str(catalog)],cwd=d,capture_output=True,text=True);j=json.loads(x.stdout);assert j['ok']and x.returncode==0,(k,j.get('errors'));results.append({'key':k,'sha256':c['sha256'],'lint':j})
report={'schema':'q7-triplea-H2-offer-audit-v2','source_ref':ref,'manifest_path':manifest_path,'manifest_sha256':sha(mraw),'claims_ref':ref,'claims_path':claims_path,'claims_sha256':sha(craw),'excluded_accepted':cl['accepted'],'excluded_reserved':res,'excluded_0119_reason':'Exact H2.H3.H1 already complete inside H2.H3 seal cff603f25c34c7e00ec31352e8fc941d68922147; existing accepted reduction and all descendants, never replace','cases':cases,'pins':pins,'original_groups':groups,'lint':results}
Path('H2-offer-audit.json').write_text(json.dumps(report,indent=2)+'\n');print('SUCCESS',len(cases),'pinned',len(pins),'group counts',[(k,len(v))for k,v in groups.items()],'maximum steps',max(x['live_steps']for x in cases.values()),flush=True)
