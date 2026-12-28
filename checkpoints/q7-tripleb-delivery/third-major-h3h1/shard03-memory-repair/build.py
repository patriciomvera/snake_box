import pathlib,hashlib,json,sys,subprocess
sys.path.insert(0,str(pathlib.Path.cwd()/'fourth-major-h1h3'))
from split import split_once
from decode import decode
base=pathlib.Path.cwd();out=base/'third-shard03-repair';m=json.load(open('third-remote-manifest.json'));l=json.load(open('H3-H1-MANIFEST.json'));keys=m['groups']['tripb_third_03'];ret={}
sha=lambda b:hashlib.sha256(b).hexdigest()
def old(k):
 n=m['nodes'][k];b=pathlib.Path(l['nodes'][k]['file']).read_bytes();assert sha(b)==n['sha256'];return b.decode()
def add(k,s,kind,origin,extra):
 b=s.encode();assert len(b)<=524288
 p=out/(sha(k.encode())[:24]+'.lean');p.write_bytes(b)
 lint=subprocess.run([sys.executable,'lint.py','--code',str(p)],capture_output=True,text=True);assert json.loads(lint.stdout)['ok'],lint.stdout[:1000]
 ret[k]={'target':k+'.R1' if kind=='reduction' else k,'kind':kind,'subgoals':2 if kind=='reduction' else 0,'sha256':sha(b),'bytes':len(b),'file':str(p.relative_to(base)),'original_key':origin,'original_source_sha256':m['nodes'][origin]['sha256'],**extra}
def convert(k,s,p,origin,force=False,depth=0):
 d=decode(s)
 if not force and d['steps']<=15000:
  add(k,s,'proof',origin,{'actual_steps':d['steps'],'max_live_slots':d['max_slot'],'final_mask_hex':hex(d['goal'])});return
 assert depth<5
 r,ch,v=split_once(s,p,k,d['steps'],d['max_slot']);add(k,r,'reduction',origin,{'occupancy_split':v,'parent_source_sha256':sha(p.encode()),'replaced_steps':d['steps']})
 print('SPLIT',k[len(m['root']):],d['steps'],'=>',[(x[2]['actual_steps'],x[2]['bytes'])for x in ch],flush=True)
 for ck,cs,info in ch:convert(ck,cs,r,origin,depth=depth+1)
for i in (0,2,4,5):
 k=keys[i];convert(k,old(k),old(k.rsplit('.R1.H',1)[0]),k,True)
for i in (1,3,6):
 k=keys[i];ret[k]=m['nodes'][k]|{'unchanged_never_begun':True}
for k,n in ret.items():
 if n['kind']=='reduction' and not n.get('unchanged_never_begun'):assert all(k+'.R1.H'+str(i) in ret for i in (1,2))
(out/'manifest-local.json').write_text(json.dumps({'status':'source-only no new check','base_manifest':'1d400475c5080e21ed95a12ebc2c7bc6e0deea96','checker':m['checker'],'failed_job':161394070971,'failed_run':52192124076,'old_group':keys,'nodes':ret},indent=2))
print('DONE',len(ret),'max new proof steps',max(x.get('actual_steps',0)or 0 for x in ret.values()if not x.get('unchanged_never_begun')),flush=True)
