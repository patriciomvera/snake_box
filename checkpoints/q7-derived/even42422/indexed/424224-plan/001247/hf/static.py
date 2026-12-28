from pathlib import Path
import subprocess,json,os,sys,gzip,hashlib,shutil
root='424224421';base,staged,folder,oma=map(Path,sys.argv[1:5])
pkg=base/root[:-1]/'package';pin='26b4f6bc54ca49aa93a9f51111849daac01d9519'
oma.mkdir();sha=lambda b:hashlib.sha256(b).hexdigest()
for f in ['.git','tools','data','reductions','proofs']:
 if f in ['reductions','proofs']:(oma/f).mkdir()
 elif (staged/f).is_dir():shutil.copytree(staged/f,oma/f)
 else:shutil.copyfile(staged/f,oma/f)
assert subprocess.check_output(['git','-C',oma,'rev-parse','HEAD'],text=True).strip()==pin
cases=json.load(open(pkg/'cases.json'));m=json.load(open(pkg/'manifest.json'))
for l in (pkg/'oma-objects.txt').read_text().splitlines():
 _,h,f=l.split();b=(staged/f).read_bytes();assert sha(b)==h
 (oma/f).parent.mkdir(parents=True,exist_ok=True);(oma/f).write_bytes(b)
for f in cases['even4_delivery'+root]['inputs']:
 p=oma/'reductions'/Path(f).name
 assert (pkg/f).read_bytes()==(staged/'reductions'/p.name).read_bytes()
 p.write_bytes((pkg/f).read_bytes())
out={}
for k in sorted(k for k in m if k.startswith(root)):
 c=cases['even4_delivery'+k];f=c['file']
 old=gzip.decompress((base/root[:-1]/'out'/(k+'.lean.gz')).read_bytes())
 assert sha(old)==c['sha256']==m[k]['sha256']
 q=folder/(k+'.lean');b=q.read_bytes() if q.exists() else (Path(sys.argv[5])/(k+'.lean')).read_bytes() if (Path(sys.argv[5])/(k+'.lean')).exists() else old
 assert len(b)<=524288
 if c['subgoals']:assert b.startswith(old)
 else:assert b.split(b'theorem OMA.solution :')[1].split(b' := by')[0]==old.split(b'theorem OMA.solution :')[1].split(b' := by')[0]
 with (oma/f).open('xb')as fp:fp.write(b)
 p=subprocess.run(['python3','-I','tools/lint.py',f,'data/catalog.json'],cwd=oma,capture_output=True,env=dict(os.environ,OMA_LINT_BASE=pin))
 a=json.loads(p.stdout)
 assert a['ok'] and not p.returncode and a['target']=='OMA.R_'+c['target'][:-3].replace('.','_')+c['target'][-3:] and len(a.get('hypotheses',[]))==c['subgoals'],(k,a.get('errors'))
 parents=[sha((oma/'reductions'/Path(q).name).read_bytes())for q in c['inputs']]
 h=parents[0]
 for x in parents[1:]+[sha(b)]:h=sha(bytes.fromhex(h+x))
 out[k]=dict(file=f,source=sha(b),prior=sha(old),ordered_chain=h,ancestors=parents,lint=sha(p.stdout))
(folder/'static.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
print('Static checks',len(out))