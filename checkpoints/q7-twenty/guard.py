"""Local statement guard. No upstream filing or search. Requires the pinned oma_guard.lean."""
from pathlib import Path as P
import sys,os,hashlib,subprocess as sp,json,re,tempfile
kit=P(__file__).resolve().parent
tasks=json.loads((kit/'cases.json').read_text())
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check(test,label):
 if not test:raise SystemExit(label)
if len(sys.argv)<4:
 raise SystemExit('Use python3 guard.py PATH_TO_OMA_GUARD.LEAN NEW_OUTPUT_DIRECTORY KEY [KEY ...]')
guard=P(sys.argv[1])
check(digest(guard)=='026b6e1bdd86b2653ee7ab580fd74037478e3eadae20ccc4942900ce3b9e2d8f','Guard mismatch')
ver=sp.check_output(['lean','--version'],text=True)
check('4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in ver,'Lean pin')
sp.run(['sha256sum','-c','--quiet','SHA256SUMS'],cwd=kit,check=True)
out=P(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=False)
env=dict(os.environ,LEAN_NUM_THREADS='1')
env.pop('LEAN_SRC_PATH',None)
def verify(key):
 t=tasks[key]
 f=kit/t['file']
 d=out/key
 d.mkdir()
 env['LEAN_PATH']=str(d)
 def lean(mod,body):
  (d/(mod+'.lean')).write_text(body)
  x=sp.run(['lean','-j1','-s65536','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',mod+'.olean',mod+'.lean'],cwd=d,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
  (d/(mod+'.log')).write_text(x.stdout)
  check(x.returncode==0 and not re.search('sorryAx|uses .sorry.|error:',x.stdout),str(d/(mod+'.log')))
  return x.stdout
 check(digest(f)==t['sha256'],key)
 par=(kit/t['inputs'][-1])
 parent,idx=t['target'].rsplit('.H',1)
 check(parent==par.stem,'parent')
 ns='OMA.R_'+parent.replace('.','_')
 text=par.read_text()
 parts=re.findall(r'^def H([1-4]) : Prop :=\n(.*?)\n\n',text,re.M|re.S)
 check(idx in dict(parts),'parent definitions')
 lean('Spec','import Lean\nnamespace '+ns+'\n'+''.join('def H'+n+' : Prop :=\n'+s+'\n\n' for n,s in parts)+'end '+ns+'\n')
 header='import OMAReductions.'+ns[4:]+'\nimport Mathlib\n'
 check(f.read_text().startswith(header),'header '+str(f))
 red=t['subgoals']>0
 tgt=ns+'.H'+idx
 name='OMA.R_'+f.stem.replace('.','_')
 thm=name+'.main' if red else 'OMA.solution'
 cmd=('reduction ' if red else 'proof ')+thm+' '+tgt+''.join(' '+name+'.H'+str(i+1) for i in range(t['subgoals']))
 body='import Spec\n'+guard.read_text()+'\n'+f.read_text()[len(header):]+'\n#oma_guard '+cmd+'\n#print axioms '+thm+'\n'
 log=lean('Candidate',body)
 m=re.search(re.escape("'"+thm+"' depends on axioms:")+r'\s*\[([^\]]*)\]',log)
 check(m and 'OMA guard: ok' in log and not (set(re.split(r',\s*',m[1]))-{'propext','Classical.choice','Quot.sound'}),key)
 rec={'guard':cmd,'sha256':digest(f),'parent_sha256':digest(par),'axioms':', '.join(re.split(r',\s*',m[1]))}
 (d/'guard.json').write_text(json.dumps(rec,indent=2)+'\n')
 print(key,rec['axioms'],flush=True)
for key in sys.argv[3:]:verify(key)
