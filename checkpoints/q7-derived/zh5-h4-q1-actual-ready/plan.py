#!/usr/bin/env python3
"""Exact source-only ZH5 H4 q1 physical gate; no kernel."""
from pathlib import Path
import hashlib,json,subprocess as sp,sys,os,re
P=Path(__file__).resolve().parent
O=Path(sys.argv[1]).resolve()
M=json.loads((P/'PLAN-SPEC.json').read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
def get(rel,h):
 b=(P/rel).read_bytes();assert sha(b)==h,(rel,sha(b),h);return b
def call(*a):
 return sp.check_output(a,cwd=O,env=dict(os.environ,OMA_LINT_BASE=M['checkerPin'],OMA_LINT_MERGED='1'))
assert M['sourceOnly'] and M['children']==4 and len(M['source'])==8 and len(M['raw'])==15
assert call('git','rev-parse','HEAD').decode().strip()==M['checkerPin']
S=M['source']
assert S[-1]['sha256']=='2d9658e0ca685b68ff25f53a71ae5656146693c95a4b850a9d4ec7679fd7609e'
for i,z in enumerate(S):
 b=get(z['path'],z['sha256']);assert b== (O/'reductions'/Path(z['path']).name).read_bytes()
 if i: assert b.splitlines()[0].decode()=='import OMAReductions.R_'+S[i-1]['target'].replace('.','_')
for z in M['raw']:get(z['path'],z['sha256'])
for z in S[4:7]:
 m=next(x for x in M['raw'] if x['target']==z['target'] and x['path'].endswith('/metrics.json'))
 p=(P/m['path']).parent
 m=json.loads((P/m['path']).read_bytes());v=json.loads((p/'verdict.json').read_bytes())
 assert m['sha256']==z['sha256'] and m['target']==z['target'] and m['verdict']=='accepted' and m['check_rc']==0 and m['lint_rc']==0 and m['axioms_ok'] and m['checker_pin']==M['historicalReceiptPin']
 assert v['ok'] and v['verdict']=='accepted' and v['problem']==z['target'] and 'OMA guard: ok' in v['log']
 a=set(re.search(r'depends on axioms: \[([^\]]*)\]',v['log'])[1].replace(' ','').replace('\n','').split(','))
 assert a==set(m['axioms']) and a<={'propext','Classical.choice','Quot.sound'}
for f,h in M['lintFiles'].items():get(f,h)
for l in (P/'oma-objects.txt').read_text().splitlines():
 if len(l.split())==3:
  blob,h,f=l.split();assert call('git','rev-parse',M['checkerPin']+':'+f).decode().strip()==blob and sha((O/f).read_bytes())==h
path=S[-1]['path']
look=call('python3','-I','tools/lint.py','--base-paths',path).decode().splitlines()
assert look==(P/'BASE-PATHS.txt').read_text().splitlines()
assert not call('git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*look)
out=Path(sys.argv[2]).resolve();out.mkdir(parents=True,exist_ok=False)
call('bash','tools/check.sh',path,str(out/'lint.json'),'--batch-lint-only')
a=json.loads((out/'lint.json').read_bytes());b=json.loads((P/'lint.json').read_bytes())
assert a==b and a['ok'] and a['type']=='reduction' and len(a['hypotheses'])==4
proj=out/'imports'/'OMAReductions';proj.mkdir(parents=True)
for f in (O/'reductions').glob('*.lean'):
 (proj/('R_'+f.stem.replace('.','_')+'.lean')).symlink_to(f)
m=json.loads(call('python3','-I','tools/lint.py','--merged',str(proj.parent),a['imports']))
assert m==json.loads((P/'merged.json').read_bytes()) and m['ok'] and len(m['checked'])==9
print('Q7_ZH5_H4_Q1_REAL_PLAN_PASS',S[-1]['sha256'],'four H','9 merged modules','3 exact historical raw ancestors + 4 pinned inherited','no collisions')
