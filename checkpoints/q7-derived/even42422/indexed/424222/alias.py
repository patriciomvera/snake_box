"""Remove only an unused out-of-signature alias in the 000356 splice renderer."""
import hashlib,re,json,sys
from pathlib import Path
sha=lambda b:hashlib.sha256(b).hexdigest()
line=b'  have zp := m.poolC\n'
def repair(b,v):
 assert sha(b)==v['source'] and not v['subgoals']
 assert b.count(line)==1 and re.findall(rb'\bzp\b',b)==[b'zp']
 before,after=b.split(line)
 assert b'theorem OMA.solution :' in before and b'  have zu := m.upC\n' in before and after.startswith(b'  have zl := m.lowC\n')
 assert b'Cert000356' in before and b'(splice4 (n:=217)' in after
 h=sha(before+after)
 return before+after,dict(original_source=v['source'],source=h,ordered_chain=chain(v['ancestors']+[h]),bytes=len(b)-len(line))
def chain(hashes):
 a,*rest=hashes
 for h in rest:a=sha(bytes.fromhex(a+h))
 return a
if __name__=='__main__':
 import subprocess,os
 home=Path(__file__).resolve().parent
 plan=json.loads((home/'plan.json').read_bytes())
 root=Path(sys.argv[1]);d=Path(sys.argv[2]);pin=plan['checker']
 assert subprocess.check_output(['git','-C',d,'rev-parse','HEAD'],text=True).strip()==pin
 cases=json.loads((root/'cases.json').read_bytes())
 corrections={}
 for k,v in plan['nodes'].items():
  b=(root/v['file']).read_bytes();assert sha(b)==v['source']
  if line not in b:continue
  data,delta=repair(b,v)
  assert [sha((d/'reductions'/Path(p).name).read_bytes()) for p in cases['even4_delivery'+k]['inputs']]==v['ancestors']
  f=d/v['file']
  with f.open('xb') as w:w.write(data)
  try:
   q=subprocess.run(['python3','-I','tools/lint.py',v['file'],'data/catalog.json'],cwd=d,capture_output=True,env=dict(os.environ,OMA_LINT_BASE=pin))
   lint=json.loads(q.stdout)
   assert lint['ok'] and q.returncode==0 and lint==json.loads((home/'lint.json').read_bytes())[k]
   corrections[k]=delta
  finally:f.unlink()
 assert len(corrections)==14
 (home/'alias.json').write_text(json.dumps(corrections,sort_keys=True,separators=(',',':'))+'\n')
