"""Rebuild the alternative G7 D6 plan offline. No checker or network calls."""
import json,hashlib,sys,base64,gzip
from pathlib import Path
assert __debug__
D=Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
J=lambda s:json.loads((D/s).read_bytes())
claims=J('G7-D6-200.json')
src=(D/claims['generatorPath']).read_bytes()
assert H(src)=='83e124da3382951bea2a120342fb35e9d3eb783d482669e7fd78862dd27ac2f6'
env={'__file__':str(D/claims['generatorPath'])}
exec(compile(src.decode().split("if sys.argv[1]=='prepare':")[0],claims['generatorPath'],'exec'),env)
A=env['A']
base={k:v for letter in 'LR' for k,v in J('G7-D6-V17-'+letter+'.json').items()}
dag=next(r for r in J('CHRONO-PLAN-190.json')['roots'] if (r['g'],r['d'])==('G7',6))
dec=lambda s:gzip.decompress(base64.b64decode(s,validate=True))
plan=json.loads(dec(dag['plan']))
assert len(A)==len(claims['claims'])==len(plan['tree'])==15
rows={c['code']:c for c in claims['claims']}
assert set(A)==set(rows)==set(plan['tree'])
assert plan['target'] in J('FRONTIER-187.json')['root']['holes']
assert len({v[3] for v in A.values()})==len(A)
def walk(code,a,b,filename,anc):
 p,pins,n,h,size,ziptext=A[code]
 q=rows[code]
 tag=plan['tree'][code]
 assert [q[x] for x in ['file','inputs','arity','sha','bytes']]==[p,pins,n,h,size]
 assert pins==anc and p==filename+('.R1' if n else '')
 assert tag[:3]==[a,b,q['ops']] and [a,b]==[q['lo'],q['hi']]
 z=dec(ziptext);old=dec(base[code][-1])
 assert H(z)==h and len(z)==size<=1024*(512 if n else 1850)
 assert H(old)==base[code][3]
 if n:
  assert n==2 and a<q['cut']==tag[8]<b
  if code:assert old==z
  else:
   end=('end '+env['ns']+'\n').encode()
   assert old[:-len(end)]+''.join(env['pages']).encode()+end==z
  assert walk(code+'L',a,q['cut'],p+'.H1',anc+[h])+walk(code+'R',q['cut'],b,p+'.H2',anc+[h])==q['ops']
 else:
  marker=(env['opt']+'theorem seedBridge ').encode()
  assert old[:old.index((env['opt']+'theorem seedPage0 ').encode())]==z[:z.index((env['opt']+'theorem fromPacked ').encode())]
  assert old[old.index(marker):]==z[z.index(marker):]
  assert H(z[z.index(marker):])==q['unchangedFromSeedBridge']
 return q['ops']
assert walk('',17704,28302,plan['target'],plan['ancestors'])==195847
if len(sys.argv)>1:
 out=Path(sys.argv[1]);out.mkdir(exist_ok=False)
 for p,_,n,h,size,z in A.values():
  folder=out/('reductions' if n else 'proofs')
  folder.mkdir(exist_ok=True)
  with (folder/(p+'.lean')).open('xb') as f:f.write(dec(z))
print('AUDIT 15, [17704,28302), 195847 operations, no verdicts')
