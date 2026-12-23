import re,sys,hashlib
from pathlib import Path as P
q=P(sys.argv[1])
target="SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H3.R1.H1"
ns='R_'+target[:-3].replace('.','_')
xs=['import OMAReductions.'+ns,'import Mathlib']
ms='Common13 QDefs QBase Kernel Sound Light Capacity Quota Both Outer Force Link Sweep Debt Round25 Run25 Out25_00'.split()+(q/'more.txt').read_text().split()
assert ms[-1]=='CompletedCharts' and len(ms)==len(set(ms))
for m in ms:
 if m=='Spec25':continue
 d=q.parent/'halves' if m=='Common13' else q.parent/'middle26' if m in ['QDefs','QBase','Kernel','Sound','Light'] else q
 s=(d/(m+'.lean')).read_text()
 if m=='ExactAssembly25':
  a=s.index('namespace OMA.'+ns)
  b=s.index('end OMA.'+ns)+len('end OMA.'+ns)
  assert 'def H1 : Prop :=' in s[a:b]
  s=s[:a]+s[b:]
 s=re.sub(r'^(?:import |#print |#check ).*\n','',s,flags=re.M).strip()
 xs.append(s)
cap='OMA.R_SnakeInBox_snake_small_dimensions_R1.hi5'
xs+=['open private '+cap+' from OMAReductions.R_SnakeInBox_snake_small_dimensions_R1','theorem OMA.solution : OMA.'+ns+'.H1 := Q6TwoAxis.Mid25.completedCharts '+cap]
out=P(target+'.lean')
data=('\n'.join(xs)+'\n').encode()
assert not re.search(rb'\b(sorry|admit|axiom|native_decide|run_cmd)\b',data)
out.write_bytes(data)
print(hashlib.sha256(data).hexdigest(),out,len(data))
