"""Emit one candidate without a private import or a change to the size policy."""
import json,re,hashlib
from pathlib import Path
base=Path(__file__).resolve().parent
row,=[r for r in json.loads((base.parent/'obligations.json').read_text())['rows'] if r['key']=='C2.H3.H2']
parts=[]
for m in (base/'order.txt').read_text().split():
    if m=='Spec':continue
    src=(base.parent/'halves' if m=='Common13' else base)/(m+'.lean')
    parts.append(re.sub(r'^(?:import |#print |#check ).*\n','',src.read_text(),flags=re.M).strip())
parent='OMAReductions.'+row['lean_target'].split('.')[1]
cap='OMA.R_SnakeInBox_snake_small_dimensions_R1.hi5'
proof='import '+parent+'\nimport Mathlib\n\n'+'\n\n'.join(parts)+'\n\nopen private '+cap+' from OMAReductions.R_SnakeInBox_snake_small_dimensions_R1\ntheorem OMA.solution : '+row['lean_target']+' := middle26 '+cap+'\n'
assert not re.search(r'\b(?:sorry|admit|native_decide|axiom|run_cmd)\b',proof)
out=Path(row['id']+'.lean')
with out.open('x') as f:f.write(proof)
print(out.stat().st_size,hashlib.sha256(out.read_bytes()).hexdigest(),out)
