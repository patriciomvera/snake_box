"""Reproduce one single-file candidate from the source modules, without changing the size policy."""
import json,re,hashlib,sys
from pathlib import Path
base=Path(__file__).resolve().parent
lane=base/sys.argv[1]
assert lane.name in ('C2','C3')
record=json.loads((lane/'progress.json').read_text())
row,=[r for r in json.loads((base.parent/'obligations.json').read_text())['rows'] if r['id']==record['public_id']]
parts=[]
for folder in (base,lane):
    for mod in (folder/'order.txt').read_text().split():
        body=(folder/(mod+'.lean')).read_text()
        parts.append(re.sub('^(?:import |#print |#check ).*\n','',body,flags=re.M).strip())
proof='import OMAReductions.'+row['lean_target'].split('.')[1]+'\nimport Mathlib\n\n'+'\n\n'.join(parts)+'\n\ntheorem OMA.solution : '+row['lean_target']+' := complete'+lane.name[-1]+'\n'
out=Path(row['id']+'.lean')
with out.open('x') as f:f.write(proof)
digest=hashlib.sha256(out.read_bytes()).hexdigest()
print(out.stat().st_size,digest,out)
print('Local completeness:',all(m['local_checked'] for m in record['modules']))
if out.stat().st_size>524288:print('Above 512 KiB. Needs a smaller proof or maintainer approval before official checking.')
