"""Split direct RUP group proof source into exact clause data (D), kernel
block proof (B), clause mapping (A), and batched theorem joins (J).
All original proof bodies are retained byte-exact, with only import/declaration
placement changed. This changes no LRAT data, target, proof theorem or rule."""
import sys,json,re,hashlib
from pathlib import Path
def sha(p):
 with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
for g in sys.argv[1:]:
 d=Path('rup-groups')/g;manifest=json.load(open(d/'manifest.json'));assert 'import_layout' not in manifest
 count=len(manifest['blocks']);joinparts=[]
 for i in range(count):
  pre=f'{g}';id=f'{i:05d}';b=d/f'{pre}B{id}.lean';a=d/f'{pre}A{id}.lean';s=b.read_text();asrc=a.read_text()
  assert sha(b)==manifest['blocks'][i]['block_sha256'] and sha(a)==manifest['blocks'][i]['assembly_sha256']
  ns=f'Q7Direct.{g}B{id}';marker='def steps : List Step := '
  prefix,rest=s.split(marker,1)
  steps,rest=rest.split('def outputs : List (Nat × Nat) := ',1)
  outs,proof=rest.split('set_option maxHeartbeats 0 in\n',1)
  # Exact original inputs + outputs moved into small module.
  data=prefix+'def outputs : List (Nat × Nat) := '+outs+f'end {ns}\n'
  (d/f'{g}D{id}.lean').write_text(data)
  b.write_text(f'import {g}D{id}\nnamespace {ns}\nopen Q7Rup\n'+marker+steps+'set_option maxHeartbeats 0 in\n'+proof)
  ans=f'Q7Direct.{g}A{id}'
  map_part,sound=asrc.split('theorem sound {f : Nat → Bool}',1)
  a.write_text(re.sub(r'(?m)^import '+g+r'[AB](\d{5})$',r'import '+g+r'D\1',map_part)+f'end {ans}\n')
  joinparts.append(f'namespace {ans}\nopen Q7Rup\ntheorem sound {{f : Nat → Bool}}'+sound)
 for i in range(0,count,16):
  j=i//16;end=min(i+16,count)
  src=(f'import {g}J{j-1:04d}\n' if j else '')+''.join(f'import {g}A{k:05d}\nimport {g}B{k:05d}\n'for k in range(i,end))+''.join(joinparts[i:end])
  (d/f'{g}J{j:04d}.lean').write_text(src)
 done=d/f'{g}Done.lean';s=done.read_text();s=s.replace(f'import {g}A{count-1:05d}',f'import {g}J{(count-1)//16:04d}');done.write_text(s)
 manifest['original_layout_hashes']=manifest['source_sha256']
 files=sorted(d.glob('*.lean'));manifest['source_sha256']={p.name:sha(p)for p in files}
 manifest['source_count']=len(files);manifest['source_bytes']=sum(p.stat().st_size for p in files);manifest['import_layout']='D-data/B-proof/A-mapping/J16-joins';manifest['joins']=(count+15)//16
 (d/'manifest.json').write_text(json.dumps(manifest,indent=2))
 print(g,len(files),'sources',count,'checked blocks',manifest['joins'],'join stages',manifest['source_bytes'],'bytes',flush=True)
