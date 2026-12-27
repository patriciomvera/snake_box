"""Exact V36a33 accepted source retargeting, no proof or checker modification."""
from pathlib import Path
import hashlib,json,sys,re
base=Path(__file__).resolve().parent
old='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1'
new='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1'
oldRaw=(base/'old-root.lean').read_text().split('def H1 : Prop :=',1)[1].split('\ndef H2',1)[0].strip()
newRaw=(base/(new+'.lean')).read_text().split('def H1 : Prop :=',1)[1].split('\ndef H2',1)[0].strip()
assert oldRaw==newRaw and len(oldRaw)==641
srcp=base/'old-parent.lean';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
expected=['c6864b6b35f85d06a70eeceec411a4a7c15c5ea5c53fb2c27aefc5dada8b42c7','d05ea656c187212dc25b716536250244d17c7b178657600334d0213f6fd7414c','eaffb395adf7e2fa3559c11e8b2364f1aeabfd9cd3d23791c7ac87ce4cc22933','fadc70d2921737b2f3e19f0f9f4f4cca823f94fcb6e184b0a3f401fce3ec4f8e','b7a60a7fed5aa0e729e5cdc87dc081f86dc9e42c56cfdfa4b375a04a1eece14a']
out=Path(sys.argv[1])
records=[]
for i in range(5):
 src=srcp if i==0 else base/(old+'.H1.R1.H'+str(i)+'.lean')
 assert sha(src)==expected[i],src
 text=src.read_text()
 prev=old.replace('.','_');after=new.replace('.','_')
 assert text.count(prev)>=2
 change=text.replace(prev,after)
 assert change.replace(after,prev)==text # exact reversible namespace rewrite only
 dst=(out/('reductions' if i==0 else 'proofs'))/(new+'.H1.R1'+('' if i==0 else '.H'+str(i))+'.lean')
 dst.parent.mkdir(parents=True,exist_ok=True);dst.write_text(change)
 assert dst.stat().st_size<=512*1024
 records.append(dict(kind='reduction' if i==0 else 'proof',old_sha256=expected[i],new_sha256=sha(dst),output=str(dst.relative_to(out)),source_bytes=dst.stat().st_size,namespace_replacements=text.count(prev)))
print(json.dumps(dict(raw_target_equal=True,raw_target_characters=641,raw_target_sha256=hashlib.sha256(oldRaw.encode()).hexdigest(),original_reduction_commit='423048a028ea262e93d67fce1b4c3bdaa82b5d79',original_four_leaf_commit='c9b117ee8e31bff27a1efe9c8fd36c50bf48e2ce',records=records,status='same accepted original source, retargeted; new ID official verdict pending'),indent=2))
