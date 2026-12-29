"""Source-only correction to exact immutable ext membership proof. No checker.
Usage: python emit-exact-overlay.py PATCH-MANIFEST.json ORIGINAL_SOURCE_DIR OUTPUT_DIR CASE [CASE ...]
Only explicitly selected, freshly deduplicated unaccepted/inactive cases may be materialized.
"""
from pathlib import Path
import json,re,hashlib,sys
manifest,src,out=map(Path,sys.argv[1:4])
cases=json.loads(manifest.read_text())['cases']
keys=sys.argv[4:]
assert keys and len(keys)==len(set(keys)) and set(keys)<=set(cases)
assert src.resolve()!=out.resolve()
pat=re.compile(r'(\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6MidBank\)) (\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6ExternalInputIndex\) \([^()]+\))')
inv=re.compile(r'(\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6MidBank\)) \((\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6ExternalInputIndex\) \([^()]+\))\)')
sha=lambda b:hashlib.sha256(b).hexdigest()
for key in keys:
 c=cases[key];assert c['terminal_only'] and c['inverse_exact']
 rel=Path(c['file']);assert not rel.is_absolute() and '..' not in rel.parts
 b=(src/rel).read_bytes();assert sha(b)==c['oldSHA256']
 old=b.decode();new,n=pat.subn(r'\1 (\2)',old)
 assert n==c['inserted_parenthesis_pairs'] and inv.sub(r'\1 \2',new)==old
 x=new.encode();assert sha(x)==c['newSHA256'] and len(x)==c['bytes']<=524288
 f=(out/rel);assert f.resolve().is_relative_to(out.resolve()) and not f.exists()
 f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(x)
 print(key,c['oldSHA256'],c['newSHA256'],c['target'])
