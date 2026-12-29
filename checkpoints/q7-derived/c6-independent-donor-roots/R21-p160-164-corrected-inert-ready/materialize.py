import pathlib,sys,json,hashlib,base64,io,zipfile,re
p,t=map(pathlib.Path,sys.argv[1:3]);J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest();gh=lambda b:hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
P=J('COHORT.json');assert P['zipSHA'] and t.is_dir();M=J('PARTS-MANIFEST.json');assert sha((p/'PARTS-MANIFEST.json').read_bytes())==P['partsManifestSHA'] and (t/'PARTS-MANIFEST.json').read_bytes()==(p/'PARTS-MANIFEST.json').read_bytes()
parts=[]
for x in M['parts']:
 b=(t/x['path']).read_bytes();assert len(b)==x['textBytes'] and sha(b)==x['textSHA256'] and gh(b)==x['gitBlobSHA1'];d=base64.b64decode(b,validate=True);assert len(d)==x['decodedBytes'] and sha(d)==x['decodedSHA256'];parts.append(d)
b=b''.join(parts);assert len(b)==M['zipBytes'] and sha(b)==M['zipSHA256']==P['zipSHA']
ov=J('OVERLAY-PIN.json') if (p/'OVERLAY-PIN.json').exists() else None;patches={}
if ov:
 assert sha((p/'PATCH-MANIFEST.json').read_bytes())==ov['manifestSHA']
 records=J('PATCH-MANIFEST.json')['cases'];C=J('cases.json');assert set(ov['keys'])==set(C)&set(records)
 patches={records[k]['file']:records[k]for k in ov['keys']};assert len(patches)==len(ov['keys'])
pat=re.compile(r'(\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6MidBank\)) (\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6ExternalInputIndex\) \([^()]+\))')
inv=re.compile(r'(\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6MidBank\)) \((\(Classical.choose OMA\.R_[A-Za-z0-9_]+\.c6ExternalInputIndex\) \([^()]+\))\)')
with zipfile.ZipFile(io.BytesIO(b))as z:
 assert z.testzip()is None;members={r['path']:r for r in M['members']};assert set(z.namelist())==set(members)
 for f,h in P['sourceFiles'].items():
  assert pathlib.Path(f).parts[0]in ('parents','reductions','proofs') and pathlib.Path(f).suffix=='.lean' and '..'not in pathlib.Path(f).parts
  d=z.read(f);assert sha(d)==h==members[f]['sha256'] and len(d)==members[f]['bytes']
  if f in patches:
   r=patches[f];assert r['terminal_only'] and r['inverse_exact'] and h==r['oldSHA256'];old=d.decode();new,n=pat.subn(r'\1 (\2)',old);assert n==r['inserted_parenthesis_pairs'] and inv.sub(r'\1 \2',new)==old;d=new.encode();assert sha(d)==r['newSHA256'] and len(d)==r['bytes']
  dest=p/f;dest.parent.mkdir(exist_ok=True)
  if dest.exists():assert dest.read_bytes()==d
  else:
   with dest.open('xb')as o:o.write(d)
 print('MATERIALIZED_CORRECTED_SELECTED',P['cohort'],len(P['sourceFiles']),len(patches),sha(b),flush=True)
