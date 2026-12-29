"""Deterministic public source-only package transport. Never include private trace, bank, or credentials."""
from pathlib import Path,PurePosixPath
import sys,json,hashlib,zipfile,io,base64,os
H=lambda b:hashlib.sha256(b).hexdigest()
def safe(p):
 q=PurePosixPath(p);assert not q.is_absolute() and '..' not in q.parts and p==q.as_posix() and not any(x.lower().startswith(('private','secret','token','credential','.git')) for x in q.parts)
 assert q.suffix in ('.lean','.json','.py','.md','.txt','.sh','.log','.sha256') or q.name in ('identifier','SHA256SUMS'),p
 if q.suffix=='.lean':assert q.parts[0] in ('proofs','reductions','parents','statements'),p
 return q
def pack(src,out):
 src=src.resolve();out.mkdir(parents=True,exist_ok=True);parts=out/'parts';parts.mkdir(exist_ok=True)
 paths=sorted((p.relative_to(src).as_posix(),p) for p in src.rglob('*') if p.is_file())
 members=[];bio=io.BytesIO()
 with zipfile.ZipFile(bio,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
  for f,p in paths:
   safe(f);assert not p.is_symlink();buf=p.read_bytes()
   if p.suffix=='.lean':assert len(buf)<=524288 and p.read_text().startswith('import ')
   info=zipfile.ZipInfo(f,(1980,1,1,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
   z.writestr(info,buf,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9);members.append(dict(path=f,bytes=len(buf),sha256=H(buf)))
 raw=bio.getvalue();rows=[]
 for n,b in enumerate(raw[i:i+225000]for i in range(0,len(raw),225000)):
  f=f'parts/p{n:03d}.b64';t=base64.b64encode(b);(out/f).write_bytes(t);rows.append(dict(path=f,textBytes=len(t),textSHA256=H(t),decodedBytes=len(b),decodedSHA256=H(b)))
 manifest=dict(schema='public-source-only-parts-v1',status='SOURCE_ONLY_NO_KERNEL_NO_PRIVATE_TRACE',zipBytes=len(raw),zipSHA256=H(raw),parts=rows,members=members)
 (out/'PARTS-MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
 for f in ['EXACT-HANDOFF.json','HANDOFF-MANIFEST.json','GROUPS.json','PARENTS.json','cases.json']:
  if (src/f).exists():(out/f).write_bytes((src/f).read_bytes())
 check(out,None);print(out.name,len(rows),'parts',len(raw),'zip bytes',len(members),'exact files')
def check(out,dest):
 m=json.load(open(out/'PARTS-MANIFEST.json'));assert m['schema']=='public-source-only-parts-v1';raw=bytearray()
 for q in m['parts']:
  f=q['path'];assert f.startswith('parts/p')and f.endswith('.b64')and '..' not in f;t=(out/f).read_bytes();assert len(t)==q['textBytes']and H(t)==q['textSHA256'];b=base64.b64decode(t,validate=True);assert len(b)==q['decodedBytes']and H(b)==q['decodedSHA256'];raw.extend(b)
 assert len(raw)==m['zipBytes']and H(raw)==m['zipSHA256']
 with zipfile.ZipFile(io.BytesIO(raw))as z:
  assert z.testzip() is None;assert z.namelist()==[x['path']for x in m['members']]
  for q in m['members']:
   n=q['path'];safe(n);b=z.read(n);assert len(b)==q['bytes']and H(b)==q['sha256']
   if n.endswith('.lean'):assert len(b)<=524288
   if dest:
    f=dest/n;f.parent.mkdir(parents=True,exist_ok=True);assert not f.exists()or f.read_bytes()==b;f.write_bytes(b);assert H(f.read_bytes())==q['sha256']
   if (out/n).is_file()and '/'not in n:assert (out/n).read_bytes()==b
 return m
if __name__=='__main__':
 mode=sys.argv[1]
 if mode=='pack':pack(Path(sys.argv[2]),Path(sys.argv[3]))
 elif mode=='verify':m=check(Path(sys.argv[2]),Path(sys.argv[3])if len(sys.argv)>3 else None);print('EXACT',m['zipSHA256'],len(m['members']))
 else:raise SystemExit(2)
