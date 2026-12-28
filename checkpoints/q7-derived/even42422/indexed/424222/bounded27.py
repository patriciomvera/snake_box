from bounded import *
def main():
 from tempfile import TemporaryDirectory
 home=Path(__file__).resolve().parent
 pkg,d=map(Path,sys.argv[1:3]);d.mkdir(exist_ok=True,parents=True)
 plan=json.loads((home/'plan.json').read_bytes())
 assert sha((home/'plan.json').read_bytes())=='e637d16674281736665cfc096444da5ffc14620c57afdd7275a0eb3d04d39665'
 assert sha((home/'emit.py').read_bytes())=='1f21dd7b89db7ad523f4ec9efba512fccc3fd304359658075c75f0c2905e4de4'
 assert sha((home/'splice.py').read_bytes())=='c2dc328fd874a6138fac686d8ca3f2f9c6df9b86072124a2348f39c9492b6d4a'
 manifest=json.loads((pkg/'manifest.json').read_bytes())
 scope='42422221113 42422221114 42422221121 42422221122 42422221123 42422221211 42422221212 4242222122 42422222111 42422222112 42422222113 4242222212 424222222 424222311124 424222311131 424222311132 42422231114 42422231121 42422231122 42422231123 42422231211 42422231212 42422231213 4242223122 4242223211 4242223212 424222322'.split()
 rows={}
 with TemporaryDirectory(dir=d) as temp:
  for k in scope:
   if plan['nodes'][k]['resolutions']<=17000:continue
   r=k
   while r[:-1] in manifest:r=r[:-1]
   folder=Path(temp)/r
   if not folder.exists():subprocess.run([sys.executable,'-I',home/'emit.py',pkg,folder,r],check=True)
   idx=json.loads((folder/'index.json').read_bytes())['nodes'][k]
   v=plan['nodes'][k]
   assert all(idx[name]==v[name]for name in ('target','file','original','ancestors','subgoals')) and not v['subgoals']
   f=folder/(k+'.lean')
   s=(f if f.exists()else pkg/v['file']).read_text()
   assert sha(s.encode())==idx['source']
   for parts in range((v['resolutions']+12999)//13000,1,-1):
    b,info=emit(s,parts)
    if len(b)<=524288:break
   assert len(b)<=524288,(k,len(b))
   assert sum(x[1]for x in info)==v['resolutions']
   assert s.split('theorem OMA.solution :')[1].split(' := by')[0]==b.decode().split('theorem OMA.solution :')[1].split(' := by')[0]
   h=sha(b)
   assert h!=v['source']
   chain=v['ancestors'][0]
   for x in v['ancestors'][1:]+[h]:chain=sha(bytes.fromhex(chain+x))
   tokens=b''.join(x.to_bytes(2,'little')for x in toks(s))
   rows[k]=dict(target=v['target'],file=v['file'],ordered_chain=chain,ancestors=v['ancestors'],source=h,indexed_input=idx['source'],bytes=len(b),blocks=info,tokens_sha256=sha(tokens))
   (d/(k+'.lean')).write_bytes(b)
   print(k,len(b),max(x[1]for x in info),flush=True)
 (d/'bounded.json').write_text(json.dumps(rows,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
