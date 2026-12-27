import zipfile,re,pathlib,sys
g=sys.argv[1];z=zipfile.ZipFile(f'private-triples/Triple{g}-checked.zip')
fs=['Tight.lean','Geo.lean','ZH7Logic.lean','Common.lean','Counts.lean','Graph.lean','More.lean','Proofs.lean']
out=''
for f in fs:
 s=z.read(f).decode()
 s=re.sub(r'^import.*\n','',s,flags=re.M)
 s=re.sub(r'^#.*\n','',s,flags=re.M)
 s=s.replace('namespace Higher','namespace Wedge').replace('end Higher','end Wedge').replace('Higher.','Wedge.')
 s=s.replace('Q7.Orbit001247','Wedge').replace('SnakePairPacking.pack_lt','Wedge.pack_lt')
 s=s.replace(' SnakeCut','').replace(' SnakeOneCrossing','').replace(' SnakePairPacking','')
 s=s.replace('open Wedge Higher','open Wedge')
 s=s.replace('num : Wedge.crossings p = 7','sideOpp : (p 0).1 ≠ (p 51).1')
 s=s.replace('have a := Wedge.lastSide p (by rw [h.num])','have a := h.sideOpp')
 s=s.replace('productAdj,e,col,SnakeCross45Parallel.packedVertex,adj_pack','e,col,adj_pack')
 s=s.replace('productAdj,e,col,SnakeCross45Parallel.packedVertex,pack_injective.eq_iff','e,col,pack_injective.eq_iff')
 s=s.replace('exact List.mem_filter.mpr ⟨hx,decide_eq_true ((Wedge.compatible h.sh).2.2.1 x hx)⟩','obtain ⟨u,_,eq⟩ := h.sh.port x hx\n    exact List.mem_filter.mpr ⟨hx,decide_eq_true (eq ▸ Wedge.pack_lt u)⟩')
 # original Lean module closes local namespaces at EOF; flatten explicitly
 opens=re.findall(r'^namespace (.+)$',s,re.M)
 closes=re.findall(r'^end (.+)$',s,re.M)
 for n in opens:
  if n not in closes:s+='\nend '+n+'\n'
 # numeric graph near is distinct from Wedge's list-neighborhood model
 if f in ['Common.lean','Graph.lean','More.lean','Proofs.lean']:
  if f=='Common.lean':
   k=s.index('namespace Q7.OrbitH7')
   s=s[:k]+re.sub(r'(?<![.\w])near\b','CertH7.near',s[k:])
  else:s=re.sub(r'(?<![.\w])near\b','CertH7.near',s)
 out+=s+'\n'
pathlib.Path(f'Triple{g}Physical.lean').write_text('import C7CoverCore\n'+out)
