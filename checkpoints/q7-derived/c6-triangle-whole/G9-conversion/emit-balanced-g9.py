#!/usr/bin/env python3
"""Complete source-only G9 donor tree, one pass over existing LRAT.
Default emits a dormant standalone package with a real physical group
statement (& explicit local assembly). --target requires caller-provided
genuine OMA parent source containing that exact physical statement.
Does not launch Lean, mutate any accepted file, or inspect private data not
provided by the user's exact G9 archive."""
from pathlib import Path
import os,sys,subprocess,zipfile,hashlib,json,array,re,heapq,shutil,importlib.util
here=Path(__file__).resolve().parent; work=here.parent.parent
original=work/'c6-r2-static.8EjD5wbL/shared-R7-recovery/higher-sib23-private'
source=here.parent/'Q7-C6-five-groups-source-pending.tar.zst'
# Borrow the accepted R7/R21 architecture *byte-for-byte* except logical target
# and physical G9 provider. Archive generation never invokes a prover.
s=(original/'emit-c6-whole-root-paged-half.py').read_text()
exec(s[s.index('model="""'):s.index("for group in ['R7','R21']:")])
s=(original/'emit-full-balanced-source-archive.py').read_text()
exec(s[s.index('def ns(t):'):s.index('import zipfile,tempfile')])
spec=importlib.util.spec_from_file_location('conv',here/'convert-g9.py');g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
C,L,R,P,ids,roots,last,base,goal=g.C,g.L,g.R,g.P,g.ids,g.roots,g.last,g.base,g.goal
sha=lambda x:hashlib.sha256(x).hexdigest()
# Genuine exact physical group: all three historical pair orbits as one
# Family.Fits condition. Same physical model as accepted R7 donor root.
anc=next((original/'direct-empty-h2-only-fixed/reductions').glob('*.lean'));s=anc.read_text()
physical=s.split('def H1 : Prop :=\n',1)[1].split('\n let f :=',1)[0]
assert physical.endswith('([0,12,48,7] : List Nat) ⊆ d) →')
physical=physical.replace('[0,12,48,7]','[0,40,48,9]')
physical=physical[:-3]+'∧ (∃ q ∈ ([(17,24),(17,57),(24,55),(31,55)] : List (Nat × Nat)), d.Perm ([0,40,48,9]++[q.1,q.2]))) →'
# Root target name is explicitly a standalone placeholder, not OMA registration.
# To integrate, use --target with exact genuine parent H (after own source audit).
import argparse
ap=argparse.ArgumentParser();ap.add_argument('--target');args=ap.parse_args()
target=args.target or 'G9Physical.H1';root=target+'.R1';rns=ns(root)
if args.target:assert target.startswith('SnakeInBox.') and re.search(r'\.H[1-4]$',target)
banks={};orders={};nodes=[];bridgeby={};leafs=[]
def build(lo,hi,A,B,t,top=False):
 assert lo<=hi
 if hi-lo+1<=18000 and not top:
  row={'kind':'packed_transition_leaf','target':t,'file':'proofs/'+t+'.lean','input_bank':A,'output_bank':B,'lo_index':lo,'hi_index':hi};nodes.append(row);leafs.append(row);return
 mid=(lo+hi)//2
 # real small-pivot resolution selected in original order; no artificial branch.
 while mid<hi and P[ids[mid]]>127:mid+=1
 if mid==hi:
  mid=(lo+hi)//2
  while mid>lo and P[ids[mid]]>127:mid-=1
 assert lo<mid<hi and P[ids[mid]]<=127
 i=ids[mid];bank='mid'+str(i);red=root if top else t+'.R1'
 row={'kind':'root_three_H' if top else 'certified_middle_bridge','target':t,'file':'reductions/'+red+'.lean','input_bank':A,'output_bank':B,'lo_index':lo,'hi_index':hi,'middle_bank':bank,'middle_id':i};nodes.append(row);bridgeby[i]=row
 build(lo,mid-1,A,bank+':before',red+'.H'+('2'if top else '1'))
 build(mid+1,hi,bank+':after',B,red+'.H'+('3'if top else '2'))
build(0,len(ids)-1,'roots','goal',target,True)
assert sum(r['hi_index']-r['lo_index']+1 for r in leafs)+len(bridgeby)==len(ids)
assert max(len(Path(r['file']).name)for r in nodes)<=255
rexp,rids,rmasks,rhash=bankexpr(roots,sorted(roots)[:2]);rn=len(rids)
banks['roots']=(f'(Classical.choose {rns}.c6RootBank) {{i}}',rn);orders['roots']=array.array('I',rids)
banks['goal']=('0',1);orders['goal']=array.array('I',[goal])
# Collect all actual *live* frontier banks from original unique-pivot replay.
# Each bank stores real clause masks once, no cumulative prefix proof repeats.
payloads={};live=dict(roots)
for i in ids:
 l,r,k=L[i],R[i],P[i];u=live[l];v=live[r];assert C[i]==(u^(1<<(2*k)))|(v^(1<<(2*k+1)))
 if i in bridgeby:
  row=bridgeby[i];bank=row['middle_bank'];expr,order,masks,ph=bankexpr(live,[l,r]);n=len(order)
  assert all(C[j]==m for j,m in zip(order,masks))
  nn=ns(Path(row['file']).stem)
  orders[bank+':before']=array.array('I',order);orders[bank+':after']=orders[bank+':before']+array.array('I',[i])
  banks[bank+':before']=(f'(Classical.choose {nn}.c6MidBank) {{i}}',n)
  banks[bank+':after']=(f'if {{i}}<{n} then (Classical.choose {nn}.c6MidBank) {{i}} else '+hex(C[i]),n+1)
  payloads[i]=(expr,masks,u,v,k,C[i]);row.update(bank_count=n,page_data_sha256=ph,ordered_ids_sha256=sha(orders[bank+':before'].tobytes()),midpoint_pivot=k,midpoint_result=hex(C[i]))
 live[i]=C[i]
 for j in set((l,r)):
  if last[j]==i:del live[j]
assert live=={goal:0}
# Root physical premises, exact root/mid bank witness and certificate split.
top=nodes[0];assert top['kind']=='root_three_H';expr,masks,u,v,k,res=payloads[top['middle_id']];n=len(masks);bk=top['middle_bank']
h1=physical+'\n '+model+'\n ∀ f : Nat → Bool, (∀ n,0<n → (f n=true ↔ A n)) →\n '+valid(('(Classical.choose c6RootBank) {i}',rn))
h2=implication(('(Classical.choose c6RootBank) {i}',rn),('(Classical.choose c6MidBank) {i}',n))
localAfter=('if {i}<'+str(n)+' then (Classical.choose c6MidBank) {i} else '+hex(res),n+1)
h3=implication(localAfter,None)
assert len(h1)<=2000 and len(h2)<=2000 and len(h3)<=2000,(len(h1),len(h2),len(h3))
code='import OMAReductions.R_'+target.rsplit('.H',1)[0].replace('.','_')+'\nimport Mathlib\nnamespace '+rns+'\n'+resolve+'\n'+bankThm('c6RootBank',rexp,rmasks)+'\n'+bankThm('c6MidBank',expr,masks)+'\n'
code+=f"""set_option maxHeartbeats 8000000 in
theorem c6Middle (f : Nat → Bool) (h : {valid(('(Classical.choose c6MidBank) {i}',n))}) : {valid(localAfter)} := by
  intro i hi
  split
  · exact h i (by assumption)
  · have a := h 0 (by decide)
    have b := h 1 (by decide)
    rw [(Classical.choose_spec c6MidBank).2.1] at a
    rw [(Classical.choose_spec c6MidBank).2.2.1] at b
    have z := c6Resolve f {hex(u)} {hex(v)} {k} a b
    have eq : (({hex(u)} : Nat) ^^^ 2^(2*{k})) ||| (({hex(v)} : Nat) ^^^ 2^(2*{k}+1)) = {hex(res)} := by decide +kernel
    rwa [eq] at z
def H1 : Prop :=
{h1}
def H2 : Prop :=
{h2}
def H3 : Prop :=
{h3}
theorem main : H1 → H2 → H3 → {targetprop(target)} := by
  intro h1 h2 h3 z w d h
"""
code+='\n'.join('  '+x.lstrip() if x.lstrip().startswith('let ') else '   '+x.lstrip()for x in model.splitlines())
code+='''
  let f : Nat→Bool := fun n => @decide (A n) (Classical.propDecidable _)
  have link : ∀ n,0<n → (f n=true ↔ A n) := by intro n hn; simp [f]
  exact h3 f (c6Middle f (h2 f (h1 z w d h f link)))
end '''+rns+'\n'
# Accepted source engine and real hypothesis tree reused; no source files are
# claimed accepted. Default placeholder renamed to actual local module names
# only when writing local assembly.
def rootpart(n):
 return subprocess.check_output(['tar','--zstd','-xOf',str(source),f'rup-groups/G9/G9RootPart{n:03d}.lean']).decode()
desc={}
rowpairs=[]
for j in range(13):
 raw=rootpart(j).split('def rows : List (Rule × Nat) := [\n',1)[1].split('\n]',1)[0]
 for row in raw.splitlines():
  m=re.fullmatch(r'\s*\((.*), (0x[0-9a-f]+)\),?',row);assert m,row
  expr0,w=m.groups();x=int(w,16);v=0
  while x:v|=1<<(x%8192);x//=8192
  rowpairs.append((expr0,v))
assert len(rowpairs)==len(roots)
for j,(r,m)in zip(sorted(roots),rowpairs):
 assert roots[j]==m,(j,r,hex(m),hex(roots[j]))
 desc[j]=r
# Direct physical root catalogue, exact typed descriptor rules, compact pages.
rows=[desc[j]for j in rids];assert len(rows)==rn and all(m&3==0 for m in rmasks)
groups=[(0,2)]+[(i,min(i+64,rn))for i in range(2,rn,64)]
pages=['['+', '.join(rows[l:h])+']'for l,h in groups[1:]]
def tree(l,r):
 if r-l==1:return pages[l]
 m=(l+r)//2;return f'(if page < {m} then {tree(l,m)} else {tree(m,r)})'
header=(original/'R7-physical-catalogue-range-pilot/PhysicalModelHeader.lean').read_text()
header=re.sub(r'(?s)namespace C6R7Literal\n.*?\nend C6R7Literal\n','',header,count=1)
header=header.replace(header.splitlines()[0],'import OMAReductions.R_'+root.replace('.','_'),1)
head,tail=header.split('theorem sheetZ ',1);header=head+'theorem sheetZ '+tail.replace('[0,12,48,7]','[0,40,48,9]')
seed=subprocess.check_output(['tar','--zstd','-xOf',str(source),'SeedRules.lean']).decode()
seed='\n'.join(x for x in seed.splitlines()if not x.startswith(('import ','#print axioms ')))+'\n'
seed=seed.replace('labels.1 (by decide) ok','labels.1 (Nat.zero_lt_succ 2) ok').replace('labels.2 (by decide) ok','labels.2 (Nat.zero_lt_succ 4) ok')
seed=seed.replace('(hm : 0<m)','(hm : Nat.lt 0 m)').replace('(hi : i<m)','(hi : Nat.lt i m)').replace('(hj : j<m)','(hj : Nat.lt j m)')
# Mathlib-compatible prior verified general root model bridges already in header.
bridge=(original/'emit-physical-catalogue-provider-pilot.py').read_text().split("bridge=r'''",1)[1].split("'''",1)[0]
pc=header+seed+bridge+f'''
namespace G9PhysicalProvider
open Wedge Higher Higher.Glued Higher.Six Higher.Forty Higher.Slack TriangleSeed
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def rowsPage (page : Nat) : List Rule := {tree(0,len(pages))}
def row (i : Nat) : Rule :=
  if i=0 then {rows[0]} else if i=1 then {rows[1]} else
    (rowsPage ((i-2)/64))[(i-2)%64]?.getD (.pin 0 0)
def validRow (i : Nat) : Prop :=
  (row i).good [0,40,48,9] [0,40,48,9] [0,40,48,9] [(17,24),(17,57),(24,55),(31,55)] 1 [] ∧
  (row i).val [0,40,48,9] &&& 3 = 0 ∧
  (row i).val [0,40,48,9] = (Classical.choose {rns}.c6RootBank) i
'''
for j,(lo,hi)in enumerate(groups):
 pc+=f'''
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked{j} : ∀ j : Fin {hi-lo}, validRow ({lo}+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec {rns}.c6RootBank).1]
  decide +kernel
'''
def check_tree(l,r,indent):
 sp=' '*indent
 if r-l==1:
  lo,hi=groups[l]
  return f'{sp}have h := checked{l} ⟨i-{lo},by omega⟩\n{sp}have e : {lo}+(i-{lo})=i := by omega\n{sp}simpa only [e] using h\n'
 m=(l+r)//2;cut=groups[m][0];a=check_tree(l,m,indent+2);b=check_tree(m,r,indent+2)
 return f'{sp}by_cases h{l}_{r} : i<{cut}\n{sp}· '+a.lstrip()+f'{sp}· '+b.lstrip()
pc+='theorem checked (i : Nat) (hi : i<'+str(rn)+') : validRow i := by\n'+check_tree(0,len(groups),2)+'\nend G9PhysicalProvider\n'
pc+=f'''
open Wedge Higher Higher.Glued Higher.Six Higher.Forty Higher.Slack TriangleSeed
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem OMA.solution : {rns}.H1 := by
  classical
  intro z w d h f link i hi
  rcases h with ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,sub0,fit0⟩
  obtain ⟨w',d',hs,hcross,sub⟩ := C6Projection.sheetZ z w d
    ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,sub0⟩
  have wm' : ∀ x,x∈w'↔x∈w := by
    intro x
    rw [hs.seen x,wm x]
    simp only [C6Projection.colOfZ]
  have dm' : ∀ x,x∈d'↔x∈d := by
    intro x
    rw [hs.ports x,dm x]
    unfold Wedge.Double
    simp only [C6Projection.colOfZ,C6Projection.ofZ]
  have dp : d'.Perm d := (List.perm_ext_iff_of_nodup hs.distinct dn).mpr dm'
  have fit : Higher.Family.Fits [0,40,48,9] [(17,24),(17,57),(24,55),(31,55)] d' := by
    obtain ⟨q,hq,hp⟩ := fit0
    exact ⟨q,hq,dp.trans hp⟩
  have lim : ((Higher.Slack.side true).map (Higher.Slack.penalty [0,40,48,9] w')).sum ≤ 1 :=
    Higher.Forty.budget hs sub (by decide)
  have eq : ∀ n,0<n → f n=Higher.Six.model (C6Projection.ofZ z) d' w' n := by
    intro n hn
    apply C6Projection.boolAgree
    exact (link n hn).trans (C6Projection.modelCompact z w d w' d' wm' dm' n hn).symm
  let r := G9PhysicalProvider.row i
  have good := G9PhysicalProvider.checked i hi
  change r.good [0,40,48,9] [0,40,48,9] [0,40,48,9] [(17,24),(17,57),(24,55),(31,55)] 1 [] ∧
    r.val [0,40,48,9] &&& 3 = 0 ∧ r.val [0,40,48,9] = (Classical.choose {rns}.c6RootBank) i at good
  have sat := TriangleSeed.Rule.sound hs hcross sub sub (by decide) rfl fit lim (by simp) r good.1
  have v := C6Projection.transferMask f _ eq (r.val [0,40,48,9]) good.2.1 sat
  rw [←good.2.2]
  exact v
'''
# Generate all bridge/leaf source and exact manifests; archive data private.
archive=here/('G9-complete-balanced-source-PENDING.zip' if not args.target else 'G9-OMA-retarget-source-PENDING.zip')
assert not archive.exists()
rows_meta=[];files={}
def write(z,f,code,kind,extra):
 assert len(code.encode())<=524288,(f,len(code.encode()))
 assert shutil.disk_usage(here).free>180*1024**2
 assert f not in files
 raw=code.encode();z.writestr(f,raw);d={'file':f,'sha256':sha(raw),'bytes':len(raw),'kind':kind,**extra}
 files[f]=d;rows_meta.append(d)
with zipfile.ZipFile(archive,'x',zipfile.ZIP_DEFLATED,compresslevel=3)as z:
 write(z,top['file'],code,'root_three_H',{'physical_H1_chars':len(h1),'H2_chars':len(h2),'H3_chars':len(h3),'exact_mid':top['middle_id']})
 write(z,'proofs/'+root+'.H1.lean',pc,'physical_full',{'exact_roots':rn,'typed_rows':len(rows),'row_pages':len(groups)})
 for i,row in bridgeby.items():
  if i==top['middle_id']:continue
  bcode=make_bridge(row,banks,rns,payloads[i]);write(z,row['file'],bcode,'certified_middle_bridge',{'exact_mid':i,'bank_count':row['bank_count'],'page_data_sha256':row['page_data_sha256']})
 for row in leafs:
  xs=ids[row['lo_index']:row['hi_index']+1];A=orders[row['input_bank']];B=orders[row['output_bank']];Amap={j:k for k,j in enumerate(A)};Bset=set(B);lo=xs[0];hi=xs[-1]
  seeds=set();lastlocal={}
  for i in xs:
   for j in(L[i],R[i]):
    lastlocal[j]=max(lastlocal.get(j,0),i)
    if j<lo:seeds.add(j)
   if i in Bset:lastlocal[i]=hi+1
  assert seeds<=set(A);seedids=sorted(seeds);slots={j:k for k,j in enumerate(seedids)};free=[];nextslot=len(seedids);tok=[];acc=None
  for i in xs:
   l,r=L[i],R[i];assert l in slots or l==acc;assert r in slots or r==acc
   if acc==r:l,r=r,l
   if acc!=l:tok.append(4*slots[l]+1)
   tok.append(4*slots[r]+2)
   for j in(l,r):
    if lastlocal[j]==i and j in slots:heapq.heappush(free,slots.pop(j))
   acc=i
   if i in lastlocal:
    if free:nslot=heapq.heappop(free)
    else:nslot=nextslot;nextslot+=1
    slots[i]=nslot;tok.append(4*nslot+3)
  prov=[2*Amap[j]if j in Amap else 2*slots[j]+1 for j in B]
  sw=max(1,(len(A)-1).bit_length());ow=max(1,max(prov,default=0).bit_length());_,sh=packed_field([Amap[j]for j in seedids],sw);_,oh=packed_field(prov,ow);_,ph=progexpr(tok)
  row.update(seed_provider={'bits':sw,'packed_bytes_sha256':sh},output_provider={'bits':ow,'packed_bytes_sha256':oh},program={'data_sha256':ph},max_slots=nextslot)
  lcode,extra=make_leaf(row,ids,L,R,orders,banks,original);write(z,row['file'],lcode,'packed_transition_leaf',extra)
 assert sum(x['exact_ops']for x in rows_meta if x['kind']=='packed_transition_leaf')+len(bridgeby)==len(ids)
 byred={Path(k).stem:k for k in files if k.startswith('reductions/')}
 for row in rows_meta:
  f=row['file'];base0=Path(f).stem.removesuffix('.R1')if f.startswith('reductions/')else Path(f).stem
  parent=base0.rsplit('.H',1)[0];anc=[]
  while parent in byred:
   anc.append(byred[parent]);parent=parent.rsplit('.H',1)[0]
  if f!=top['file']:assert anc[-1]==top['file']
  row['ordered_relative_ancestors']=list(reversed(anc));row['ordered_relative_ancestor_shas']=[files[x]['sha256']for x in row['ordered_relative_ancestors']]
 manifest={'status':'complete G9 source candidate; no new kernel/official verdict; standalone root placeholder must be replaced only by a genuine accepted ancestor with exact physical H','target':target,'physical_original_G9':physical+' False','historical_done':'Higher.Family.Done [0,40,48,9] [(17,24),(17,57),(24,55),(31,55)]','input':g.meta,'root_catalogue_sha256':rhash,'root_data_source_bytes':len(code.encode()),'actual_ops_once':len(ids),'new_scopes':len(rows_meta),'leaf_count':len(leafs),'reduction_count':len(bridgeby),'largest_source_bytes':max(x['bytes']for x in rows_meta),'all_exact_root_descriptors':rn,'max_basename_chars':max(len(Path(x['file']).name)for x in rows_meta),'files':rows_meta}
 z.writestr('SOURCE-ONLY-AUDIT.json',json.dumps(manifest,indent=2)+'\n')
 z.writestr('SHA256SUMS',''.join(x['sha256']+'  '+x['file']+'\n'for x in rows_meta))
with zipfile.ZipFile(archive)as z:assert z.testzip()is None
print(json.dumps({k:v for k,v in manifest.items()if k!='files'},indent=2))
print('ARCHIVE',archive.stat().st_size,sha(archive.read_bytes()))
