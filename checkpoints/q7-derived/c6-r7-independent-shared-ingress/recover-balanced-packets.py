"""Deterministic exact archive replay, no SAT and no Lean. Private source normalization."""
from pathlib import Path
import array,hashlib,json,io,heapq,sys,os
G=sys.argv[1];assert G in ['R7','R21'];P=Path.cwd()
src=P.parent/('c6-r7-restored-2355'if G=='R7'else'c6-r21-restored-0055')/'verify/monotone-next8-shared-catalogue-recovery';out=P/G;out.mkdir(exist_ok=True)
sha=lambda x:hashlib.sha256(x).hexdigest();s=(src/'emit-c6-whole-root-paged-half.py').read_text()
exec(s[s.index('def mask('):s.index("for group in ['R7','R21']:")]);exec(s[s.index('decode='):s.index('resolve=')])
plan=json.load(open(src/'plan.json'));a=json.load(open(src/'audit.json'));meta=json.load(open(src/(G+'-compact/meta.json')));N=meta['nodes'];base=meta['base'];goal=meta['goal']
L,R,V=(array.array('I')for _ in range(3))
for ar,k in [(L,'left'),(R,'right'),(V,'pivot')]:
 raw=(src/(G+'-compact')/k).read_bytes();assert sha(raw)==meta['sha256'][k];ar.frombytes(raw)
del raw
mark=bytearray(N);last=array.array('I',[0])*N;mark[goal]=1;last[goal]=goal+1
for i in range(goal,base-1,-1):
 if mark[i]:
  l,r=L[i],R[i];mark[l]=mark[r]=1
  if not last[l]:last[l]=i
  if not last[r]:last[r]=i
ids=array.array('I',(i for i in range(base,goal+1)if mark[i]));assert len(ids)==plan['summary']['exact_full_ops']
roots={}
with io.StringIO((src/('exact'+G+'.cnf')).read_text())as f:
 next(f)
 for j,line in enumerate(f,1):
  if mark[j]:roots[j]=mask(map(int,line.split()[:-1]))
assert [hex(roots[x])for x in a['root_catalogue_ids']]==a['root_masks']
# All midpoint locations exact from archived balanced plan, except first eighth internal nodes (never emit).
leaves=[x for x in plan['nodes']if x['kind']=='packed_transition_leaf'];assert len(leaves)==256
bridges={x['middle_id']:x for x in plan['nodes']if x['kind'] in ('root_three_H','certified_middle_bridge')}
emitLeaf={x['lo_index']:(n,x) for n,x in enumerate(leaves)if n>=32}
endLeaf={x['hi_index']:(n,x) for n,x in enumerate(leaves)if n>=32}
# Only midpoint boundaries needed by disjoint new packets/roots. all 224 leaves and genuine joins preserved.
wanted={int(k.split(':')[0][3:])for _,x in emitLeaf.values()for k in (x['input_bank'],x['output_bank'])if k.startswith('mid')}
# All new internal midpoints appear at boundaries, plus predecessor root middle.
print(G,'arrays pinned',len(ids),'emit',len(emitLeaf),'snapshots',len(wanted),flush=True)
snap={}
for name,order,ms in [('roots',a['root_catalogue_ids'],[roots[x]for x in a['root_catalogue_ids']])]:
 snap[name]=(order,ms)
learned={};remaining=dict(roots);mc={};liveLeaf=None;pending=None;metaRows=[]
even=((1<<(2*3000))-1)//3
def exact_resolve(u,v):
 h=u&(v>>1)&even
 if h:assert h&(h-1)==0;return (u^h)|(v^(h<<1))
 h=v&(u>>1)&even;assert h and h&(h-1)==0;return (v^h)|(u^(h<<1))
def sparse(m):
 ix=codes(m);assert len(ix)<=128 and max(ix,default=0)+1<8192 and min(ix,default=2)>=2
 n=sum((x+1)<<(13*j)for j,x in enumerate(ix));assert sum(1<<(((n>>(13*j))&8191)-1)for j in range(len(ix)))==m
 return hex(n)
def pack(tok):
 pad=tok+[0]*((-len(tok))%16);pos=0;ps=[]
 while pos<len(pad):
  d=min(6,((len(pad)-pos)//16).bit_length()-1);n=16*2**d;c=pad[pos:pos+n];pos+=n
  z=sum(v<<(17*j)for j,v in enumerate(c));assert [(z>>(17*j))&131071 for j in range(n)]==c;ps.append(f'ReplayFast.packedGroup {d} {hex(z)}')
 def tree(xs):
  if len(xs)==1:return xs[0]
  j=len(xs)//2;return '(ReplayFast.Prog.seq ('+tree(xs[:j])+') ('+tree(xs[j:])+'))'
 return tree(ps)
def packet(n,x,mc):
 AA,am=snap[x['input_bank']];BB,bm=snap[x['output_bank']];assert len(AA)==x['input_count'] and len(BB)==x['output_count']
 for j,m in zip(AA,am):mc[j]=m
 for j,m in zip(BB,bm):mc[j]=m
 xs=ids[x['lo_index']:x['hi_index']+1];assert len(xs)==x['operations'];amap={j:k for k,j in enumerate(AA)};bset=set(BB);new=[i for i in BB if i not in amap];seeds=set();lastlocal={}
 for i in xs:
  for j in (L[i],R[i]):
   lastlocal[j]=max(lastlocal.get(j,0),i)
   if j<xs[0]:seeds.add(j)
  if i in bset:lastlocal[i]=xs[-1]+1
 assert seeds<=set(AA);seed=sorted(seeds);slots={j:k for k,j in enumerate(seed)};free=[];maxslot=len(seed);acc=None;tok=[];rows=[];writes={}
 for iz,i in enumerate(xs):
  l,r=L[i],R[i];assert mc[i]==exact_resolve(mc[l],mc[r]);assert l in slots or acc==l;assert r in slots or acc==r
  if acc==r:l,r=r,l
  if acc!=l:tok.append(4*slots[l]+1)
  tok.append(4*slots[r]+2)
  for j in {l,r}:
   if lastlocal[j]==i and j in slots:
    k=slots.pop(j);heapq.heappush(free,k);writes.pop(k,None)
  acc=i;end=(iz+1)%1024==0 or iz==len(xs)-1;nxt=xs[iz+1]if iz+1<len(xs)else None
  must=end or lastlocal.get(i)!=nxt or nxt is None or i not in (L[nxt],R[nxt])
  if must and i in lastlocal:
   if free:k=heapq.heappop(free)
   else:k=maxslot;maxslot+=1
   slots[i]=k;tok.append(4*k+3);writes[k]=i
  if end:
   carry=sorted((k,mc[j])for k,j in writes.items()if slots.get(j)==k)
   rows.append({'tok':tok,'carry':carry,'last_archive_row':i});tok=[];writes={};acc=None
 depth=0
 while 4**depth<maxslot:depth+=1
 state=[mc[seed[0]]]*(4**depth)
 for k,j in enumerate(seed):state[k]=mc[j]
 ops=0
 for row in rows:
  st=state.copy();acc=st[0]
  for tok in row['tok']:
   tag=tok&3;k=tok>>2
   if tag==1:acc=st[k]
   elif tag==2:acc=exact_resolve(acc,st[k]);ops+=1
   elif tag==3:st[k]=acc
  for k,m in row['carry']:assert st[k]==m;state[k]=m
 assert ops==len(xs)
 ref=[2*amap[j]if j in amap else 2*slots[j]+1 for j in BB]
 assert all((mc[AA[v//2]]if v%2==0 else state[v//2])==mc[j]for v,j in zip(ref,BB))
 packed=[{'program':pack(row['tok']),'carry':[(k,sparse(m))for k,m in row['carry']],'last_archive_row':row['last_archive_row']}for row in rows]
 z=dict(summary=dict(exact_ops=ops,blocks=len(rows),seed_count=len(seed),out_count=len(BB),inherited_outputs=len(BB)-len(new),new_outputs=len(new),max_slot=maxslot,depth=depth,carry_rows=sum(len(z['carry'])for z in packed),first_archive_row=xs[0],last_archive_row=xs[-1],all_actual_block_masks_exact=True),target=x['target'],input_bank=x['input_bank'],output_bank=x['output_bank'],seed_ids=[amap[i]for i in seed],seed_masks=[hex(mc[i])for i in seed],outrefs=ref,blocks=packed,input_count=len(AA),output_count=len(BB),output_masks_sha256=sha(json.dumps(list(map(hex,bm))).encode()),input_ids_sha256=sha(array.array('I',AA).tobytes()),output_ids_sha256=sha(array.array('I',BB).tobytes()))
 fp=out/f'PRIVATE-packet-{n:03d}.json';fp.write_text(json.dumps(z,separators=(',',':'))+'\n')
 metaRows.append(dict(packet=n,target=x['target'],archive_range=[x['lo_index'],x['hi_index']],summary=z['summary'],input_ids_sha256=z['input_ids_sha256'],output_ids_sha256=z['output_ids_sha256'],artifact=fp.name,sha256=sha(fp.read_bytes())))
 if n%8==7:print(G,'normalized through',n,'packets',len(metaRows),flush=True)
for pos,i in enumerate(ids):
 l,r,k=L[i],R[i],V[i];u=roots[l]if l<base else learned[l];v=roots[r]if r<base else learned[r];x=1<<(2*k);y=x<<1
 if not(u&x and v&y):assert u&y and v&x;l,r=r,l;u,v=v,u
 result=(u^x)|(v^y)
 if i in wanted:
  rr=bridges[i];kv=learned|remaining;expr,order,ms,ph=bankexpr(kv,[l,r]);assert ph==rr['page_data_sha256'] and sha(array.array('I',order).tobytes())==rr['ordered_ids_sha256'] and len(order)==rr['bank_count'] and hex(result)==rr['middle_result']
  for side,oi,om in [('before',order,ms),('after',order+[i],ms+[result])]:
   n=f'mid{i}:{side}';snap[n]=(oi,om)
  # exact public-compatible theorem witness source generated separately; retain original masks/IDs privately.
  fp=out/f'PRIVATE-mid-{i}.json';fp.write_text(json.dumps(dict(id=i,order=order,masks=list(map(hex,ms)),result=hex(result),target=rr['target'],bank_count=len(order),bank_orderSHA=rr['ordered_ids_sha256'],pageSHA=ph,expression=expr),separators=(',',':'))+'\n')
 if pending is not None:
  n,z,pool=pending;assert z['output_bank'] in snap;packet(n,z,pool);pending=None
 if pos in emitLeaf:liveLeaf=emitLeaf[pos];mc={}
 if liveLeaf is not None:mc[l]=u;mc[r]=v;mc[i]=result
 if pos in endLeaf:
  assert liveLeaf==endLeaf[pos];n,z=liveLeaf;liveLeaf=None
  if z['output_bank']=='goal':
   assert i==goal and result==0;snap['goal']=([i],[0]);packet(n,z,mc)
  else:pending=(n,z,mc)
  mc={}
 learned[i]=result
 for j in {l,r}:
  if last[j]==i:
   if j>=base:del learned[j]
   else:del remaining[j]
 # Keep snapshot only until its adjacent two leaves have been processed; snapshots can be re-read private as needed. 
 if i in wanted and pending is None:
  for k0 in list(snap):
   if k0.startswith('mid') and int(k0.split(':')[0][3:])<i and k0 not in ([liveLeaf[1]['input_bank']]if liveLeaf else[]):del snap[k0]
assert len(metaRows)==224 and pending is None
q=dict(status='PRIVATE deterministic exact archived normalization; no Lean/SAT/runtime',group=G,planSHA=sha((src/'plan.json').read_bytes()),rootSHA=plan['summary']['root_source_sha256'],arraySHAs=meta['sha256'],allFullArchiveOps=len(ids),normalizedPackets=len(metaRows),normalizedExactOps=sum(v['summary']['exact_ops']for v in metaRows),records=metaRows)
(out/'PRIVATE-NORMALIZED-PACKETS.json').write_text(json.dumps(q,indent=2)+'\n');print(G,'DONE',q['normalizedPackets'],q['normalizedExactOps'],flush=True)
