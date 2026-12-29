"""Read-only finite arithmetic on the already published 51 port families. Not a path/SAT search or Lean proof."""
import pathlib,re,ast,itertools,json,collections,hashlib
p=pathlib.Path('G9-upper-v6-root-pilot-ready');P=json.load(open(p/'PARENTS.json'));b=(p/P[2]['path']).read_bytes();assert hashlib.sha256(b).hexdigest()==P[2]['sha256'];D0=ast.literal_eval(re.search(r't = #(\[\[.*?\]\]) :=',b.decode())[1])
N=lambda x:{x^(1<<i)for i in range(6)}
def sig(t):
 x,*r=t;return tuple(sorted(sum((((y^x)>>i)&1)<<j for j,y in enumerate(r)) for i in range(6)))
T=[(0,12,48,n)for n in [3,15,23,29,63]]
forbid={sig(t):t for d in T for t in itertools.permutations(d)}
def comps(v):
 v=set(v);c=[]
 while v:
  q=[v.pop()];seen=set(q)
  for u in q:
   for x in N(u)&v:v.remove(x);q.append(x);seen.add(x)
  c.append(seen)
 return c
rows=[]
for i,D in enumerate(D0):
 Ns={x:N(x)for x in D};F={x for x in range(64)if sum(x in Ns[d]for d in D)>=3};assert not any(y in Ns[x]for x,y in itertools.combinations(D,2));best=-100;detail=None;forestbest=-100;cutbest=-100;combined=-100;cd=None
 matched=next(((t,forbid[sig(t)])for q in itertools.combinations(D,4)for t in itertools.permutations(q)if sig(t)in forbid),None)
 for b in (0,1):
  S=[d for d in D if d.bit_count()%2!=b];V=[x for x in range(64)if x.bit_count()%2==b and x not in D];fixed=[x for x in V if x in F];r=9-len(fixed)
  for k in range(1,len(S)+1):
   for T in itertools.combinations(S,k):
    cutbest=max(cutbest,len(set().union(*(Ns[x]for x in T)))-2*k-9)
    if k>=2:
     E={v for v in V if sum(v in Ns[d]for d in T)==2};forestbest=max(forestbest,len(E)-(k-1)-r-len(set(fixed)&E))
  for a in itertools.product((-1,0,1),repeat=len(S)):
   if not any(a):continue
   w={v:sum(z for d,z in zip(S,a)if v in Ns[d])for v in V};lb=4*sum(a)+min([0]+list(a));ub=sum(w[x]for x in fixed)+sum(sorted((w[x]for x in V if x not in F),reverse=True)[:r])
   if lb-ub>best:best=lb-ub;detail=(b,S,a,lb,ub)
   for T in [S]+[list(x)for x in itertools.combinations(S,2)]:
    if len(T)<2:continue
    E={v for v in V if sum(v in Ns[d]for d in T)==2};need=max(0,len(E)-len(T)+1)
    for c in (1,2):
     ww={v:w[v]+c*(v in E)for v in V};ll=lb+c*need;uu=sum(ww[v]for v in fixed)+sum(sorted((ww[v]for v in V if v not in F),reverse=True)[:r])
     if ll-uu>combined:combined=ll-uu;cd=(b,T,a,c,need,ll,uu)
 possible=comps(set(range(64))-F);Dcomp=next(c for c in possible if D[0]in c);colors=[sum(x.bit_count()%2==b for x in Dcomp)for b in (0,1)];conn=set(D)<=Dcomp and min(colors)>=23
 comps2=comps(set(range(64))-F-set(D));mandatory=[c for c in comps2 if any(sum(x.bit_count()%2==b for x in c)>9-sum(x.bit_count()%2==b for x in F)for b in (0,1))]
 rows.append(dict(index=i,ports=D,forced_holes=sorted(F),matched_existing_narrowed_isometry=matched,cut_max_deficit=cutbest,signed_degree_max_deficit=best,signed_degree_witness=detail,forest_max_deficit=forestbest,combined_signed_forest_max_deficit=combined,combined_witness=cd,connected_possible=conn,component_color_sizes=colors,mandatory_components=len(mandatory),excluded=best>0 or cutbest>0 or forestbest>0 or combined>0 or not conn or len(mandatory)>len(D)+1 or matched is not None))
assert [x['index']for x in rows if x['excluded']]==[50]
out={'status':'bounded necessary geometry audit, no new complete donor family exclusion or formal closure. Sole case50 already known weighted star exclusion.','source_donorSet_sha256':P[2]['sha256'],'source_donorSet_ref':'8cf9034eac3fb64c657c636fc86356722044d22b','historical_general_narrowed_ref':'be1eb6b94cc459b1416bf130e152140ddee8309d/checkpoints/q7-derived/c5-triangle/ready/source/TriangleCoverage5.lean','necessary_conditions':'Contracted projected path; each known double port has projected degree2 except at most one endpoint per parity; nine holes each parity; forced holes ≥3 known port-neighbors; forest connector subset bound; connected component ≥23 each color; signed coefficients -1,0,1 and shared connector weights1,2. No path enumeration or hole assignment search.','rows':rows}
q=pathlib.Path('C6-geometry-signed-capacity-audit.json');q.write_text(json.dumps(out,indent=2)+'\n');print('50 survive; one already known excluded',hashlib.sha256(q.read_bytes()).hexdigest())
