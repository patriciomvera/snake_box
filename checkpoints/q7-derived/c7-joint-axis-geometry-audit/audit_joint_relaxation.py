import ast,json,itertools,collections
groups=ast.literal_eval("[([0,24,40,48,7],[590,593,595,598,607,631,633,635,638,717,723,725,735,759,761,763,764,2031,3710]),([0,24,40,48,9],[913,915,918,1121,1123,1237,1238,1251,1253,1254,1446]),([0,24,40,48,11],[846,851,1251]),([0,36,40,48,7],[717,723,725,735,737,739,751,759,846,853,854,857,860,863,865,867,1631,1633,1634,1823,2017,2019,2043,2146,2299]),([0,36,40,48,13],[917,924,927,1369,1372,1375,1377,1436,1439,1823,2017]),([0,20,40,48,7],[716,717,723,729,735,759,764,793,799,803,805,815,827,828,829,846,851,857,863,867,869,870,879,887,892,893,1241,1247,1251,1253,1263,1271,1275,1631,1660,2019,2021,2031,2039,2043,2045,2277,2287,2295,2406,2415,2423,2428,2429,3063,3068,3069]),([0,20,40,48,13],[921,927,956,957,1241,1247,1626,1631,1637,1647,1660,1661,1695,1724,2031,2045,2046]),([0,20,40,48,19],[1626,1631,1635,2019,2031]),([0,20,40,48,25],[794,805,806,828,1695,2031]),([0,60,12,48,7],[723,725,759,1237,1241,1247,1263,1366,1369,1381,1382,1399])]")
ALL=(1<<128)-1
adj=[sum(1<<(v^(1<<a)) for a in range(7)) for v in range(128)]
par=[sum(1<<v for v in range(128) if v.bit_count()%2==q)for q in range(2)]
def vs(mask):
 while mask:
  l=mask&-mask;yield l.bit_length()-1;mask^=l
def geom(occ,baseEmpty,S):
 # Direct necessary conditions for a forced occupied set (no full snake search).
 if occ&baseEmpty:return None
 empty=baseEmpty
 for v in vs(occ):
  if (v&63) not in S:
   opp=v^64
   if occ>>opp&1:return None
   empty|=1<<opp
 for v in vs(occ):
  d=(adj[v]&occ).bit_count()
  if d>2:return None
  if d==2:empty|=adj[v]&~occ
 if empty&occ:return None
 avail=ALL&~empty
 if any((occ&p).bit_count()>26 or (avail&p).bit_count()<26 for p in par):return None
 # All occupied component induced graphs must be paths, never cycles,
 # and each proper component must retain at least one available exit.
 rest=occ
 while rest:
  v=(rest&-rest).bit_length()-1;stack=[v];comp=0
  while stack:
   u=stack.pop()
   if comp>>u&1:continue
   comp|=1<<u
   stack.extend(vs(adj[u]&occ&~comp))
  rest&=~comp
  degsum=sum((adj[u]&comp).bit_count()for u in vs(comp))
  if degsum>=2*comp.bit_count():return None
  if not any((adj[u]&occ).bit_count()<2 and (adj[u]&avail&~occ) for u in vs(comp)):return None
 # At least seven possible disjoint edge ports in each axis remains necessary.
 counts=[]
 for a in range(7):
  mask=1<<a;cnt=sum(bool(avail>>v&1 and avail>>(v^mask)&1) for v in range(128) if not v&mask)
  counts.append(cnt)
  if cnt<7:return None
 # Exact profile edge bounds and compatible endpoint signature.
 fcounts=[sum(bool(occ>>v&1 and occ>>(v^(1<<a))&1) for v in range(128) if not v&(1<<a))for a in range(7)]
 ep=[v for v in vs(avail) if (adj[v]&occ).bit_count()<=1];eset=set(ep)
 A=any(all(fcounts[a]<= (9 if a==b else 7)<=counts[a] for a in range(7)) for b in range(6)) and any((v^127) in eset for v in ep)
 B=False
 for a,b in itertools.combinations(range(6),2):
  if not all(fcounts[c]<=(8 if c in (a,b) else 7)<=counts[c] for c in range(7)):continue
  d=127^(1<<a)^(1<<b)
  if any((v^d) in eset for v in ep):B=True;break
 return (A,B,counts,empty.bit_count(),len(ep),fcounts)

def candidate_from_triple(u,v,w,a):
 bit=1<<a
 return sum(1<<x for x in set((u,v,w,u^bit,v^bit,w^bit)))
records=[];checks=0
for gi,(base,cs) in enumerate(groups):
 for k in cs:
  S=set(base+[k//64,k%64]);assert len(S)==7
  initial=sum((1<<v)|(1<<(v+64)) for v in S)
  D=[sum((x^v).bit_count()==1 for v in S)for x in range(64)]
  E=sum((1<<x)|(1<<(x+64)) for x in range(64)if D[x]>=3)
  pairs=[(u,v)for u,v in itertools.combinations(sorted(S),2)if (u^v).bit_count()==2]
  common=[sum((1<<x)|(1<<(x+64))for x in range(64)if (x^u).bit_count()==1 and (x^v).bit_count()==1) for u,v in pairs]
  profiles=[]
  for profile in (0,1):
   occ=initial;chosen=[];success=True
   # Fixed axis order, monotone single pass, no backtracking, no SAT or snake construction.
   for a in range(6):
    bit=1<<a;found=None
    for u in range(128):
     if u&bit:continue
     near=[v for v in range(128)if not v&bit and (u^v).bit_count()==2]
     for v,w in itertools.combinations(near,2):
      added=candidate_from_triple(u,v,w,a);new=occ|added;checks+=1
      if any((new&m).bit_count()>1 for m in common):continue
      res=geom(new,E,S)
      if res is None or not res[profile]:continue
      found=(new,[u,v,w],res);break
     if found:break
    if not found:success=False;break
    occ,witness,res=found;chosen.append({'axis':a,'ports':witness})
   final=geom(occ,E,S)
   profiles.append(dict(profile='9+6x7' if profile==0 else '2x8+5x7',jointRelaxedWitness=success,axesCompleted=len(chosen),forcedOccupied=occ.bit_count(),forcedEmpty=final[3] if final else None,potentialEndpoints=final[4] if final else None,forcedAxisEdges=final[5] if final else None,potentialAxisEdges=final[2] if final else None,choices=chosen))
  records.append(dict(base=base,k=k,ports=sorted(S),profiles=profiles))
summary=dict(schema='q7.c7.joint-axis-greedy-relaxation-audit.v1',status='Deterministic one-pass local fork compatibility relaxation, no backtracking, no solver/full snake search. Success only certifies a partial forced-occupancy relaxation; failure proves nothing.',sets=len(records),candidateIncidenceChecks=checks,profiles=[{'profile':name,'jointRelaxedWitnesses':sum(r['profiles'][i]['jointRelaxedWitness']for r in records),'greedyNoWitness':sum(not r['profiles'][i]['jointRelaxedWitness']for r in records),'axesHistogram':dict(collections.Counter(r['profiles'][i]['axesCompleted']for r in records))}for i,name in enumerate(['9+6x7','2x8+5x7'])],records=records)
print(json.dumps(summary))
