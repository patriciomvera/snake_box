import pathlib,json,hashlib,re
P=pathlib.Path;H=lambda b:hashlib.sha256(b).hexdigest();ns=lambda s:'OMA.R_'+s.replace('.','_');imp=lambda s:'import OMAReductions.R_'+s.replace('.','_');opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 900000000 in\n'
exec(P('plan_U60a7_indexed_bank_v1.py').read_text().split('# Check ordered LRAT exact hint replay')[0]);v7=P('emit_U25_V7_appendonly_chronological.py').read_text();exec(v7[v7.index('def decode(rows):'):v7.index('prev=base;prevBank=rootNs;')]);pl=json.load(open('U60a7-indexed-bank-plan-v1.json'));cuts=[x['cut']for x in pl['cuts']];assert len(cuts)==173 and cuts[-1]==len(nodes)==103593

# Existing first-gather genuine root H2 residual ranges. Split only by exact archived cut positions,
# independent conditional bank transitions (no new proof search or replay), max two old cuts per cohort.
ld=P('U60a7-balanced-eight-lanes-source-only');la=json.load(open(ld/'SOURCE-AUDIT.json'));filesTotal=0;allCohorts=[]
for lane in la['lanes']:
 L=lane['lane'];first=P(f'U60a7-lane{L}-first-gather-source-only');ad=json.load(open(first/'SOURCE-AUDIT.json'));start,end=lane['oldCutRange'];start+=2;assert cuts[start]==ad['outputCut'];positions=list(range(start,end,2))+[end];bounds=[cuts[i]for i in positions];assert bounds[0]==ad['outputCut'] and bounds[-1]==lane['outputCut']
 prev=P(ad['root']).stem;target=ad['remainingTarget'];assert target==prev+'.H2';source=first/'reductions'/ad['root'];assert H(source.read_bytes())==ad['rootSourceSHA']
 ib=(ns(prev)+'.u60BankGather',ad['outputRows']);ob=None if lane['outputBank']is None else (lane['outputBank'],lane['outputRows']);out=P(f'U60a7-lane{L}-balanced-continuation-source-only');(out/'reductions').mkdir(parents=True,exist_ok=True);files={};cohorts=[];rootsMeta=[]
 def emit(a,b,target,prev,ib,ob,depth):
  if b-a==1:
   lo,hi=bounds[a],bounds[b];bi=bank(lo);bo=bank(hi);assert len(bi)==ib[1] and (ob is None or len(bo)==ob[1]);h=sum(len(h)for _,_,h in nodes[lo:hi]);cohorts.append(dict(lane=L,cohort=a+1,target=target,prior=prev,inputCut=lo,outputCut=hi,inputBank=ib[0],inputRows=ib[1],outputBank=None if ob is None else ob[0],outputRows=len(bo),adds=hi-lo,hints=h,oldCutRange=[positions[a],positions[b]],depth=depth,inputIdsSHA=H(','.join(map(str,bi)).encode()),outputIdsSHA=H(','.join(map(str,bo)).encode()),requiresGatherOrigin=(a==0)));return
  mid=(a+b)//2;cut=bounds[mid];rr=target+'.R1';N=ns(rr);midids=bank(cut);bankname='u60Bank'+str(cut);m=(N+'.'+bankname,len(midids));assert H(','.join(map(str,midids)).encode())==pl['cuts'][positions[mid]]['idsSHA'];body=f'{imp(prev)}\nimport Mathlib\nnamespace {N}\n{opt}theorem {bankname} : ∃ b : Nat → Nat, b = {decode(midids)} := ⟨_,rfl⟩\n'
  def trans(x,y):return f'∀ f : Nat → Bool, ({valid(*x)}) → '+('False'if y is None else valid(*y))
  body+=f'def H1 : Prop := {trans(ib,m)}\ndef H2 : Prop := {trans(m,ob)}\n{opt}theorem main : H1 → H2 → {ns(prev)}.H{target.rsplit(".H",1)[1]} := by\n  intro h1 h2 f hf\n  exact h2 f (h1 f hf)\nend {N}\n'
  fp=out/'reductions'/(rr+'.lean');fp.write_text(body);assert fp.stat().st_size<=524288 and len(fp.name.encode())<=255;files[str(fp.relative_to(out))]=dict(sha256=H(fp.read_bytes()),bytes=fp.stat().st_size);rootsMeta.append(dict(target=target,file=str(fp.relative_to(out)),sourceSHA=H(fp.read_bytes()),midpoint=cut,midBank=m[0],midCount=m[1],children=[rr+'.H1',rr+'.H2'],inputCut=bounds[a],outputCut=bounds[b],prior=prev,depth=depth))
  emit(a,mid,rr+'.H1',rr,ib,m,depth+1);emit(mid,b,rr+'.H2',rr,m,ob,depth+1)
 emit(0,len(bounds)-1,target,prev,ib,ob,0)
 assert len(files)==len(cohorts)-1 and sum(x['adds']for x in cohorts)==bounds[-1]-bounds[0] and all(x['inputCut']==y['outputCut']for x,y in zip(cohorts[1:],cohorts))
 d=dict(status='SOURCE_ONLY exact independent conditional continuation cohorts; no proof runtime, first gather H1 still pending',lane=L,target=target,parentSource=ad['rootSourceSHA'],traceSHA=pl['traceSHA'],bounds=bounds,roots=rootsMeta,cohorts=cohorts,files=files,totalAdds=sum(x['adds']for x in cohorts),totalHints=sum(x['hints']for x in cohorts),maxBytes=max(x['bytes']for x in files.values()),terminalEmpty=ob is None)
 (out/'SOURCE-AUDIT.json').write_text(json.dumps(d,indent=2)+'\n');print('lane',L,len(cohorts),'cohorts',len(files),'roots',d['totalAdds'],'adds',d['totalHints'],'hints',d['maxBytes'],'maxB');allCohorts+=cohorts;filesTotal+=len(files)
print('TOTAL',len(allCohorts),'cohorts',filesTotal,'roots',sum(x['adds']for x in allCohorts),'adds',sum(x['hints']for x in allCohorts),'hints')
