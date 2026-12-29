import pathlib,json,re,hashlib,collections,sys
LANE=int(sys.argv[1]);assert 1<=LANE<=8
P=pathlib.Path;H=lambda x:hashlib.sha256(x).hexdigest();ns=lambda s:'OMA.R_'+s.replace('.','_');imp=lambda s:'import OMAReductions.R_'+s.replace('.','_');opt='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 900000000 in\n'
exec(P('plan_U60a7_indexed_bank_v1.py').read_text().split('# Check ordered LRAT exact hint replay')[0])
v7=P('emit_U25_V7_appendonly_chronological.py').read_text();exec(v7[v7.index('def decode(rows):'):v7.index('prev=base;prevBank=rootNs;')])
plan=json.load(open('U60a7-indexed-bank-plan-v1.json'));ld=P('U60a7-balanced-eight-lanes-source-only');la=json.load(open(ld/'SOURCE-AUDIT.json'));lane=la['lanes'][LANE-1];start=lane['oldCutRange'][0];a0,b0=plan['cuts'][start]['cut'],plan['cuts'][start+2]['cut'];assert a0==lane['inputCut'] and b0<lane['outputCut']
rootids=bank(a0);outids=bank(b0);old=len(rootids);local=nodes[a0:b0];ids=rootids+[i for i,m,h in local];ix={i:j for j,i in enumerate(ids)};assert old==lane["inputRows"] and len(ix)==len(ids) and len(ids)<16384;refBits=max(13,(len(ids)-1).bit_length());refMask=(1<<refBits)-1
packets=[];a=0;hints=0
for i,(nid,m,hh)in enumerate(local):
 if i>a and (i-a>=400 or hints+len(hh)>1600):packets.append((a,i));a=i;hints=0
 hints+=len(hh)
packets.append((a,len(local)))
sr=ld;au=la;f='reductions/'+lane['prior']+'.lean';prev=lane['prior'];inBank=lane['inputBank'];target=lane['target'];r=target+'.R1';N=ns(r);assert H((sr/f).read_bytes())==au['files'][f]['sha256'];finalGoal='False' if lane['outputBank'] is None else valid(lane['outputBank'],lane['outputRows'])
output=P(f'U60a7-lane{LANE}-first-gather-source-only');(output/'reductions').mkdir(parents=True,exist_ok=True);(output/'proofs').mkdir(exist_ok=True);files={}
def emit(kind,t,s):
 f=output/kind/(t+'.lean');f.write_text(s);b=f.read_bytes();assert len(b)<=524288 and len(f.name.encode())<=255;files[str(f.relative_to(output))]=dict(sha256=H(b),bytes=len(b));return f
states=[inBank];counts=[old];fexpr=[];records=[];s=imp(prev)+'\nimport Mathlib\nnamespace '+N+'\n'
for q,(a,b)in enumerate(packets,1):
 rows=local[a:b];freshids=[i for i,m,h in rows];expr=decode(freshids);fexpr.append(expr);sz=b-a;cnt=old+a;fresh=f'u25Fresh{q}';state=f'u25State{q}';freshNs=N+'.'+fresh;stateNs=N+'.'+state;prior=states[-1]
 s+=f'{opt}theorem {fresh} : ∃ b : Nat → Nat, b = {expr} := ⟨_,rfl⟩\n{opt}theorem {state} : ∃ b : Nat → Nat, b = (fun i => if i<{cnt} then (Classical.choose {prior}) i else (Classical.choose {fresh}) (i-{cnt})) := ⟨_,rfl⟩\n'
 states.append(stateNs);counts.append(cnt+sz);hc=sum(len(hh)for i,m,hh in rows);assert hc<=1600
 records.append(dict(packet=q,originalRange=[a0+a,a0+b],rows=sz,hints=hc,inputCount=cnt,outputCount=cnt+sz,freshWitness=freshNs,stateWitness=stateNs,exactHintMasks=True))
for q in range(1,len(states)):
 cnt=counts[q-1];sz=counts[q]-cnt;st=f'u25State{q}';oldState=states[q-1].rsplit('.',1)[-1]if q>1 else states[q-1];ff=f'u25Fresh{q}'
 s+=f'''{opt}theorem u25Inherited{q} (i : Nat) (h : i < {cnt}) : (Classical.choose {st}) i = (Classical.choose {oldState}) i := by
  rw [Classical.choose_spec {st}]
  simp only [if_pos h]
{opt}theorem u25FreshAt{q} (i : Nat) (h : i < {sz}) : (Classical.choose {st}) ({cnt}+i) = (Classical.choose {ff}) i := by
  rw [Classical.choose_spec {st}]
  have hn : ¬ {cnt}+i < {cnt} := by omega
  simp only [if_neg hn]
  rw [show {cnt}+i-{cnt}=i by omega]
'''
gather=[ix[i]for i in outids];assert all(ids[j]==i and mask(ids[j])==mask(i)for i,j in zip(outids,gather));packed=sum(j<<(refBits*i)for i,j in enumerate(gather));assert [(packed>>(refBits*i))&refMask for i in range(len(gather))]==gather
s+=f'{opt}theorem u60GatherRef : ∃ b : Nat → Nat, b = (fun i => ({hex(packed)} >>> ({refBits}*i)) &&& {refMask}) := ⟨_,rfl⟩\n{opt}theorem u60BankGather : ∃ b : Nat → Nat, b = (fun i => (Classical.choose {states[-1]}) ((Classical.choose u60GatherRef) i % {len(ids)})) := ⟨_,rfl⟩\n'
s+=f'''def H1 : Prop := ∀ f : Nat → Bool, ({valid(inBank,old)}) → {valid(states[-1],len(ids))}
def H2 : Prop := ∀ f : Nat → Bool, ({valid(N+".u60BankGather",len(outids))}) → {finalGoal}
{opt}theorem main : H1 → H2 → {ns(prev)}.H{target.rsplit(".H",1)[1]} := by
  intro h1 h2 f hf
  have all := h1 f hf
  apply h2 f
  intro i hi
  rw [Classical.choose_spec u60BankGather]
  exact all _ (Nat.mod_lt _ (by decide))
end {N}
''';rp=emit('reductions',r,s)
planNodes=[]
def balanced(a,b,t,prev):
 if b-a==1:planNodes.append(dict(kind='proof',packet=a+1,target=t,inputState=a,outputState=b,prev=prev));return
 mid=(a+b)//2;rr=t+'.R1';planNodes.append(dict(kind='reduction',file='reductions/'+rr+'.lean',target=t,inputState=a,mid=mid,outputState=b,prev=prev));balanced(a,mid,rr+'.H1',rr);balanced(mid,b,rr+'.H2',rr)
balanced(0,len(packets),r+'.H1',r)
engine=P('U25-C5-actual-Q7Rup-engine.leanfrag').read_text();assert H(engine.encode())=='1ec80920a9e3f06b09c865be97616e97adfa35140c54e5c48f1535f1dbac24d1'
src=P('emit_U25_sixth_complete.py').read_text();block=src[src.index('def concrete_state(q):'):src.index("for node in planNodes:\n if node['kind']!='proof'")];block=block.replace("packed_ref('seedRef',[ix[x]for x in external],13)","packed_ref('seedRef',[ix[x]for x in external],refBits)");exec(block)
probe=P('emit_U25_aggregate_origin_seed_probe.py').read_text();body=probe[probe.index('q=9;node='):probe.index(';a=json.loads((output/')].replace('q=9;node=','node=',1)
originAudit=[]
for q in range(1,len(packets)+1):
 exec(body)
 originAudit.append(dict(packet=q,target=target,sourceSHA=H(f.read_bytes()),bytes=f.stat().st_size,groups=auditgroups,seedCount=len(external),exactSameRUPRows=True))
for nd in planNodes:
 if nd['kind']=='proof':
  q=nd['packet'];f='proofs/'+nd['target']+'.lean';records[q-1].update(leaf=f,sourceSHA=files[f]['sha256'],bytes=files[f]['bytes'])
 else:assert nd['file']in files
# All H1 chronological append proof subtree; H2 is untouched actual remaining goal, not a missing map.
graph={ns_:dict(file=fp,sha256=files[fp]['sha256'],children=ch)for ns_,fp,ch in [(P(str(rp)).stem.rsplit('.R1',1)[0],str(rp.relative_to(output)),[r+'.H1',r+'.H2'])]}
for nd in planNodes:
 k=nd['target'];fp=nd['file']if nd['kind']=='reduction'else'proofs/'+k+'.lean';ch=[P(fp).stem+'.H1',P(fp).stem+'.H2']if nd['kind']=='reduction'else[];graph[k]=dict(file=fp,sha256=files[fp]['sha256'],children=ch)
assert len(files)==2*len(packets) and len(graph)==len(files)
obj=dict(status='SOURCE_ONLY U60a7 exact first merged cuts gather midpoint; H2 remaining donor not emitted; no runtime',traceSHA='a2c8da060a51ef81b4ff7cb0b6edb18496d7edd0b30b7a949215bf290954061b',lane=LANE,inputCut=a0,outputCut=b0,removedIntermediateCut=plan['cuts'][start+1]['cut'],refBits=refBits,inputRows=old,appendRows=len(ids),outputRows=len(outids),adds=len(local),hints=sum(x['hints']for x in records),packetCount=len(packets),maxPacketHints=max(x['hints']for x in records),root=rp.name,rootSourceSHA=files[str(rp.relative_to(output))]['sha256'],rootParentSourceSHA=next(x['sourceSHA']for x in la['roots']if x['file']=='reductions/'+lane['prior']+'.lean'),gatherRefSHA=H(','.join(map(str,gather)).encode()),exactGatherIDs=True,exactGatherMasks=True,allOriginalRowsPreserved=True,files=files,records=records,origin=originAudit,nodes=graph,remainingTarget=r+'.H2',maxBytes=max(x['bytes']for x in files.values()),oldMapLeavesEliminated=8)
(output/'SOURCE-AUDIT.json').write_text(json.dumps(obj,indent=2)+'\n');print('U60 first merged gather',len(files),len(packets),'adds',obj['adds'],'hints',obj['hints'],'root bytes',rp.stat().st_size,'max',obj['maxBytes'])
