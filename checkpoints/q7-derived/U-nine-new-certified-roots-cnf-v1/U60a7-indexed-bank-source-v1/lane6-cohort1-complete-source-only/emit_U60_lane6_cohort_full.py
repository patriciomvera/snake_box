import pathlib,json,re,hashlib,sys
P=pathlib.Path;COHORT=int(sys.argv[1]);assert 1<=COHORT<=10
# Reuse exact archive-backed source-only architecture from actual U25 aggregate and U60 first packet proofs.
full=P('emit_U25_aggregate_full_v2.py').read_text();base=P('emit_U25_aggregate_6534_7962.py').read_text()
base=base.replace('plan_U25_indexed_bank_v1.py','plan_U60a7_indexed_bank_v1.py')
i=base.index('plan=json.loads(');j=base.index('packets=[]',i)
base=base[:i]+"""ld=pathlib.Path('U60a7-lane6-balanced-continuation-source-only');la=json.load(open(ld/'SOURCE-AUDIT.json'));lane=la['cohorts'][COHORT-1];a0,b0=lane['inputCut'],lane['outputCut'];rootids=bank(a0);outids=bank(b0);assert len(rootids)==lane['inputRows'] and len(outids)==lane['outputRows'];old=len(rootids);local=nodes[a0:b0];ids=rootids+[i for i,m,h in local];ix={i:j for j,i in enumerate(ids)};assert len(ix)==len(ids);refBits=max(13,(len(ids)-1).bit_length())
"""+base[j:]
i=base.index('prior=json.loads(');j=base.index('output=pathlib.Path',i)
base=base[:i]+"""prev=lane['prior'];target=lane['target'];p=ld/'reductions'/(prev+'.lean');prior=dict(path=str(p),sha256=H(p.read_bytes()));assert prior['sha256']==la['files']['reductions/'+prev+'.lean']['sha256'];inBank=lane['inputBank'];outBank=lane['outputBank']
if COHORT==1:
 d=pathlib.Path('U60a7-lane6-cohort1-gather-canonical-source-only');g=json.load(open(d/'SOURCE-AUDIT.json'));target=g['remainingTarget'];prev=target.rsplit('.H',1)[0];p=d/'reductions'/(prev+'.lean');prior=dict(path=str(p),sha256=H(p.read_bytes()));assert prior['sha256']==g['files']['reductions/'+prev+'.lean']['sha256'];inBank=g['inputBank']
r=target+'.R1';N=ns(r)
"""+base[j:]
base=base.replace('U25-aggregate-6534-7962-source-only',f'U60a7-lane6-cohort{COHORT}-complete-source-only').replace('hints+len(hh)>1800','hints+len(hh)>1600').replace('assert hc<=1800','assert hc<=1600').replace('{ns(prev)}.H2 := by','{ns(prev)}.H{target.rsplit(".H",1)[1]} := by').replace('assert len(mapout)==4458','assert len(mapout)==len(outids)').replace("packed_ref('seedRef',[ix[x]for x in external],13)","packed_ref('seedRef',[ix[x]for x in external],refBits)")
i=full.index('# Insert theorem-only');full=full[i:]
# Make exact dynamic ordinal encoding also apply to the reused packet_body before origin probe.
full=full.replace("src[src.index('def concrete_state(q):'):src.index('for node in planNodes:\\n if node[\\'kind\\']!=\\'proof\\'')]","src[src.index('def concrete_state(q):'):src.index('for node in planNodes:\\n if node[\\'kind\\']!=\\'proof\\'')].replace(\"packed_ref('seedRef',[ix[x]for x in external],13)\",\"packed_ref('seedRef',[ix[x]for x in external],refBits)\")")
full=full.replace('assert len(originProbes)==17','assert len(originProbes)==len(packets)-1').replace('assert len(files)==1+(len(packets)-1)+len(packets)+5==41','assert len(files)==2*len(packets)+5').replace('ranges=[(0,1152),(1152,2304),(2304,3456),(3456,len(outids))]','cut=((len(outids)+255)//256)*64;ranges=[(0,cut),(cut,2*cut),(2*cut,3*cut),(3*cut,len(outids))]').replace('assert len(mapout)==4458','assert len(mapout)==len(outids)').replace('i < 1152','i < {cut}').replace('i < 2304','i < {2*cut}').replace('i < 3456','i < {3*cut}').replace("packed_ref('finalRef',mapout,13)","packed_ref('finalRef',mapout,refBits)")
full=full[:full.index('obj.update(status=')]+"""obj.update(status='SOURCE_ONLY full U60 lane6 exact cohort, origin indexed flat final map, no runtime',files=files,records=records,originProbes=originProbes,finalMapRoot=M,finalMapRanges=ranges,allSourceReady=True,remainingSourceNotGenerated=False,priorSkeleton='8484d86944dcafa0065d8cf68b2117f26bbf46b1',archiveArtifact=18076394014,archiveSHA='ae18591dc3678cf54c83c803a80a549a50cfcea79e30fbba78e98695f55d1310',traceSHA=sha.hexdigest(),maxSourceBytes=max(x['bytes']for x in files.values()),totalFiles=len(files),cohort=COHORT,refBits=refBits)
(output/'SOURCE-AUDIT.json').write_text(json.dumps(obj,indent=2)+'\\n');print('U60 lane6 cohort',COHORT,len(files),'packets',len(packets),'rows',obj['rows'],'hints',obj['hints'],'max',obj['maxSourceBytes'])
"""
basegen=base;exec(full)
