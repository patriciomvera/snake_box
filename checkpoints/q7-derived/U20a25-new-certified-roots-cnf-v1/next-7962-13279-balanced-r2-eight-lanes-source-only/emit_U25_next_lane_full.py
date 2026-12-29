import pathlib,json,re,hashlib,sys
P=pathlib.Path;LANE=int(sys.argv[1]);assert 1<=LANE<=8
full=P('emit_U25_aggregate_full_v2.py').read_text();base=P('emit_U25_aggregate_6534_7962.py').read_text()
base=base.replace("plan_U25_indexed_bank_v1.py","plan_U25_indexed_bank_v1.py")
i=base.index("plan=json.loads(");j=base.index("packets=[]",i)
base=base[:i]+"""ld=pathlib.Path('U25-next-7962-13279-balanced-r2-eight-lanes-source-only');la=json.load(open(ld/'SOURCE-AUDIT.json'));lane=la['lanes'][LANE-1];a0,b0=lane['inputCut'],lane['outputCut'];rootids=bank(a0);outids=bank(b0);assert len(rootids)==lane['inputRows'] and len(outids)==lane['outputRows'];old=len(rootids);local=nodes[a0:b0];ids=rootids+[i for i,m,h in local];ix={i:j for j,i in enumerate(ids)};assert len(ix)==len(ids)
"""+base[j:]
i=base.index("prior=json.loads(");j=base.index("output=pathlib.Path",i)
base=base[:i]+"""prev=lane['prior'];target=lane['target'];r=target+'.R1';N=ns(r);p=ld/'reductions'/(prev+'.lean');prior=dict(path=str(p),sha256=H(p.read_bytes()));assert prior['sha256']==la['files']['reductions/'+prev+'.lean']['sha256'];inBank=lane['inputBank'];outBank=lane['outputBank']
"""+base[j:]
base=base.replace("U25-aggregate-6534-7962-source-only",f"U25-next-lane{LANE}-complete-source-only").replace("hints+len(hh)>1800","hints+len(hh)>1600").replace('assert hc<=1800','assert hc<=1600').replace('{ns(prev)}.H2 := by','{ns(prev)}.H{target.rsplit(".H",1)[1]} := by').replace('assert len(mapout)==4458','assert len(mapout)==len(outids)')
# Reuse the accepted origin-indexed flat-state theorem and exact map backend.
i=full.index("# Insert theorem-only");full=full[i:];full=full.replace("assert len(originProbes)==17","assert len(originProbes)==len(packets)-1").replace('assert len(files)==1+(len(packets)-1)+len(packets)+5==41','assert len(files)==2*len(packets)+5').replace("ranges=[(0,1152),(1152,2304),(2304,3456),(3456,len(outids))]","cut=((len(outids)+255)//256)*64;ranges=[(0,cut),(cut,2*cut),(2*cut,3*cut),(3*cut,len(outids))]").replace("assert len(mapout)==4458","assert len(mapout)==len(outids)").replace('i < 1152','i < {cut}').replace('i < 2304','i < {2*cut}').replace('i < 3456','i < {3*cut}')
full=full[:full.index("obj.update(status=")]+"""obj.update(status='SOURCE_ONLY full U25 exact next lane, origin indexed flat final map, no runtime',files=files,records=records,originProbes=originProbes,finalMapRoot=M,finalMapRanges=ranges,allSourceReady=True,remainingSourceNotGenerated=False,priorSkeleton='ec102f49aa598c9cc64ca9a841cb082372e4b770',archiveArtifact=52356631599,archiveSHA='0fa7eb51212744949908cac998dfabbf064a4f2e0bb038d226580cf237d200ae',maxSourceBytes=max(x['bytes']for x in files.values()),totalFiles=len(files),lane=LANE)
(output/'SOURCE-AUDIT.json').write_text(json.dumps(obj,indent=2)+'\\n');print('U25 lane',LANE,len(files),'packets',len(packets),'rows',obj['rows'],'hints',obj['hints'],'max',obj['maxSourceBytes'])
"""
basegen=base;exec(full)
