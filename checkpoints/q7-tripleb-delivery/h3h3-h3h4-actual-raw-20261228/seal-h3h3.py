import pathlib,hashlib,json
root=pathlib.Path(__file__).parent.resolve()
exec((root/'audit.py').read_text().split('meta=json.loads',1)[0])
tag='h3h3';p=pathlib.Path('/tmp/q7-tripb-h3h3-source/offline/h3h3-refined-audit');pkg=p.parent/'pkg';hashes={f.strip():h for h,f in (l.split(None,1)for l in (p/'SHA256SUMS.offline').read_text().splitlines())};cases=json.loads((p/'cases.json').read_bytes());pr=json.loads((p/'SOURCE-PROVENANCE.json').read_bytes());d=json.loads((root/'EXACT-RECEIPT-AUDIT.json').read_bytes())[tag]
assert d['totals']['total_accepted']==len(cases)==410
records={}
for num in range(1,23):
 g='tripb_'+tag+'_'+str(num).zfill(2);file=p.parent/(g+'-raw.json');raw=json.loads(file.read_bytes());log=(p.parent/(g+'.log')).read_text();hs,cs,markers,staged=scan_log(log)
 assert raw['run_id']==52299833376 and raw['group']==g
 for row in raw['rows']:
  k=row['key'];assert k not in records;rv={f:x['content'].encode()for f,x in row['rawFiles'].items()};rr=verify_row(k,cases[k],rv,hs,cs,markers,staged,hashes,pkg);assert rr['accepted']
  records[k]={'key':k,'source':cases[k]['sha256'],'target':cases[k]['target'],'ordered_ancestor_shas':rr['input_shas'],'verdict_sha256':rr['raw_sha256']['verdict.json'],'all_raw_hashes':rr['raw_sha256'],'prior_raw_file':file.name,'prior_raw_file_sha256':sha(file.read_bytes()),'prior_published_scope':'existing C7 raw receipts groups1-22; exact prefix closure proofs 9954c7ea761d3e98a9473215b05b1337d1818f8a; original run52299833376'}
for group,g in d['groups'].items():
 for rr in g['rows']:
  k=rr['key'];assert rr['accepted']and k not in records
  records[k]={'key':k,'source':cases[k]['sha256'],'target':cases[k]['target'],'ordered_ancestor_shas':rr['input_shas'],'verdict_sha256':rr['raw_sha256']['verdict.json'],'all_raw_hashes':rr['raw_sha256'],'artifact_file':g['artifact']['name'],'artifact_id':g['artifact']['id'],'artifact_sha256':g['artifact']['digest'].split(':')[1]}
assert set(records)==set(cases)
prior=json.loads((root/'PRIOR10-ACTUAL-AUDIT.json').read_bytes())['records']
assert len(prior)==10 and set(prior)==set(pr['prior'])
for t,r in prior.items():
 k=r['key'];assert k not in records
 records[k]=r
 cases[k]={'target':t,'file':r['file'],'subgoals':r['subgoals']}
assert len(records)==len(cases)==420
bytarget={x['target']:k for k,x in cases.items()};assert set(bytarget)==set(pr['scope'])
edges=[]
for k,x in cases.items():
 ch=[pathlib.Path(x['file']).name.removesuffix('.lean')+'.H'+str(i)for i in range(1,x['subgoals']+1)]
 records[k]['children']=[bytarget[c]for c in ch]
 edges += [(k,bytarget[c])for c in ch]
seen=set()
def walk(k):
 assert k not in seen;seen.add(k)
 for x in records[k]['children']:walk(x)
walk('tripb_h3h3_54_01');assert seen==set(records) and len(edges)==419
audit={'status':'COMPLETE actual official checker whole TripleB H3.H3, not an original Q7 proposition','target':cases['tripb_h3h3_54_01']['target'],'root_key':'tripb_h3h3_54_01','nodes':len(records),'edges':len(edges),'zero_missing':True,'source_ref':source_ref,'checker':checker,'actual_run':52299833376,'workflow_head':sources[tag]['head'],'root_receipt':records['tripb_h3h3_54_01'],'record_map':records,'prior_actual':10,'current_effective':410,'collective_replacements':pr['collective']}
(root/'H3-H3-COMPLETE.json').write_text(json.dumps(audit,indent=2)+'\n');print('COMPLETE',len(records),len(edges),'root',audit['root_receipt'],'SHA',sha((root/'H3-H3-COMPLETE.json').read_bytes()),flush=True)
