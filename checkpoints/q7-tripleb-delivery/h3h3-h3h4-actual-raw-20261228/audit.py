import re,sys,json,pathlib,hashlib,gzip,base64,zipfile,collections
root=pathlib.Path(__file__).resolve().parent;sha=lambda b:hashlib.sha256(b).hexdigest()
sources={'h3h3':{'run':52299833376,'head':'0fc20f758517403fc844a044a20240101c1cc6f9','manifest':'6e4a3d9675100a41a9502b7f14281263144e0b142dd4e1fcec90c4ea593ef645'},'h3h4':{'run':52299842892,'head':'05ef600fefc7a35dea7f59303ae089b68cd126f4','manifest':'9c40e64466ba327d2555061964dae222ae1185f58cfa1e14add982853761818d'}}
source_ref='d6fc73580db7bdbab13c251b2ee77f61bd6f0c3b';checker='26b4f6bc54ca49aa93a9f51111849daac01d9519'
rawnames={'check.log','checked.sha256','lint.log','verdict.json','metrics.txt','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json'}
allow={'propext','Classical.choice','Quot.sound'}
def scan_log(log):
 hs={};cs={};markers={};staged={}
 for l in log.splitlines():
  m=re.search(r'Q7_B_HASH (\S+) (\S+) (\d+) ([0-9a-f]{64})',l)
  if m:
   k=(m[1],m[2]);v=(int(m[3]),m[4]);assert k not in hs or hs[k]==v;hs[k]=v
  m=re.search(r'Q7_B_RECEIPT (\S+) (\S+) (\d+) (\d+) ([A-Za-z0-9+/=]+)',l)
  if m:
   k=(m[1],m[2]);part=int(m[3]);v=(int(m[4]),m[5]);assert part not in cs.setdefault(k,{}) or cs[k][part]==v;cs[k][part]=v
  m=re.search(r'Q7_B_(ACCEPTED|UNVERIFIED) (\S+)',l)
  if m:assert m[2] not in markers or markers[m[2]]==m[1];markers[m[2]]=m[1]
  m=re.search(r'Q7_LINEAGE (\S+) (.*)',l)
  if m:staged[m[1]]=m[2].split()
 return hs,cs,markers,staged
def verify_row(k,x,raw,hs,cs,markers,staged,hashes,pkg):
 if set(raw)!=rawnames:return {'key':k,'state':'incomplete raw','files':sorted(raw),'accepted':False}
 hraw={f:sha(v)for f,v in raw.items()}
 for f,v in raw.items():
  assert hs[(k,f)]==(len(v),hraw[f]),(k,f,'hash')
  chunks=cs[(k,f)];tot={a for a,b in chunks.values()};assert len(tot)==1 and sorted(chunks)==list(range(1,next(iter(tot))+1))
  assert gzip.decompress(base64.b64decode(''.join(chunks[i][1]for i in sorted(chunks))))==v,(k,f,'marker bytes')
 seen=set()
 for line in raw['checked.sha256'].decode().splitlines():
  h,f=line.split(None,1);f=f.strip();assert f not in seen and h==hraw[f];seen.add(f)
 assert seen==rawnames-{'checked.sha256'}
 v=json.loads(raw['verdict.json']);lint=json.loads(raw['tests/lint.json']);anc=json.loads(raw['tests/ancestors.json']);lin=json.loads(raw['tests/lineage.json'])
 ll=raw['lint.log'].decode();cl=raw['check.log'].decode()
 inp=[hashes[f]for f in x['inputs']];assert x['sha256']==hashes[x['file']]
 assert sha((pkg/x['file']).read_bytes())==x['sha256'],(k,'local source')
 for f,h in zip(x['inputs'],inp):assert sha((pkg/f).read_bytes())==h,(k,f,'local ancestor')
 sourcePin=lin['sha256']==x['sha256'] and lin['rev']==checker and staged.get(k)==[x['sha256']]+inp
 ancestor=anc['ok'] and len(anc['checked'])==len(x['inputs'])+4 and [(m[1],m[2])for m in re.finditer(r'^Proposed ancestor (\S+) ([0-9a-f]{64})$',ll,re.M)]==[(f.rsplit('/',1)[-1],h)for f,h in zip(x['inputs'],inp)]
 field=x['target'].rsplit('.H',1)[1];par=x['target'].rsplit('.H',1)[0];target='OMA.R_'+par.replace('.','_')+'.H'+field
 guard='OMA guard: ok' in v.get('log','')
 axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v.get('log',''));axioms=bool(axes) and all(set(y.strip()for y in z.split(',')if y.strip())<=allow for z in axes)
 checks=dict(targetMatch=v.get('target')==target,fileMatch=v.get('file')==x['file'],hypMatch=len(v.get('hypotheses')or[])==x['subgoals'],guard=guard,axioms=axioms,lint=lint.get('ok'),ancestor=ancestor,sourcePin=sourcePin,clientExit0='Client exit 0' in cl,identifier=raw['tests/identifier'].decode().strip()==pathlib.Path(x['file']).name.removesuffix('.lean'))
 accepted=markers.get(k)=='ACCEPTED' and v.get('verdict')=='accepted' and v.get('ok') and all(checks.values())
 rss=re.search(r'Maximum resident set size \(kbytes\): (\d+)',raw['metrics.txt'].decode())
 return {'key':k,'expected':x,'input_shas':inp,'checks':checks,'accepted':bool(accepted),'marker':markers.get(k),'verdict':v.get('verdict'),'axes':axes,'raw_sha256':hraw,'rssMiB':int(rss[1])/1024 if rss else None,'failure_log_tail':None if accepted else v.get('log','')[-1500:]}
meta=json.loads((root/'ARTIFACTS.json').read_text());results={};totals={}
for tag,s in sources.items():
 p=pathlib.Path('/tmp/q7-tripb-'+tag+'-source/offline/'+tag+'-refined-audit');pkg=p.parent/'pkg'
 assert sha((p/'SHA256SUMS.offline').read_bytes())==s['manifest']
 assert (p/'SHA256SUMS.offline').read_bytes()==(pkg/'SHA256SUMS.offline').read_bytes()
 hashes={f.strip():h for h,f in (l.split(None,1)for l in (p/'SHA256SUMS.offline').read_text().splitlines())}
 for f in ('cases.json','SOURCE-PROVENANCE.json'):assert sha((p/f).read_bytes())==hashes[f] and (p/f).read_bytes()==(pkg/f).read_bytes()
 cases=json.loads((p/'cases.json').read_bytes());pr=json.loads((p/'SOURCE-PROVENANCE.json').read_bytes());assert pr['checker']==checker
 accepted=set();prior_rejected=[]
 # Reconcile earlier already durably published exact raw, not republish.
 for n in range(1,23):
  g='tripb_'+tag+'_'+str(n).zfill(2);rp=p.parent/(g+'-raw.json')
  if not rp.exists():continue
  d=json.loads(rp.read_bytes());assert d['group']==g and d['run_id']==s['run']
  for r in d['rows']:
   k=r['key'];x=cases[k];assert k in pr['groups'][g] and r['expected']['sha256']==x['sha256'] and r['expected']['target']==x['target'] and r['expected']['input_shas']==[hashes[f]for f in x['inputs']]
   if r['accepted']:accepted.add(k)
   else:prior_rejected.append(k)
 oldaccepted=set(accepted);gs={};new=[]
 for a in sorted((a for a in meta if a['tag']==tag),key=lambda a:a['num']):
  assert a['run']==s['run'];g='tripb_'+tag+'_'+str(a['num']).zfill(2);f=root/a['name'];assert f.stat().st_size==a['bytes'] and sha(f.read_bytes())==a['digest'].split(':')[1]
  with zipfile.ZipFile(f)as z:
   assert z.testzip()is None and len(z.namelist())==len(set(z.namelist()))
   logs=[n for n in z.namelist() if n.endswith('-offline.log')];assert len(logs)==1
   log=z.read(logs[0]).decode();hs,cs,markers,staged=scan_log(log);raw=collections.defaultdict(dict)
   for n in z.namelist():
    if '/results/' not in n or n.endswith('/'):continue
    k,name=n.split('/results/',1)[1].split('/',1);assert k in pr['groups'][g] and name in rawnames and name not in raw[k]
    raw[k][name]=z.read(n)
   assert set(markers)<=set(pr['groups'][g]) and set(staged)<=set(pr['groups'][g])
   rows=[]
   for k in pr['groups'][g]:
    if k not in markers or k not in raw:
     rows.append({'key':k,'accepted':False,'state':'no complete checker marker','raw_files':sorted(raw.get(k,{}))});continue
    rows.append(verify_row(k,cases[k],raw[k],hs,cs,markers,staged,hashes,pkg))
  for row in rows:
   if row['accepted']:
    assert row['key'] not in accepted;accepted.add(row['key']);new.append(row['key'])
  gs[g]={'artifact':a,'rows':rows,'accepted':sum(x['accepted']for x in rows),'expected':len(pr['groups'][g])}
  print(tag,g,'accepted',gs[g]['accepted'],'of',gs[g]['expected'],'remaining',[r['key'] for r in rows if not r['accepted']],flush=True)
 bytarget={x['target']:k for k,x in cases.items()};assert len(bytarget)==len(cases)
 # Tree is given by effective source targets: only complete nodes/children count.
 childmap={}
 for k,x in cases.items():
  t=x['target'];rfile=pathlib.Path(x['file']).name.removesuffix('.lean')
  ch=[rfile+'.H'+str(i)for i in range(1,x['subgoals']+1)]
  assert all(c in bytarget or c in pr['prior'] for c in ch),(k,ch)
  childmap[k]=[bytarget.get(c,'PRIOR:'+c)for c in ch]
 from functools import lru_cache
 @lru_cache(None)
 def closed(k):return k in accepted and all(closed(c)for c in childmap[k])
 @lru_cache(None)
 def descendants(k):return frozenset([k]).union(*(descendants(c)for c in childmap.get(k,[])))
 roots=[k for k in cases if not any(k in ch for ch in childmap.values())]
 largest=[{'key':k,'target':cases[k]['target'],'nodes':len(descendants(k))}for k in cases if closed(k) and childmap[k] and not any(closed(pk) and k in pc for pk,pc in childmap.items())]
 largest.sort(key=lambda x:x['nodes'],reverse=True)
 totals[tag]={'source_ref':source_ref,'workflow_head':s['head'],'run':s['run'],'source_manifest_sha256':s['manifest'],'old_accepted_1_22':len(oldaccepted),'prior_rejected':prior_rejected,'new_accepted':len(new),'total_accepted':len(accepted),'effective_total':len(cases),'roots':roots,'closed_roots':[k for k in roots if closed(k)],'largest_closed_subtrees':largest,'no_receipt_or_rejected':[k for k in cases if k not in accepted]}
 results[tag]={'groups':gs,'accepted_keys':sorted(accepted),'prior_accepted_keys':sorted(oldaccepted),'new_accepted_keys':sorted(new),'totals':totals[tag]}
(root/'EXACT-RECEIPT-AUDIT.json').write_text(json.dumps(results,indent=2)+'\n')
(root/'ACTUAL-CLOSURE-SUMMARY.json').write_text(json.dumps(totals,indent=2)+'\n')
print('TOTALS',json.dumps({k:{q:v for q,v in t.items()if q not in ('largest_closed_subtrees','no_receipt_or_rejected')}for k,t in totals.items()}))
print('LARGEST CLOSED',json.dumps({k:[{**x,'target':x['target'].split(totals[k]['roots'][0])[0] if False else x['target'][-60:]}for x in v['largest_closed_subtrees'][:10]]for k,v in totals.items()}))
