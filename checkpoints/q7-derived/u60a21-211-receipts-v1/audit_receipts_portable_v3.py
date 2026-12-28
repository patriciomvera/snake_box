import argparse,pathlib,json,re,hashlib,gzip,base64,collections,sys
D=pathlib.Path(__file__).parent
P=argparse.ArgumentParser();P.add_argument('run',type=int);P.add_argument('job',type=int);P.add_argument('worker');P.add_argument('kind',choices=['light','heavy','212','bridge']);P.add_argument('conclusion');P.add_argument('--plan',type=pathlib.Path,required=True);P.add_argument('--manifest',type=pathlib.Path,required=True);P.add_argument('--directory',type=pathlib.Path,required=True);a=P.parse_args()
pf,mf=a.plan,a.manifest
p=json.loads(pf.read_text());m=json.loads(mf.read_text());assert hashlib.sha256(mf.read_bytes()).hexdigest()==p['manifest_sha256'] and m['checker']==p['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
w=a.directory;records=[json.loads(s)for s in (w/'log-records.jsonl').read_text().splitlines()]
nodes={x['target']:x for x in m['candidates']};keys=p['keys'] if a.kind=='bridge' else p['keys'][a.worker];targets=p['ready_targets'] if a.kind=='bridge' else p['targets'][a.worker]
expected=dict(zip(keys,targets));assert len(expected)==len(keys)==len(targets)
h={};chunks=collections.defaultdict(dict);n={}
for s in records:
 z=re.search(r'Q7_U60_HASH (\S+) (\S+) (\d+) ([0-9a-f]{64})',s)
 if z:
  k,f,size,sha=z.groups();assert k in expected and (k,f) not in h;h[k,f]=(int(size),sha)
 z=re.search(r'Q7_U60_RECEIPT (\S+) (\S+) (\d+) (\d+) (\S+)',s)
 if z:
  k,f,i,j,b=z.groups();assert k in expected and int(i) not in chunks[k,f];chunks[k,f][int(i)]=b;n[k,f]=int(j)
assert set(h)==set(chunks)
raw={}
for (k,f),(size,sha)in h.items():
 assert f in ('checked.sha256','verdict.json','check.log','lint.log','metrics.txt','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json')
 z=chunks[k,f];assert set(z)==set(range(1,n[k,f]+1));b=gzip.decompress(base64.b64decode(''.join(z[i]for i in sorted(z))));assert len(b)==size and hashlib.sha256(b).hexdigest()==sha;raw[k,f]=b
results=[];accepted=set();verified_keys=set()
for k,t in expected.items():
 x=nodes[t];r=dict(key=k,target=t,path=x['path'],source_sha256=x['sha256'],ordered_ancestry=x['ordered_ancestry'],steps=x.get('steps',0),raw_status='missing',accepted=False)
 got=[re.search(r'Q7_LINEAGE '+re.escape(k)+r' ([0-9a-f ]+)',s)for s in records];got=[z[1].strip().split()for z in got if z]
 r['ordered_lineage_match']=len(got)==1 and got[0]==[x['sha256']]+[a['sha256']for a in x['ordered_ancestry']]
 if (k,'verdict.json') not in raw:r['blocker']='no verdict';results.append(r);continue
 v=json.loads(raw[k,'verdict.json']);r['raw_status']=v.get('verdict')
 try:
  assert r['ordered_lineage_match']
  l=json.loads(raw[k,'tests/lint.json']);lin=json.loads(raw[k,'tests/lineage.json']);anc=json.loads(raw[k,'tests/ancestors.json'])
  assert lin['rev']==m['checker'] and lin['sha256']==x['sha256'] and not lin['present']
  want=['OMAReductions/R_'+a['path'].split('/')[-1][:-5].replace('.','_')+'.lean'for a in x['ordered_ancestry']]
  assert anc['ok'] and not anc['errors'] and anc['checked']==want[::-1]
  assert v['ok'] and v['verdict']=='accepted' and l['ok'] and not v['errors'] and v['file']==x['path']
  assert all(v.get(s)==l.get(s)for s in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
  ax=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log']);assert ax and 'OMA guard: ok'in v['log'];axes=[s.strip()for s in ax[1].split(',')if s.strip()];assert set(axes)<={'propext','Classical.choice','Quot.sound'}
  for row in raw[k,'checked.sha256'].decode().splitlines():sha,f=row.split('  ');assert hashlib.sha256(raw[k,f]).hexdigest()==sha
  assert any(re.search(r'Q7_U60_ACCEPTED '+re.escape(k)+r'(?:\s|$)',s)for s in records)
  if a.kind=='bridge' and 'dependencies' in p:
   assert set(p['dependencies'][k])<=verified_keys
   assert any(re.search(r'Q7_POSTORDER_EXACT_ACCEPTED '+re.escape(k)+r'(?:\s|$)',s) for s in records)
  r.update(accepted=True,guard='ok',axioms=axes);accepted.add(t);verified_keys.add(k)
  metrics=raw[k,'metrics.txt'].decode();rss=re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)',metrics);r['rss_kib']=int(rss[1])if rss else None
 except (AssertionError,KeyError,ValueError)as e:r['blocker']=str(e)or 'guard/axiom/lineage/verdict receipt condition not satisfied'
 results.append(r)
def dfs(k):
 a,b=nodes.get(k),nodes.get(k+'.R1');assert bool(a)^bool(b)
 return [a['target']]if a else [b['target']]+dfs(k+'.R1.H1')+dfs(k+'.R1.H2')
prior=set(p['accepted']) if a.kind=='bridge' else set()
roots=[t.rsplit('.R',1)[0]for t in p['ready_targets']] if a.kind=='bridge' else p['group_roots'][a.worker]
gr=[dict(root=k,targets=dfs(k),closed=set(dfs(k))<=accepted|prior)for k in roots]
audit=dict(run_id=a.run,job_id=a.job,worker=a.worker,kind=a.kind,job_conclusion=a.conclusion,checker=m['checker'],manifest_sha256=p['manifest_sha256'],results=results,raw_files=len(raw),groups=gr,closed_complete_groups=sum(z['closed']for z in gr))
b=(json.dumps(audit,indent=2)+'\n').encode();(w/'AUDIT.json').write_bytes(b)
receipt=dict(audit_sha256=hashlib.sha256(b).hexdigest(),raw={k+'/'+f:dict(bytes=len(v),sha256=hashlib.sha256(v).hexdigest(),base64=base64.b64encode(v).decode())for (k,f),v in raw.items()})
packed=gzip.compress(json.dumps(receipt,separators=(',',':')).encode(),mtime=0);(w/'raw-receipts.json.gz.b64').write_bytes(base64.b64encode(packed)+b'\n')
print(json.dumps(dict(accepted=len(accepted),expected=len(expected),groups=f"{sum(z['closed']for z in gr)}/{len(gr)}",raw=len(raw),audit_sha256=hashlib.sha256(b).hexdigest(),archive_sha256=hashlib.sha256(packed).hexdigest(),archive_bytes=len(packed),faults=[z['key']for z in results if not z['accepted']])))
