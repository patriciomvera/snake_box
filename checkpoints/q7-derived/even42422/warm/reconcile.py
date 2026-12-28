from pathlib import Path
import base64,gzip
here=Path(__file__).resolve().parent
exec((here.parent/'assemble.py').read_text().split('print(json.dumps(dict(original=')[0])
trees={'0':[k for k in nodes if source[k]=='0']};ev={}
def valid(k,b):
 a=json.loads(b);v=nodes[k]
 match=re.search(re.escape("'"+a['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',a['log'])
 if not match or set(re.split(r',\s*',match[1].strip()))-{'propext','Classical.choice','Quot.sound'}:return False
 if a.get('target')!='OMA.R_'+v['target'][:-3].replace('.','_')+v['target'][-3:]:return False
 if len(a.get('hypotheses') or [])!=v['subgoals']:return False
 return a.get('ok') and a.get('file')==v['file'] and a.get('verdict')=='accepted' and not a.get('errors') and 'OMA guard: ok' in a.get('log','') and 'sorryAx' not in a['log'] and 'axioms within' in a.get('reason','')
def expected(k):
 v=nodes[k];return {f:files[f] for f in [v['file']]+v['inputs']}
ix=idx(src,'q7-derived/delivery17')
unmatched=[]
for k in trees['0']:
 p=prefix+k
 if p+'.verdict.json' not in ix:continue
 b=read(ix[p+'.verdict.json']);r=json.loads(read(ix[p+'.receipt.json']))
 if sha(b)==r['verdict_sha256'] and r['paths']==expected(k) and valid(k,b):ev[k]='registered'
 else:unmatched.append(k)
ref='30104b929e95669e57ca7f3538913b466aa3aa85'
def obj(p):return json.loads(read(subprocess.check_output(['git','rev-parse',ref+':checkpoints/q7-derived/c4-'+p+'.json']).decode().strip()))
def aa(p):return obj('001256-closure-audit/'+p)

assert not unmatched and len(ev)==3273
t=aa('SOURCE-PATHS')
def lineage(k):return [[p,files[p],paths[p]] for p in nodes[k]['inputs']]
def source_match(k,d):
 p=nodes[k]['file']
 assert [d['source'],d['source_sha256'],d['source_blob']]==[p,files[p],paths[p]]
 assert d['target']==nodes[k]['target'] and d['subgoals']==nodes[k]['subgoals']
for g,d in aa('NEW-562').items():
 k=g.removeprefix(prefix);source_match(k,d)
 assert [t[i] for i in d['ancestry']]==lineage(k)
 assert d['official_checker_step']=='success' and d['all_candidate_and_ancestor_blobs_match_pinned_423048a']
 ev.setdefault(k,['job',d['run'],d['job']])
for tag in ['FOLLOWUP-1-actual-verdict','FOLLOWUP-2-actual-verdicts']:
 z=aa(tag)
 for j in z.get('jobs',[z]):
  k=j['group'].removeprefix(prefix);d=j['exact'];source_match(k,d)
  assert d['exact_ancestor_paths']==lineage(k) and valid(k,json.dumps(j['receipt']))
  ev.setdefault(k,['followup',z['run'],j['job']])
for k in ['424221233414','42422143313']:
 p='001256-native-checks/'+prefix+k+'/'
 d=obj(p+'input-manifest')
 assert d['checker_commit']==pin and d['source']==nodes[k]['file'] and d['source_sha256']==nodes[k]['sha256']
 assert d['ancestors']==[dict(source=f,sha256=h) for f,h,_ in lineage(k)]
 assert valid(k,json.dumps(obj(p+'verdict-final')))
 ev.setdefault(k,'native')
a=obj('112256-closure-audit/AUDIT')
for j in a['newly_checked']:
 k=j['g'].removeprefix(prefix);v=nodes[k];p=v['file'];tab=a['source_ancestor_table']
 assert j['conclusion']==j['step']=='success' and j['status']=='completed'
 assert j['source_sha256']==v['sha256'] and j['ref']==a['checked_revision']
 assert tab[j['source_path_index']]==[p,paths[p]] and [tab[i] for i in j['ordered_ancestor_indexes']]==[[f,b] for f,h,b in lineage(k)]
 ev.setdefault(k,['job',a['run'],j['id']])
assert set(trees['0'])==ev.keys()
for job,pairs,_ in json.loads((here/'emergency.json').read_text()):
 for g,s in pairs:
  k=g.removeprefix(prefix);b=gzip.decompress(base64.b64decode(s))
  assert source[k]=='emergency' and valid(k,b) and k not in ev
  ev[k]=['emergency',52062104402,job,sha(b)]
print(collections.Counter(v if isinstance(v,str) else v[0] for v in ev.values()),file=sys.stderr)

assert src=='5ebcbcf387547f64d9e92dc2ada2778443b5b7b8'
index=(here.parent/'index.json').read_bytes()
digest=sha(index)
assert digest=='4186dc5abfe3a07119cd78479b0b3ae9826fd37415f88fe7fd3c5c53f592b450'
assert json.loads(index)['nodes']=={k:[source[k],v['sha256'],chain[k],v['subgoals']] for k,v in nodes.items()}
assert packs['emergency']['tree']=='3d5caac8dad21c2e032af909942204c6773dc4e9'
assert sha((here/'run.sh').read_bytes())=='816c7465acb6b62fdf46c0d25b4367d9bb717f5004cb475e9ac57cac17632a3e'
plan=json.loads((here/'plan.json').read_bytes())
jobs={'42422312':161354087011,'42422313':161354086855,'42422314':161354086961,'4242234':161354086607}
assert jobs.keys()==plan.keys()
schedule={}
for r,groups in plan.items():
 assert groups==[prefix+k for k in sorted(nodes) if k.startswith(r)]
 for g in groups:
  k=g.removeprefix(prefix)
  assert k not in schedule and k not in ev
  schedule[k]=jobs[r]
assert len(schedule)==71
resume=dict(workflow='8a736b3be37ccfe39c543576eb209d48287b88c5',run=52190714157,job=161389519265,keys=plan['42422313'][4:])
assert sha((here/'resume.sh').read_bytes())=='e124056f8b58b6310d11ff3a7332b5aca719ae8b399dcadbb0cef6d053a11254'
final=dict(run=52204401816,job=161433438304,workflow='207eb67418bc2eb0ceb50afda2519a3209504da9',runner_pin='6bead1b241bac0b5e5936fa98436f4cfa7cb95a8',replacements={})
assert sha((here/'final-four.sh').read_bytes())=='dbdecc07d452314c3a727bdf40c20c7fb6b3ce1796c804cb1b51fe7a089e91fb'
for r,job in [*jobs.items(),('42422313',resume['job']),('4242231',final['job'])]:
 if job==final['job']:
  snapshot=json.loads((here/'parent-4242231.json').read_bytes())
  assert sha((here/'parent-4242231.json').read_bytes())=='740edcdd455d76b708b683adf4fd877030812193f8234c5562f7a6da61d6ecc8'
  assert set(snapshot['remaining'])=={k for k in nodes if k.startswith(r) and k not in ev}
  for k,u in snapshot['remaining'].items():
   assert nodes[k]['sha256']==u['previous_source'] and not nodes[k]['subgoals']
   h=sha((here/(k+'.lean')).read_bytes())
   assert h==u['replacement'] and sha(bytes.fromhex(chain[k[:-1]]+h))==u['replacement_chain']
   final['replacements'][k]=dict(source_sha256=h,ordered_chain_sha256=u['replacement_chain'])
   nodes[k]['sha256']=h;schedule[k]=job
  plan[r]=[prefix+k for k in final['replacements']]
 retry=job==resume['job']
 if retry:
  assert resume['keys']==[g for g in plan[r] if g.removeprefix(prefix) not in ev]
  k='42422313112'
  assert resume['keys'][0]==prefix+k and not nodes[k]['subgoals']
  h=sha((here/(k+'.lean')).read_bytes())
  assert h=='b13509b1505ad90026e09133edb6422193153769f3c6e80fb124d4e86def01ac'
  resume['replacement']=dict(key=k,base=nodes[k]['sha256'],source_sha256=h,ordered_chain_sha256=sha(bytes.fromhex(chain[k[:-1]]+h)))
  nodes[k]['sha256']=h
  for g in resume['keys']:schedule[g.removeprefix(prefix)]=job
 path=here/(str(job)+'.json')
 if not path.exists():continue
 records=json.loads(path.read_bytes())
 assert set(records)==set(resume['keys'] if retry else plan[r])
 for g,d in records.items():
  k=g.removeprefix(prefix);v=nodes[k]
  assert d['lineage']==[v['sha256']]+[files[p] for p in v['inputs']]
  b={}
  for f,(n,h,chunks,count) in d['f'].items():
   assert len(chunks)==count
   b[f]=gzip.decompress(base64.b64decode(''.join(chunks),validate=True))
   assert len(b[f])==n and sha(b[f])==h
  if d.get('status')!='ACCEPTED':continue
  assert len(b)==8 and sums(b['checked.sha256'])=={p:sha(z) for p,z in b.items() if p!='checked.sha256'}
  assert valid(k,b['verdict.json']),k
  verdict=json.loads(b['verdict.json']);lint=json.loads(b['tests/lint.json'])
  assert lint['ok'] and all(verdict.get(f)==lint.get(f) for f in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
  ancestors=json.loads(b['tests/ancestors.json'])
  assert ancestors['ok'] and len(ancestors['checked'])==4+len(v['inputs'])
  lineage_data=json.loads(b['tests/lineage.json'])
  assert lineage_data['rev']==pin and lineage_data['sha256']==v['sha256']
  assert b['tests/identifier'].decode().strip()==Path(v['file']).stem
  assert b'Client exit 0' in b['check.log']
  assert k not in ev and schedule[k]==job
  ev[k]=['warm',final['run'] if job==final['job'] else resume['run'] if retry else 52179742838,job,sha(b['verdict.json']),sha(b['checked.sha256'])]

def children(k):
 return [('' if k=='0' else k)+str(j+1) for j in range(nodes[k]['subgoals'])]
summary={}
def walk_accepted(k):
 kids=[walk_accepted(c) for c in children(k)]
 n=1+sum(c[0] for c in kids)
 a=int(k in ev)+sum(c[1] for c in kids)
 if k.startswith('4242231') or k in jobs or len(k)<=7 or k in ('42422311','42422441','42422442','42422443','42422444'):summary[k]=dict(nodes=n,accepted=a,closed=n==a)
 return n,a
n,a=walk_accepted('0')
assert n==len(nodes) and a==len(ev)
def frontier(k):
 if k not in ev:return [k]
 return [g for c in children(k) for g in frontier(c)]
print(json.dumps(dict(original='C4.H2.H1',graph_sha256=digest,source_pin=src,checker=pin,supplement=ref,emergency_pin='04dd3487b7604677197bdd980a3e6db960f1a68a',run=52179742838,workflow='1ac95ec5af6f1edd0c61108ffa5f2f71abc0e1a2',jobs=jobs,resume=resume,summary=summary,final=final,unresolved_frontier=frontier('0'),evidence=ev),sort_keys=True,separators=(',',':')))

