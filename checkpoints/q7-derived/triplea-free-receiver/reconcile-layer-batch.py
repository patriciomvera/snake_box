#!/usr/bin/env python3
"""Verify exact accepted TripleA receipts emitted by the pinned free warm runner."""
import sys,re,json,hashlib,gzip,base64,pathlib
P=pathlib.Path(sys.argv[1]); plan=json.loads(P.read_bytes()); log=pathlib.Path(sys.argv[2]).read_text(); shard=sys.argv[3]; job=int(sys.argv[4]); out=pathlib.Path(sys.argv[5]);out.mkdir(exist_ok=True,parents=True)
assert hashlib.sha256(P.read_bytes()).hexdigest()=="fee9755d9ed4d78282f132718e241bf9b0d7383187aac42703cf2d7db6f4e857"
M={'schema': 'q7-triplea-layer-batch-v1', 'source_plan_sha256': 'fee9755d9ed4d78282f132718e241bf9b0d7383187aac42703cf2d7db6f4e857', 'pilot_receipt_commit': '38f4f53c04925afffbe6132e11acb202b5201c17', 'shards': {'layer_0': ['tripa_0023', 'tripa_0102', 'tripa_0020', 'tripa_0182', 'tripa_0009', 'tripa_0108'], 'layer_1': ['tripa_0019', 'tripa_0006', 'tripa_0190', 'tripa_0148', 'tripa_0135']}, 'cases': {'tripa_0006': {'original_sha256': 'a81b36beb07c6fa6bacbbfd0b62e72959ad1ab5845bd629b0d7f830dd43c16d4', 'corrected_sha256': 'e1bbcc06353108f90a55986a5079ae520fd8760064c9067af0a23ff216865daa', 'bytes': 321862, 'rewrites': 12}, 'tripa_0009': {'original_sha256': 'd228a5080dbbb85dbdf6751de4038bd6b69109710c18d400e12cc69eecfbc81d', 'corrected_sha256': 'c566408699026e461f41b8bc2773a1d83e8b6062092693e8207b4b0617fb085f', 'bytes': 354111, 'rewrites': 9}, 'tripa_0019': {'original_sha256': 'fa3813cff4ce300d7fddd69f305bb055acbca0d8698a1c714e072aa1bf9e24b0', 'corrected_sha256': '195db58441fb9b8503f3fc4a2f88e9579966f12bc689c070f1a6e337fa7396fa', 'bytes': 281490, 'rewrites': 9}, 'tripa_0020': {'original_sha256': '4b95f5c15be6ef37e59655eb32b9f51557a9aabd436dab3c40fd2b68efb471d8', 'corrected_sha256': '71e4dff82e8cf97e2eef6d4b0b08c22d2c1b718d67811aad01e2eae7b5c3a3d1', 'bytes': 316417, 'rewrites': 8}, 'tripa_0023': {'original_sha256': '7a930a47d3c64d93b2deb8d11fb91257dd515cd2cb7979289e7a894aab6e07be', 'corrected_sha256': '02da7f79360f2cb0d38d02e510295023de39ccdf6fad377aa49af067a9ac4d52', 'bytes': 282805, 'rewrites': 9}, 'tripa_0102': {'original_sha256': 'ca7a888e2de2da9df40349b832b89ebdeb55b9ce58401d3d405e1876903706e4', 'corrected_sha256': '13c6ccbbf3d320563e51c099cb4494a66253001d273a252220f2dab044135bad', 'bytes': 283927, 'rewrites': 8}, 'tripa_0108': {'original_sha256': 'ff04dc60d96b946ff5727bb6889aac666e29a71e85cee62b95467b2e56bd8bfc', 'corrected_sha256': '462117850715ab307441bd226473bffa36e4b78a0f92938c075dc108ceeaed11', 'bytes': 399107, 'rewrites': 9}, 'tripa_0135': {'original_sha256': '15cf68c7fc3fda9b18d021ea303606a4d1c1163342f03f24a5e3bb97b361bc53', 'corrected_sha256': '47c41ba2fa33b12845ba71e3565d9fca5eb6143fd7c9c0329566872df2911c0f', 'bytes': 371535, 'rewrites': 8}, 'tripa_0148': {'original_sha256': '5452221cf687ce5df0a6d74d651d791b9af0516bce8d79c1b9ad2ca620395c51', 'corrected_sha256': 'dd61d926be152f361318c993f0948a9453d920f2e47ef7d2069ca2a0a05054d7', 'bytes': 368433, 'rewrites': 8}, 'tripa_0182': {'original_sha256': 'addc25197a914fbdd7a4e0a252028ea301c8ef86e4895385e4874c2268078358', 'corrected_sha256': 'b4da08906bab0969af53072f56e7ccac84612c419594416e70a1117103ad4980', 'bytes': 333162, 'rewrites': 9}, 'tripa_0190': {'original_sha256': '184ccea96d444c26a22bb3719b3c31023e4f445b806e3efdc4c1b11f23a4a490', 'corrected_sha256': '88eb2fa9bf9ffe74e3ed7bc0342d648a8fb98ab587f25ae6dfbde565dc13d576', 'bytes': 342628, 'rewrites': 8}}, 'steps': {'layer_0': 161727, 'layer_1': 143030}};keys=set(M['shards'][shard]);assert len(keys)==len(M['shards'][shard]);
for key in keys:assert plan['cases'][key]['sha256']==M['cases'][key]['original_sha256'];plan['cases'][key]['sha256']=M['cases'][key]['corrected_sha256']
files=['checked.sha256','verdict.json','check.log','lint.log','metrics.txt','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']
hashes={}; chunks={}; lineage={}; accepted=set(); rejected={}
def sha(b):return hashlib.sha256(b).hexdigest()
for line in log.splitlines():
 m=re.search(r'Q7_A_(HASH|RECEIPT|LINEAGE|ACCEPTED|UNVERIFIED) (tripa_\d+)\b(.*)',line)
 if not m:continue
 kind,k,rest=m.groups();assert k in keys,(kind,k)
 args=rest.split()
 if kind=='HASH':
  f,n,h=args; assert f in files; x=(int(n),h); assert hashes.get((k,f),x)==x;hashes[k,f]=x
 elif kind=='RECEIPT':
  f,i,n,c=args;assert f in files; x=(int(n),c); assert chunks.get((k,f,int(i)),x)==x;chunks[k,f,int(i)]=x
 elif kind=='LINEAGE':
  assert lineage.get(k,args)==args;lineage[k]=args
 elif kind=='ACCEPTED':accepted.add(k)
 else: rejected[k]=rest
summary={}
for k in sorted(accepted):
 c=plan['cases'][k]; pins=plan['pins']
 assert k not in rejected
 assert lineage[k]==[c['sha256']]+[pins[f]['sha256'] for f in c['inputs']]
 raw={}
 for f in files:
  n,h=hashes[k,f]; N=chunks[k,f,1][0]; codes=[]
  for i in range(1,N+1):
   cnt,s=chunks[k,f,i];assert cnt==N;codes.append(s)
  b=gzip.decompress(base64.b64decode(''.join(codes),validate=True));assert len(b)==n and sha(b)==h,(k,f)
  raw[f]=b
 checks=dict((f,h) for h,f in (r.split() for r in raw['checked.sha256'].decode().splitlines()))
 assert set(checks)==set(files)-{'checked.sha256'}
 assert all(sha(raw[f])==h for f,h in checks.items())
 v,t,lin,anc=[json.loads(raw[f]) for f in ['verdict.json','tests/lint.json','tests/lineage.json','tests/ancestors.json']]
 assert v['ok'] and v['verdict']=='accepted' and t['ok']
 assert all(v.get(f)==t.get(f) for f in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
 parent,h=c['target'].rsplit('.H',1)
 assert v['file']==c['file'] and v['theorem']=='OMA.solution' and v['target']=='OMA.R_'+parent.replace('.','_')+'.H'+h and v.get('hypotheses',[])==[] and v['problem']==c['target'] and v['prerequisite']=='reductions/'+parent+'.lean' and v['type']=='step' and v['polarity']=='proof'
 assert raw['tests/identifier'].decode().strip()==c['target']
 assert lin['rev']==plan['checker'] and lin['sha256']==c['sha256'] and not lin['present'] and c['file'] in lin['queried']
 base='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1'
 base_names=[]
 for _ in range(4):
  base_names.append('OMAReductions/R_'+base.replace('.','_')+'.lean')
  base=base.rsplit('.',2)[0]
 assert anc['ok'] and not anc['errors'] and anc['checked']==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean' for f in reversed(c['inputs'])]+base_names
 # The pinned validator includes the candidate source SHA and proposed ancestor hashes independently in lint.log.
 ll=raw['lint.log'].decode()
 actual=re.findall(r'Proposed ancestor ([^\s]+) ([0-9a-f]{64})',ll)
 assert actual==[(pathlib.Path(f).name,pins[f]['sha256']) for f in c['inputs']]
 m=re.search(r"'OMA.solution' depends on axioms:\s*\[([^\]]*)\]",v['log']); assert m and 'OMA guard: ok' in v['log']
 axes=[x.strip() for x in m[1].split(',') if x.strip()];assert set(axes)<={'propext','Classical.choice','Quot.sound'}
 entry={'job':job,'shard':shard,'target':c['target'],'sha256':c['sha256'],'ordered_inputs':[{'file':f,'sha256':pins[f]['sha256']} for f in c['inputs']],'axioms':axes,'receipt_sha256':sha(raw['checked.sha256']),'files':{f:base64.b64encode(gzip.compress(b,mtime=0)).decode() for f,b in raw.items()}}
 (out/(k+'.json')).write_text(json.dumps(entry,separators=(',',':'))+'\n')
 summary[k]={f:entry[f] for f in ['target','sha256','axioms','receipt_sha256']}
print(json.dumps({'job':job,'shard':shard,'accepted':summary,'failed':rejected,'unsettled':sorted(keys-accepted-set(rejected))},indent=2))

