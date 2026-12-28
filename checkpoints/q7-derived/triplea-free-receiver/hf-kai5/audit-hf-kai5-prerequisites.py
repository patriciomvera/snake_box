#!/usr/bin/env python3
import json,hashlib,re,urllib.request,concurrent.futures
from pathlib import Path
P=json.load(open('activation-plan.json'));M=json.load(open('manifest.json'));R=P['root'];LOCAL=set(json.load(open('h4-current-local.json')));ref='81b103cf0ade79f0d16acca9b7859cc25f79089d';base='checkpoints/juanito-c5-c7/c7/tripleA/'
sha=lambda b:hashlib.sha256(b).hexdigest()
def get(ref,path):return urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+path,timeout=90).read()
def sums(s):return {f:h for h,f in [l.split(maxsplit=1) for l in s.decode().splitlines()]}
red=sums(get(ref,base+'accepted_reductions/SHA256SUMS'));leaf=sums(get(ref,base+'accepted_leaves/SHA256SUMS'))
def audit(kind,tid,hash_expected=None):
 cat=red if kind=='reduction' else leaf;root=base+('accepted_reductions/' if kind=='reduction' else 'accepted_leaves/');f=tid+'/'+tid+'.lean';v=tid+'/verdict.json';assert f in cat and v in cat,(kind,tid);src=get(ref,root+f);ver=get(ref,root+v);assert sha(src)==cat[f] and sha(ver)==cat[v];assert not hash_expected or sha(src)==hash_expected; j=json.loads(ver);assert j['ok'] and j['verdict']=='accepted' and j['problem']==tid and 'OMA guard: ok' in j['log'];match=re.search(re.escape("'"+j['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',j['log']);assert match;axes=[x.strip() for x in match[1].split(',')if x.strip()];assert set(axes)<={'propext','Classical.choice','Quot.sound'};return {'kind':kind,'id':tid,'source_sha256':sha(src),'verdict_sha256':sha(ver),'axioms':axes,'hypotheses':j.get('hypotheses',[]),'receipt_ref':ref,'verdict_path':root+v,'import':src.decode().splitlines()[0]}
# Complete original groups H2/3/4, exact existing prerequisites only; no execution or credit for pending leaves.
tasks=[];groups={};all_leaf=set(M['leaves'])|LOCAL
for i,suffix in [('0005','.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2'),('0178','.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3'),('0118','.R1.H2.R1.H2.R1.H4')]:
 prefix=R+suffix;leaves=sorted(t for t in all_leaf if t.startswith(prefix+'.R1.'));groups[str(i)]={'target':prefix,'leaves':leaves};red_ids=set()
 for t in leaves:
  q=t
  while q!=prefix:
   par=q.rsplit('.R1.H',1)[0];red_ids.add(par+'.R1');q=par
  if t in LOCAL and (t+'/verdict.json') in leaf:tasks.append(('proof',t,M['leaves'].get(t,{}).get('sha256')))
 for tid in sorted(red_ids):
  p=P['pins']['reductions/'+tid+'.lean'];tasks.append(('reduction',tid,p['sha256']))
with concurrent.futures.ThreadPoolExecutor(6)as e:out=list(e.map(lambda x:audit(*x),tasks))
for o in out:print(o['kind'],o['id'],o['verdict_sha256'],flush=True)
cloud={}
for d in list(Path('.').glob('receipt-shard*'))+list(Path('.').glob('receipt-layer*'))+list(Path('.').glob('layer3*final-receipts')):
 for f in d.glob('*.json'):
  x=json.load(open(f));cloud[x['target']]={'key':f.stem,'source_sha256':x['sha256'],'receipt_sha256':x['receipt_sha256'],'job':x['job']}
for g in groups.values():
 g['cloud_sibling_receipts']={t:cloud[t]for t in g['leaves'] if t in cloud};g['local_sibling_receipts']=[o for o in out if o['kind']=='proof'and o['id']in g['leaves']];g['parent_reduction_receipts']=[o for o in out if o['kind']=='reduction'and o['id'].startswith(g['target'])];g['conditional_missing']=[t for t in g['leaves']if t not in cloud and not any(o['id']==t and o['kind']=='proof' for o in out)]
Path('hf-kai5-prerequisites.json').write_text(json.dumps({'schema':'q7-triplea-nearest-sole-prerequisites-v1','groups':groups,'status':'Pending exact Kai5 sole gate parents0005,0178,0118; 0154/0226 only internal leaf pending larger siblings; existing exact ancestor/local/cloud evidence only'},indent=2)+'\n')
