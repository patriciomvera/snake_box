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
targets=[R+'.R1',R+'.R1.H3.R1'];out=[audit('reduction',t,P['pins']['reductions/'+t+'.lean']['sha256'])for t in targets]
assert all(len(x['hypotheses'])==4 for x in out)
root={'schema':'q7-triplea-top-root-prerequisites-v1','root':R,'top_reduction':out[0],'H3_reduction':out[1],'exact_expected_major_children':[R+'.R1.H'+str(i)for i in range(1,5)],'expected_original_internal_leaves':[61,72,103,28],'fixed40_credit':0,'status':'Both top reductions accepted, exact H1 H2 H4 complete; H3 final child groups pending actual closure'}
Path('whole-TripleA-top-prerequisites.json').write_text(json.dumps(root,indent=2)+'\n');print('top and H3 genuine outer reductions independently exact verified',[(x['id'],x['verdict_sha256'])for x in out])
