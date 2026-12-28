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
r=R+'.R1.H1';targets=[r+'.R1',r+'.R1.H1.R1'];red_out=[audit('reduction',t,P['pins']['reductions/'+t+'.lean']['sha256'])for t in targets]
l=audit('proof',r+'.R1.H1.R1.H1')
f=Path('receipt-shard01/tripa_0055.json');x=json.load(open(f));assert x['target']==r+'.R1.H3' and x['sha256']==M['leaves'][x['target']]['sha256']
out={'schema':'q7-triplea-H1-root-prerequisites-v1','root':r,'parent_reductions':red_out,'local_terminal':l,'cloud_terminal':{'key':'tripa_0055','target':x['target'],'source_sha256':x['sha256'],'receipt_sha256':x['receipt_sha256'],'job':x['job']},'closed_child_seals':{'H1.H1.H2':'7d4d6576856acb9ffb24fee5da2f3e4bf89e3a7e','H1.H1.H3':'1a1ac1c32da0811b8a6af599bdaf0c37b570864c','H1.H2':'91401d31da207c60f3693d5f472d795f0d1c49eb','H1.H4':'6c7e1a8a144090f979954770dbdf4b5ed1b3006d'},'remaining':'H1.H1.H4 (0036/0042 running,0044 Juanito exclusive after0101)'}
Path('whole-H1-root-prerequisites.json').write_text(json.dumps(out,indent=2)+'\n');print('H1 prerequisites',len(red_out),l['id'],x['target'])
