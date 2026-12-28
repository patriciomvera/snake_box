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
r=R+'.R1.H2';targets=[r+'.R1',r+'.R1.H1.R1',r+'.R1.H2.R1'];red_out=[audit('reduction',t,P['pins']['reductions/'+t+'.lean']['sha256'])for t in targets]
import gzip,base64
terms=[]
for key,f in [('tripa_0084','receipt-shard18/tripa_0084.json'),('tripa_0129','receipt-shard07/tripa_0129.json')]:
 x=json.load(open(f));c=P['cases'][key];assert x['target']==c['target'] and x['sha256']==c['sha256'];raw={f:gzip.decompress(base64.b64decode(v))for f,v in x['files'].items()};assert sha(raw['checked.sha256'])==x['receipt_sha256'];assert all(sha(raw[f])==h for h,f in [y.split()for y in raw['checked.sha256'].decode().splitlines()]);v=json.loads(raw['verdict.json']);assert v['ok']and v['verdict']=='accepted'and 'OMA guard: ok'in v['log'];assert set(x['axioms'])<={'propext','Classical.choice','Quot.sound'};terms.append({'key':key,'target':x['target'],'source_sha256':x['sha256'],'receipt_sha256':x['receipt_sha256'],'job':x['job']})
out={'schema':'q7-triplea-H2-root-prerequisites-v1','root':r,'parent_reductions':red_out,'direct_terminal_receipts':terms,'closed_child_seals':{'H2.H1.H1':'16f4da92487175d52e60fadd2d47a5989a7b1ce4','H2.H2.H1':'c2d247686f136d824494057f3d09303aa8da512d','H2.H2.H4':'aa570817cb2bc7ac7546f7a2ed1a5317a4f95de9','H2.H3':'cff603f25c34c7e00ec31352e8fc941d68922147'},'pending_children':['H2.H1.H2 (active0070/71/73/76)','H2.H1.H3 (0083 offered)','H2.H2.H2 (0099 offered,0110 Juanito,0101+0108 already sealed)','H2.H2.H3 (0116 offered)']}
Path('whole-H2-root-prerequisites.json').write_text(json.dumps(out,indent=2)+'\n');print('H2 prerequisites',len(red_out),len(terms))
