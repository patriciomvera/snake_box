#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--run}";group="${2:?exact selector}";case "$group" in map1|map2|map3|map4) ;; *) exit 64;; esac
test "$#" = 2
case "$mode" in --plan|--run) ;; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "$group" <<'PYPLAN'
import pathlib,json,sys,hashlib,re
p=pathlib.Path(sys.argv[1]);selector=sys.argv[2];J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest();m=J('CORRECTIVE-SCOPE.json');cases=J('CORRECTIVE-LEAF-CASES.json');sel=m['selectors'];assert list(cases)==m['keys']==['sixth_packet07_h1','sixth_packet07_h2'] and m['cases']==cases and sel=={'h1':['sixth_packet07_h1'],'h2':['sixth_packet07_h2']}
ps=J('PARENTS.json');assert len(ps)==13 and ps[-1]['sha256']=='d5b01e8b7e1e753d40585d10b7d0d5f813224a0e1457ee18bcb54b785693a0fe'
for i,x in enumerate(ps):
 b=(p/x['path']).read_bytes();assert sha(b)==x['sha256'] and len(b)<=524288
 if i:assert ('import OMAReductions.R_'+pathlib.Path(ps[i-1]['path']).stem.replace('.','_')+'\n').encode()in b
x=J('FOURTH-U25-TRANSITION-COMPLETE.json');assert sha((p/'FOURTH-U25-TRANSITION-COMPLETE.json').read_bytes())==m['priorFourthSealSHA']=='7e61417d438e36caf2957eff8392e0c27d7b983de443b0da685d61a3f98cea93';assert x['complete'] and x['allNodes']==27 and x['edges']==26 and not x['missing'] and not x['duplicate'] and x['inputCut']==3592 and x['outputCut']==5220 and x['outputRows']==3811 and len(x['rowsExact'])==27 and len({r['target']for r in x['rowsExact']})==27 and all(r['guard'] and r['status'].startswith('ACTUAL accepted') and r['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not set(r['axioms'])-{'propext','Classical.choice','Quot.sound'}for r in x['rowsExact']);assert x['target'].startswith(pathlib.Path(ps[-3]['path']).stem+'.H1')
r=J('ACTUAL-ANCESTOR-PINS.json');assert r['root']['source']==ps[5]['sha256'] and [x['source']for x in r['midpoints'].values()]==[x['sha256']for x in ps[6:11]]
o=J('ACTUAL-OUTER-PINS.json');assert [x['source']for x in o.values()]==[x['sha256']for x in ps[2:5]]
for k,v in [('root',r['root']),*r['midpoints'].items(),*o.items()]:
 vv=J('actual/'+k+'/verdict.json');ll=J('actual/'+k+'/lineage.json');assert vv['ok'] and vv['verdict']=='accepted' and 'OMA guard: ok' in vv['log'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and ll['sha256']==v['source'] and sha((p/'actual'/k/'verdict.json').read_bytes())==v['verdictSHA'] and not set(z.strip()for z in re.search(r'depends on axioms:\s*\[([^\]]*)\]',vv['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
pv=J('actual/physical/verdict.json');pl=J('actual/physical/lineage.json');pa=J('actual/physical/audit.json');assert pv['ok'] and pv['verdict']=='accepted' and 'OMA guard: ok'in pv['log'] and pl['rev']==pa['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and pl['sha256']==pa['sourceSHA']=='fe1363cc7779855d01ce0ddaca80ad4966af0391f9227cba90c95a9931ae1860' and sha((p/'actual/physical/verdict.json').read_bytes())==pa['verdictSHA']

import zipfile
q=J('ACTUAL-FIFTH-OUTER-MIDPOINT.json');oc=J('OUTER-CASE.json');z=p/'U25-fifth-midpoint-52465557602.zip';assert sha((p/'ACTUAL-FIFTH-OUTER-MIDPOINT.json').read_bytes())=='34edbd00f68afe7eb70bd2552e3e1c98edcf9950ca9a166b9836d55ade9f742b' and sha(z.read_bytes())==q['artifactSHA']=='9a92ec81108406c39207a87ac17dc1536d374015d803d5787069be2548e17615';assert q['guard'] and q['sourceSHA']==oc['sha256']==ps[-2]['sha256'] and q['target']==oc['target'] and oc['inputs']==[x['path']for x in ps[:-2]] and q['inputCut']==5220 and q['mid']==6534 and q['outputCut']==7962
with zipfile.ZipFile(z)as zz:
 assert zz.testzip() is None
 raw={}
 for f,h in q['rawFileSHAs'].items():
  matches=[x for x in zz.namelist()if x.endswith('/receipts/fifth_outer_midpoint/'+f)];assert len(matches)==1;raw[f]=zz.read(matches[0]);assert sha(raw[f])==h
 v=json.loads(raw['verdict.json']);ll=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);aa=json.loads(raw['tests/ancestors.json']);assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['sha256']==oc['sha256'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not ll['present'] and aa['ok'] and sha(raw['verdict.json'])==q['verdictSHA'];assert v['file']==oc['file'] and t['ok'] and len(t['hypotheses'])==2 and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['checked']==q['orderedAncestors'] and aa['checked'][:len(oc['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(oc['inputs'])] and len(aa['checked'])==len(oc['inputs'])+4;assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
 for line in raw['checked.sha256'].decode().splitlines():
  h,f=line.split(maxsplit=1);assert h==sha(raw[f])
q=J('ACTUAL-FIFTH-INNER-MIDPOINT.json');oc=J('INNER-CASE.json');z=p/'U25-fifth-inner-midpoint-52468158532.zip';assert sha((p/'ACTUAL-FIFTH-INNER-MIDPOINT.json').read_bytes())=='68a80f0b3e65b53c03b6223517440cb3f9be2af7c6dcb4c922531ba719479f2d' and sha(z.read_bytes())==q['artifactSHA']=='bb28710e2f62f566eb5419c782024cda957e17dff2a5299bc7e3db42ec751b84';assert q['guard'] and q['sourceSHA']==oc['sha256']==ps[-1]['sha256'] and q['target']==oc['target'] and oc['inputs']==[x['path']for x in ps[:-1]] and q['inputCut']==5220 and q['mid']==5936 and q['outputCut']==6534
with zipfile.ZipFile(z)as zz:
 assert zz.testzip() is None
 raw={}
 for f,h in q['rawFileSHAs'].items():
  matches=[x for x in zz.namelist()if x.endswith('/receipts/fifth_inner_midpoint/'+f)];assert len(matches)==1;raw[f]=zz.read(matches[0]);assert sha(raw[f])==h
 v=json.loads(raw['verdict.json']);ll=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);aa=json.loads(raw['tests/ancestors.json']);assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['sha256']==oc['sha256'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not ll['present'] and aa['ok'] and sha(raw['verdict.json'])==q['verdictSHA'];assert v['file']==oc['file'] and t['ok'] and len(t['hypotheses'])==2 and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['checked']==q['orderedAncestors'] and aa['checked'][:len(oc['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(oc['inputs'])] and len(aa['checked'])==len(oc['inputs'])+4;assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
 for line in raw['checked.sha256'].decode().splitlines():
  h,f=line.split(maxsplit=1);assert h==sha(raw[f])

ff=J('FIFTH-U25-TRANSITION-COMPLETE.json');assert sha((p/'FIFTH-U25-TRANSITION-COMPLETE.json').read_bytes())=='944c24f967f230b748b0ca2449ac1c96dfaf7273478cf3512a8e0da52e5148e8' and ff['complete'] and ff['allNodes']==23 and ff['edges']==22 and not ff['missing'] and not ff['duplicate'] and ff['inputCut']==5220 and ff['outputCut']==5936 and ff['outputRows']==3903 and ff['target']==pathlib.Path(ps[-1]['path']).stem+'.H1' and len(ff['rowsExact'])==23 and len({r['target']for r in ff['rowsExact']})==23 and all(r['guard'] and r['status'].startswith('ACTUAL accepted') and r['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not set(r['axioms'])-{'propext','Classical.choice','Quot.sound'}for r in ff['rowsExact']);assert not {r['target']for r in ff['rowsExact']}&{c['target']for c in cases.values()}

seal=J('ACTUAL-SIXTH-BALANCED-REPRESENTATIVE.json');z=p/'U25-sixth-representative-52488655023.zip';ac=J('REPRESENTATIVE-CASES.json');assert sha((p/'ACTUAL-SIXTH-BALANCED-REPRESENTATIVE.json').read_bytes())=='e7487a044c7191c2245d5834ff54324e104141e85a47e983e089ce58ab3a6dca' and sha(z.read_bytes())==seal['artifactSHA']=='9756f2c9cb97ebb1badeb5b78c5ec18046f6a74def4e8c4ac0c4bd3b5187f911' and seal['exactAll5'] and not seal['duplicateCount'] and len(seal['rows'])==5
known={x['path']:x['sha256']for x in ps}
with zipfile.ZipFile(z)as zz:
 assert zz.testzip() is None
 for row in seal['rows']:
  k=row['key'];c=ac[k];assert row['guard'] and row['status'].startswith('ACTUAL accepted') and row['target']==c['target'] and row['sourceSHA']==c['sha256'] and all(x in known for x in c['inputs']);raw={}
  for f,h in row['rawFileSHAs'].items():
   matches=[x for x in zz.namelist()if x.endswith('/receipts/'+k+'/'+f)];assert len(matches)==1;raw[f]=zz.read(matches[0]);assert sha(raw[f])==h
  v=json.loads(raw['verdict.json']);ll=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);aa=json.loads(raw['tests/ancestors.json']);assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['sha256']==c['sha256'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not ll['present'] and aa['ok'] and sha(raw['verdict.json'])==row['verdictSHA'];assert v['file']==c['file'] and t['ok'] and len(t.get('hypotheses',[]))==c['subgoals'] and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['checked']==row['orderedAncestors'] and aa['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(c['inputs'])] and len(aa['checked'])==len(c['inputs'])+4;assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
  for line in raw['checked.sha256'].decode().splitlines():
   h,f=line.split(maxsplit=1);assert h==sha(raw[f])
  if c['subgoals']:
   assert sha((p/c['file']).read_bytes())==c['sha256'];known[c['file']]=c['sha256']
assert len(known)==17
seal=J('ACTUAL-SIXTH-BALANCED-REMAINING-ROOTS.json');z=p/'U25-sixth-remaining-roots-52493047002.zip';ac=J('REMAINING-ROOT-CASES.json');assert sha((p/'ACTUAL-SIXTH-BALANCED-REMAINING-ROOTS.json').read_bytes())=='dfbb98ad106c7b8f641153676b58c47a36bb19352a7dc5af06deec6a73b6f6e6' and sha(z.read_bytes())==seal['artifactSHA']=='b6e3dd55c80b95f73188025b30d9116bb60f3172c3f44e0e55e9cae2fdfb8569' and seal['exactAll6'] and not seal['duplicateCount'] and len(seal['rows'])==6
with zipfile.ZipFile(z)as zz:
 assert zz.testzip() is None
 for row in seal['rows']:
  k=row['key'];c=ac[k];assert row['guard'] and row['status'].startswith('ACTUAL accepted') and row['target']==c['target'] and row['sourceSHA']==c['sha256'] and all(x in known for x in c['inputs']);raw={}
  for f,h in row['rawFileSHAs'].items():
   matches=[x for x in zz.namelist()if x.endswith('/receipts/'+k+'/'+f)];assert len(matches)==1;raw[f]=zz.read(matches[0]);assert sha(raw[f])==h
  v=json.loads(raw['verdict.json']);ll=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);aa=json.loads(raw['tests/ancestors.json']);assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['sha256']==c['sha256'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not ll['present'] and aa['ok'] and sha(raw['verdict.json'])==row['verdictSHA'];assert v['file']==c['file'] and t['ok'] and len(t.get('hypotheses',[]))==c['subgoals'] and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['checked']==row['orderedAncestors'] and aa['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(c['inputs'])] and len(aa['checked'])==len(c['inputs'])+4;assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
  for line in raw['checked.sha256'].decode().splitlines():
   h,f=line.split(maxsplit=1);assert h==sha(raw[f])
  if c['subgoals']:
   assert sha((p/c['file']).read_bytes())==c['sha256'];known[c['file']]=c['sha256']
assert len(known)==23


G=J('SOURCE-GRAPH.json');assert sha((p/'SOURCE-GRAPH.json').read_bytes())==m['sourceGraphSHA'] and len(G['nodes'])==23 and G['edges']==22
pins={x['path']:x['sha256']for x in J('CHAIN-PINS.json')};c=J('ROOT-CASE.json');old=J('FAILED-CASE.json');assert c['target']==old['target'] and c['inputs']==old['inputs'] and old['sha256']=='bb3a894c256dbef62f33fc120b119a1dc43518ec895c9668e911dd92cc0fb66d' and G['nodes'][old['target']]['sha256']==old['sha256'] and old['rows']==80 and old['hints']==1795;assert c['file']=='reductions/'+c['target']+'.R1.lean' and c['sha256']=='9e380c5a4ba248f5d48836ac2cedea556550416fd6435b1ae4e0c959bbd38941' and c['subgoals']==2 and not c['requires'] and c['file'] not in known and c['inputs'][:13]==[x['path']for x in ps] and all(x in known for x in c['inputs']) and pins==dict(known,**{c['file']:c['sha256']})
for i,x in enumerate(c['inputs']):
 b=(p/x).read_bytes();assert sha(b)==known[x]
 if i:assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][i-1]).stem.replace('.','_')+'\n').encode()in b
b=(p/c['file']).read_bytes();assert sha(b)==c['sha256'] and len(b)<=524288 and ('import OMAReductions.R_'+pathlib.Path(c['inputs'][-1]).stem.replace('.','_')+'\n').encode()in b
l=J('ROOT-LINT.json');assert l['ok'] and l['file']==c['file'] and len(l['hypotheses'])==2 and l['prerequisite']==c['inputs'][-1]
f=J('ACTUAL-PACKET-07-NO-VERDICT.json');z=p/'U25-sixth-packets-g3-52496557481.zip';assert sha((p/'ACTUAL-PACKET-07-NO-VERDICT.json').read_bytes())=='2b3eabecce4649c46ebcbfeda365502072a7719916f1233447099902bbd1dcf6' and sha(z.read_bytes())==f['artifactSHA']=='cfe0afefd7c482d4691a4a105ac1b5c830b7af86c35194008aa7baee66078d56' and f['sourceSHA']==old['sha256'] and f['target']==old['target'] and f['lintOk'] and f['status'].startswith('NO VERDICT') and f['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519';group=J('ACTUAL-PACKET-G3.json');assert sha((p/'ACTUAL-PACKET-G3.json').read_bytes())=='c33571d7874515f6a091d4dd93018f7221e25ad3bd9ec020c43ef19fdad126d6' and group['accepted']==1 and group['expected']==2 and group['rows'][0]['key']=='sixth_packet_04' and group['rows'][0]['status']=='ACTUAL accepted' and group['rows'][1]['key']=='sixth_packet_07' and group['rows'][1]['status']=='NO VERDICT'
with zipfile.ZipFile(z)as zz:
 assert zz.testzip() is None
 raw={}
 for name,h in f['rawFileSHAs'].items():
  matches=[x for x in zz.namelist()if x.endswith('/receipts/sixth_packet_07/'+name)];assert len(matches)==1;raw[name]=zz.read(matches[0]);assert sha(raw[name])==h
 assert 'verdict.json' not in raw and not any(x.endswith('/receipts/sixth_packet_07/verdict.json')for x in zz.namelist());ll=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);aa=json.loads(raw['tests/ancestors.json']);assert ll['sha256']==old['sha256'] and ll['rev']==f['checker'] and not ll['present'] and t['ok'] and aa['ok'] and aa['checked']==f['orderedAncestors'] and aa['checked'][:len(old['inputs'])]==['OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean'for x in reversed(old['inputs'])]
 row=group['rows'][0];raw={}
 for name,h in row['rawFileSHAs'].items():
  matches=[x for x in zz.namelist()if x.endswith('/receipts/sixth_packet_04/'+name)];assert len(matches)==1;raw[name]=zz.read(matches[0]);assert sha(raw[name])==h
 v=json.loads(raw['verdict.json']);assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and sha(raw['verdict.json'])==row['verdictSHA'] and row['guard'] and not set(row['axioms'])-{'propext','Classical.choice','Quot.sound'}
print('Q7_U25_SIXTH_PACKET07_SPLIT_ROOT_PLAN',c['sha256'],c['target'],len(c['inputs']),flush=True)

q=J('ACTUAL-SIXTH-PACKET07-SPLIT-ROOT.json');root=J('ROOT-CASE.json');z=p/'U25-sixth-packet07-split-root-52506652690.zip';assert sha((p/'ACTUAL-SIXTH-PACKET07-SPLIT-ROOT.json').read_bytes())=='6e0b982f44a524354af172c0ab401e4fc6d8d886c162ce8618febe7321050c98' and sha(z.read_bytes())==q['artifactSHA']=='6dfc6e0687bc554857a2deda12d61e852383c13d1d0a5ebdf27a77946a20e3b7' and q['guard'] and q['sourceSHA']==root['sha256'] and q['target']==root['target']
with zipfile.ZipFile(z)as zz:
 assert zz.testzip() is None
 raw={}
 for name,h in q['rawFileSHAs'].items():
  matches=[x for x in zz.namelist()if x.endswith('/receipts/sixth_packet07_split_root/'+name)];assert len(matches)==1;raw[name]=zz.read(matches[0]);assert sha(raw[name])==h
 v=json.loads(raw['verdict.json']);ll=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);aa=json.loads(raw['tests/ancestors.json']);assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['sha256']==root['sha256'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not ll['present'] and aa['ok'] and sha(raw['verdict.json'])==q['verdictSHA'];assert v['file']==root['file'] and t['ok'] and len(t['hypotheses'])==2 and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['checked']==q['orderedAncestors'] and aa['checked'][:len(root['inputs'])]==['OMAReductions/R_'+pathlib.Path(x).stem.replace('.','_')+'.lean'for x in reversed(root['inputs'])] and len(aa['checked'])==len(root['inputs'])+4;assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
 for line in raw['checked.sha256'].decode().splitlines():
  h,f=line.split(maxsplit=1);assert h==sha(raw[f])
assert [cases[k]['originalRange']for k in cases]==[[6354,6394],[6394,6434]] and [cases[k]['hints']for k in cases]==[892,903] and [cases[k]['rows']for k in cases]==[40,40]
for i,(k,c)in enumerate(cases.items(),1):
 assert c['target']==pathlib.Path(root['file']).stem+f'.H{i}' and c['file']=='proofs/'+c['target']+'.lean' and c['subgoals']==0 and not c['requires'] and c['inputs']==root['inputs']+[root['file']];assert c['sha256'] in {'3f22ae20357e77991c4a954f8ba6d35f4856a43eea43e7e4542b337c52e3f044','5f2e5ff4a7e756d91804a37993831d0bbfe6a44e5bedd84036acca0a22b19e75'}
 b=(p/c['file']).read_bytes();assert sha(b)==c['sha256'] and len(b)<=524288 and ('import OMAReductions.R_'+pathlib.Path(c['inputs'][-1]).stem.replace('.','_')+'\n').encode()in b
 l=J('CORRECTIVE-LEAF-LINT.json')[k];assert l['ok'] and l['file']==c['file'] and not l.get('hypotheses',[]) and l['prerequisite']==c['inputs'][-1]
 print('Q7_U25_SIXTH_ACTUAL_CORRECTIVE_LEAF_SOURCE',k,c['sha256'],flush=True)

# Actual recursive replacement of original packet07, not an extra sibling import.
cs=J('ACTUAL-PACKET07-SPLIT-COMPLETE.json');assert sha((p/'ACTUAL-PACKET07-SPLIT-COMPLETE.json').read_bytes())=='cfeb7efd3d6603d603ea0609f52924d3fa82aa3efa2b755a50a2a219d202641c' and cs['complete'] and cs['edges']==2 and not cs['missing'] and not cs['duplicates'] and cs['root']==q and cs['target']==old['target'] and cs['originalSourceSHA']==old['sha256'] and cs['rows']==80 and cs['hints']==1795 and len(cs['actualLeaves'])==2
for i,row in enumerate(cs['actualLeaves'],1):
 k=f'sixth_packet07_h{i}';c=cases[k];z=p/f'U25-sixth-packet07-split-leaves-h{i}.zip';assert sha(z.read_bytes())==row['artifactSHA'] and row['guard'] and row['sourceSHA']==c['sha256'] and row['target']==c['target'] and row['originalRange']==c['originalRange'] and row['rows']==c['rows'] and row['hints']==c['hints']
 with zipfile.ZipFile(z)as zz:
  assert zz.testzip() is None
  raw={}
  for f,h in row['rawFileSHAs'].items():
   matches=[x for x in zz.namelist()if x.endswith('/receipts/'+k+'/'+f)];assert len(matches)==1;raw[f]=zz.read(matches[0]);assert sha(raw[f])==h
  v=json.loads(raw['verdict.json']);ll=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);aa=json.loads(raw['tests/ancestors.json']);assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['sha256']==c['sha256'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not ll['present'] and aa['ok'] and sha(raw['verdict.json'])==row['verdictSHA'];assert v['file']==c['file'] and t['ok'] and not t.get('hypotheses',[]) and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['checked']==row['orderedAncestors'] and aa['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(c['inputs'])] and len(aa['checked'])==len(c['inputs'])+4;assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
  for line in raw['checked.sha256'].decode().splitlines():
   h,f=line.split(maxsplit=1);assert h==sha(raw[f])
pc=J('PACKET-CASES.json');expected={'g1':('3dadbacab3caa2d650cb65f65ab26b2ebc4d445014cbca64e800f93f66a4cff7','4747213c8b91d4db75f9869c18620383c3e1e95bac394b0f5ee3a7dedc94109e'),'g2':('5d1d928af4c6afc912880aa7407170239e2a09047387813948cee95a4abda6ed','22527e94a67dfa2b4e77363f73867bd076a7caf44e4e744e8483f1cd06735835'),'g3':('c33571d7874515f6a091d4dd93018f7221e25ad3bd9ec020c43ef19fdad126d6','cfe0afefd7c482d4691a4a105ac1b5c830b7af86c35194008aa7baee66078d56'),'g4':('7fe408107eceb628fa2a1a484380a7bcc1335f4bccc480ea40f97c78b739a82c','56aac329c33daae4e1f5cb852ee69c5d31eadf72a8243830b65dcde47ee3e03a')};allkeys=set();rows=0;hints=0
for gk,(sh,zh) in expected.items():
 seal=J('ACTUAL-PACKET-'+gk+'.json');z=p/('U25-sixth-packets-'+gk+'.zip');assert sha((p/('ACTUAL-PACKET-'+gk+'.json')).read_bytes())==sh and sha(z.read_bytes())==seal['artifactSHA']==zh and seal['expected']==2 and seal['accepted']==(1 if gk=='g3'else 2)
 with zipfile.ZipFile(z)as zz:
  assert zz.testzip() is None
  for row in seal['rows']:
   k=row['key'];c=pc[k];assert k not in allkeys;allkeys.add(k);rows+=c['rows'];hints+=c['hints'];assert row['target']==c['target'] and row['sourceSHA']==c['sha256']==G['nodes'][c['target']]['sha256'] and all(x in known for x in c['inputs']);assert sha((p/c['file']).read_bytes())==c['sha256']
   if k=='sixth_packet_07':assert gk=='g3' and row['status']=='NO VERDICT' and cs['target']==c['target'] and cs['rows']==c['rows'] and cs['hints']==c['hints'];continue
   assert row['guard'] and row['status']=='ACTUAL accepted' and row['rows']==c['rows'] and row['hints']==c['hints'];raw={}
   for f,h in row['rawFileSHAs'].items():
    matches=[x for x in zz.namelist()if x.endswith('/receipts/'+k+'/'+f)];assert len(matches)==1;raw[f]=zz.read(matches[0]);assert sha(raw[f])==h
   v=json.loads(raw['verdict.json']);ll=json.loads(raw['tests/lineage.json']);t=json.loads(raw['tests/lint.json']);aa=json.loads(raw['tests/ancestors.json']);assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and ll['sha256']==c['sha256'] and ll['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not ll['present'] and aa['ok'] and sha(raw['verdict.json'])==row['verdictSHA'];assert v['file']==c['file'] and t['ok'] and not t.get('hypotheses',[]) and all(v.get(x)==t.get(x)for x in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']);assert aa['checked']==row['orderedAncestors'] and aa['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(c['inputs'])] and len(aa['checked'])==len(c['inputs'])+4;assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
   for line in raw['checked.sha256'].decode().splitlines():
    h,f=line.split(maxsplit=1);assert h==sha(raw[f])
assert allkeys==set(pc) and len(allkeys)==8 and rows+74==598 and hints+1793==15999
m=J('FINAL-MAP-SCOPE.json');cases=J('cases.json');sel=J('SELECTORS.json');assert list(cases)==m['keys']==[f'sixth_map_{i}'for i in range(1,5)] and m['cases']==cases and m['selectors']==sel and sorted(sum(sel.values(),[]))==sorted(cases) and all(len(v)==1 for v in sel.values())
assert [c['range']for c in cases.values()]==m['ranges']==[[0,960],[960,1920],[1920,2880],[2880,3973]]
for k,c in cases.items():
 assert c['file']=='proofs/'+c['target']+'.lean' and c['subgoals']==0 and not c['requires'] and G['nodes'][c['target']]['sha256']==c['sha256'] and not G['nodes'][c['target']]['children'] and c['inputs'][:13]==[x['path']for x in ps] and all(x in known for x in c['inputs']) and root['file'] not in c['inputs']
 for i,x in enumerate(c['inputs']):
  b=(p/x).read_bytes();assert sha(b)==known[x]
  if i:assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][i-1]).stem.replace('.','_')+'\n').encode()in b
 b=(p/c['file']).read_bytes();assert sha(b)==c['sha256'] and len(b)<=524288 and ('import OMAReductions.R_'+pathlib.Path(c['inputs'][-1]).stem.replace('.','_')+'\n').encode()in b
 l=J('batch-lint-only.json')[k];assert l['ok'] and l['file']==c['file'] and not l.get('hypotheses',[]) and l['prerequisite']==c['inputs'][-1]
 if k in sel[selector]:print('Q7_U25_SIXTH_MAP_PLAN',selector,k,c['sha256'],c['target'],c['range'],flush=True)

PYPLAN
if [[ "$mode" == --plan ]];then exit 0;fi
# no credentials, no shared checkout, dedicated public CPU worker
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
work="${RUNNER_TEMP:?}/q7-u25-sixth-balanced-maps-${group}"; test ! -e "$work"; mkdir -p "$work";echo "Q7_U25_SIXTH_BALANCED_MAPS_WORK $work"
export HOME="$work/home";mkdir -p "$HOME" "$work/run"
export PATH="$HOME/.elan/bin:$PATH"
# Exact proven C4 transport reconstruction: 15 pinned public blobs +184 immutable metadata objects.
# Fetch only pinned files from the user's public checkpoint; no upstream Git transport at runtime.
offline="$work/pinned-oma"; vendor="$work/oma-vendor"; metadata="$work/oma-metadata"; mkdir -p "$vendor" "$metadata"
python3 -I - "$pkg" "$work" <<'PYVENDOR'
import concurrent.futures,subprocess,hashlib,sys,pathlib
pkg,work=map(pathlib.Path,sys.argv[1:]);base='https://raw.githubusercontent.com/patriciomvera/snake_box/618dd9f339fd497b0e42d5f1ad7c861c523f9081/checkpoints/q7-c4-42222-recovery/'
sha=lambda b:hashlib.sha256(b).hexdigest()
def retrieve(item):
 rel,h=item;dest=work/rel;dest.parent.mkdir(parents=True,exist_ok=True);subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',base+rel,'-o',str(dest)],check=True);b=dest.read_bytes();assert sha(b)==h,rel;return rel,len(b)
fixed=[('prepare-oma-offline.sh','bd4e11b172398ea7ae52620d2c4db2ad4fd448ea21c506d76672a63f142738fc'),('oma-metadata/chunks.sha256','8d9d40bfe5be2f79b1a38b85051e335c79ede407bebd649cfe031cfb67122ae2'),('oma-metadata/objects.txt','fe10f468ccf19643e1994bfac0e8c1a1ab2bda593e879521337fd12f6f189aa5')]
with concurrent.futures.ThreadPoolExecutor(4) as e:initial=list(e.map(retrieve,fixed))
rows=[line.split() for line in (pkg/'oma-objects.txt').read_text().splitlines()];assert len(rows)==15
items=[('oma-vendor/'+name,digest)for blob,digest,name in rows]
chunks=[line.split()for line in (work/'oma-metadata/chunks.sha256').read_text().splitlines()];assert len(chunks)==9 and all(name==f'part-{i:02d}.b64'for i,(_,name)in enumerate(chunks));items.extend(('oma-metadata/'+name,digest)for digest,name in chunks)
with concurrent.futures.ThreadPoolExecutor(6) as e:done=list(e.map(retrieve,items))
print('Q7_HF_OFFLINE_VENDOR_VERIFIED',len(initial)+len(done),sum(n for _,n in initial+done),flush=True)
PYVENDOR
bash "$work/prepare-oma-offline.sh" "$vendor" "$pkg/oma-objects.txt" "$offline" "$metadata"
export GIT_NO_LAZY_FETCH=1
test "$(git -C "$offline" rev-parse HEAD)" = 26b4f6bc54ca49aa93a9f51111849daac01d9519

export OMA_PINNED_LOCAL="$offline"
run="$work/run"

for c in git curl python3 tar gzip; do command -v "$c" >/dev/null || exit 69; done
if ! command -v gh >/dev/null; then
  if [[ $(id -u) == 0 ]]; then apt-get update -qq && apt-get install -y -qq gh;else sudo -n apt-get update -qq && sudo -n apt-get install -y -qq gh;fi
fi
if ! command -v elan >/dev/null;then
  curl --proto '=https' -fsSL --retry 3 https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$work/elan.tar.gz"
  tar -xzf "$work/elan.tar.gz" -C "$work" elan-init
  "$work/elan-init" -y --no-modify-path --default-toolchain none
fi
elan toolchain install "$ELAN_TOOLCHAIN"
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
# cold worker cache restored solely with official pinned commands; no duplicated prior proof roots.
bash "$pkg/check-leaves-local-transport.sh" probe "$run"
bash "$pkg/check-leaves-local-transport.sh" warm "$run"
clean_generated() {
 local fc="$run/FC" save statuses
 statuses="$(git -C "$fc" status --porcelain)"
 [[ -z "$statuses" ]] && return 0
 if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$'|grep -q .;then printf 'Unexpected FC changes:\n%s\n' "$statuses";return 1;fi
 save="$(mktemp -d "$run/generated.XXXXXXXX")"
 git -C "$fc" diff -- lakefile.toml > "$save/lakefile.diff"
 if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]];then cp -a "$fc/lakefile.toml" "$save/lakefile.toml";git -C "$fc" restore --source=HEAD -- lakefile.toml;fi
 for d in OMAReductions OMAStatements;do [[ ! -d "$fc/$d" ]]||mv "$fc/$d" "$save/$d";done
 test -z "$(git -C "$fc" status --porcelain)"
}
mapfile -t keys < <(python3 -I -c 'import json,sys;print(*json.load(open(sys.argv[1]))[sys.argv[2]],sep="\n")' "$pkg/SELECTORS.json" "$group")
mkdir "$work/receipts"
for key in "${keys[@]}"; do
 clean_generated || exit 3
 python3 -I - "$pkg" "$work" "$key" <<'PYREQ'
import pathlib,json,sys,hashlib,re
p,w=map(pathlib.Path,sys.argv[1:3]);key=sys.argv[3];cases=json.loads((p/'cases.json').read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
for req in cases[key]['requires']:
 c=cases[req];d=w/'receipts'/req;v=json.loads((d/'verdict.json').read_bytes());l=json.loads((d/'tests/lineage.json').read_bytes());a=json.loads((d/'tests/ancestors.json').read_bytes());assert v['verdict']=='accepted' and v['ok'] and 'OMA guard: ok' in v['log'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and l['sha256']==c['sha256'] and a['ok'];assert a['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(c['inputs'])];assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
 for row in (d/'checked.sha256').read_text().splitlines():
  h,f=row.split(maxsplit=1);assert sha((d/f).read_bytes())==h
PYREQ
 echo "Q7_U25_SIXTH_BALANCED_MAPS_BEGIN $key $(date -u)"
 rc=0
 sudo -n --preserve-env=ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT,GIT_CONFIG_GLOBAL,GIT_CONFIG_NOSYSTEM,GIT_NO_LAZY_FETCH,OMA_PINNED_LOCAL systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" GROUP="$key" bash "$pkg/check-leaves-local-transport.sh" check "$run" >"$work/$key.log" 2>&1 || rc=$?
 cat "$work/$key.log"
 python3 -I - "$pkg" "$work" "$run" "$key" "$rc" <<'PYRECEIPT'
import pathlib,sys,gzip,base64,hashlib,json,re,shutil
pkg,work,run=map(pathlib.Path,sys.argv[1:4]);key=sys.argv[4];rc=int(sys.argv[5]);dirs=list(run.glob('result.*/'+key));sha=lambda b:hashlib.sha256(b).hexdigest();c=json.loads((pkg/'cases.json').read_bytes())[key]
if dirs:
 assert len(dirs)==1
 p=dirs[0];d=work/'receipts'/key;d.mkdir(exist_ok=False)
 for f in ['verdict.json','check.log','lint.log','checked.sha256','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']:
  x=p/f
  if not x.is_file():continue
  b=x.read_bytes();y=d/f;y.parent.mkdir(exist_ok=True);y.write_bytes(b);s=base64.b64encode(gzip.compress(b,mtime=0)).decode();chunks=[s[i:i+1800]for i in range(0,len(s),1800)]
  print('Q7_U25_SIXTH_BALANCED_MAPS_RAW_FILE',key,f,len(b),sha(b),len(chunks),flush=True)
  for i,z in enumerate(chunks,1):print('Q7_U25_SIXTH_BALANCED_MAPS_RAW_CHUNK',key,f,i,len(chunks),z,flush=True)
 if rc==0:
  v=json.loads((d/'verdict.json').read_bytes());l=json.loads((d/'tests/lineage.json').read_bytes());a=json.loads((d/'tests/ancestors.json').read_bytes());t=json.loads((d/'tests/lint.json').read_bytes());assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and l['sha256']==c['sha256'] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not l['present']
  assert v['file']==c['file'] and len(t.get('hypotheses',[]))==c['subgoals'] and all(v.get(k)==t.get(k)for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']) and a['ok'];assert a['checked'][:len(c['inputs'])]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(c['inputs'])]
  assert not set(x.strip()for x in re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1].split(','))-{'propext','Classical.choice','Quot.sound'}
  for row in (d/'checked.sha256').read_text().splitlines():
   h,f=row.split(maxsplit=1);assert sha((d/f).read_bytes())==h
else: assert rc!=0
print('Q7_U25_SIXTH_BALANCED_MAPS_END',key,rc,flush=True)
PYRECEIPT
 if ((rc!=0));then echo "FAIL_STOP $key";exit "$rc";fi
done
echo Q7_U25_SIXTH_BALANCED_MAPS_ALL_ACCEPTED
