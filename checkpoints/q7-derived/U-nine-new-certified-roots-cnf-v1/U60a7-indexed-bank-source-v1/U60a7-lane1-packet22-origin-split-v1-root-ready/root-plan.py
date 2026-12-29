import pathlib,json,hashlib,re,sys,zipfile
p=pathlib.Path(sys.argv[1]);J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
C=J('cases.json');assert list(C)==['u60_lane1_packet22_split_root'];k,c=next(iter(C.items()))
assert sha((p/'SOURCE-SHA256SUMS').read_bytes())=='f9b9cc6d501d72982d98bf2204a1b1a6bd4f0ff41a34b679e3b55714fc2215fd'
pins={f.strip():h for h,f in (line.split(None,1) for line in (p/'SOURCE-SHA256SUMS').read_text().splitlines())};pins={x.removeprefix('./'):h for x,h in pins.items()}
assert blob((p/'SOURCE-CASES.json').read_bytes())=='8536db8038c8fcefb02d664b34cd5fa312dd48f5'
source=J('SOURCE-CASES.json');assert source[k]==c and len(source)==3
audit=J('SOURCE-AUDIT.json');failure=J('FAILURE-ACTUAL.json')
assert audit['originalTarget']==c['target'] and audit['originalSourceSHA']==failure['failure']['sourceSHA'] and failure['failure']['key']=='u60_lane1_packet22' and failure['failure']['exit']==137
assert c['sha256']=='b1f8182ed379236b394e36880ed9127217046e9b33cd5f76b918f587fb070fdd' and c['file']=='reductions/'+c['target']+'.R1.lean' and c['subgoals']==2
assert all(not (p/r['file']).exists() for name,r in source.items() if name!=k)
hs=c['ordered_proposed_ancestor_sha256'];paths=c['inputs'];assert len(hs)==len(paths)==16
seal=p/'ACTUAL-REMAINING-ROOT-g1.json'; z=p/'REMAINING-ROOT-g1-RAW.zip'
assert blob(seal.read_bytes())=='499ace3407f097bf4bad5638332abce2d71fdde3' and blob(z.read_bytes())=='6b93c52f3cba14cba860f1aa64e755bbb38fc740'
a=J('ACTUAL-REMAINING-ROOT-g1.json'); assert sha(z.read_bytes())==a['artifactSHA']; row=[r for r in a['rows']if r['key']=='u60_lane1_root18'];assert len(row)==1;row=row[0];assert row['sourceSHA']==hs[-1] and row['verdictSHA']=='940412d8b43595db97f0ee1d610b04e8cec3274e9d55884414a6a6177d67f0c3'
with zipfile.ZipFile(z)as zz:
 assert zz.testzip()is None
 for f,h in row['rawFileSHAs'].items():
  ns=[n for n in zz.namelist()if n.endswith('/u60_lane1_root18/'+f)];assert len(ns)==1 and sha(zz.read(ns[0]))==h and sha((p/'actual-receipts'/hs[-1]/f).read_bytes())==h
for i,f in enumerate(paths):
 b=(p/f).read_bytes();assert sha(b)==pins[f]==hs[i]
 if i:assert ('import OMAReductions.R_'+pathlib.Path(paths[i-1]).stem.replace('.','_')+'\n').encode() in b
 if i<5:print('INHERITED_SOURCE_ONLY',i,hs[i],flush=True);continue
 q=p/'actual-receipts'/hs[i];v=json.loads((q/'verdict.json').read_bytes());l=json.loads((q/'tests/lineage.json').read_bytes());aa=json.loads((q/'tests/ancestors.json').read_bytes());ll=json.loads((q/'tests/lint.json').read_bytes())
 assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log'] and 'Client exit 0'in (q/'check.log').read_text()
 axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(w.strip()for w in x.split(',')if w.strip())<={'propext','Classical.choice','Quot.sound'}for x in axes)
 assert l['sha256']==hs[i] and l['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not l['present'] and aa['ok'] and len(aa['checked'])==i+4
 assert aa['checked'][:i]==['OMAReductions/R_'+pathlib.Path(f).stem.replace('.','_')+'.lean'for f in reversed(paths[:i])]
 assert re.findall(r'^Proposed ancestor \S+ ([a-f0-9]{64})$',(q/'lint.log').read_text(),re.M)==hs[:i]
 assert v['file']=='reductions/'+pathlib.Path(f).name and all(v.get(k)==ll.get(k)for k in ('file','target','imports','theorem','hypotheses','prerequisite','type','polarity'))
 for line in (q/'checked.sha256').read_text().splitlines():
  h,f=line.split(None,1);assert sha((q/f.strip()).read_bytes())==h
 print('STRICT_ACTUAL_ANCESTOR',i,hs[i],flush=True)
b=(p/c['file']).read_bytes();assert sha(b)==c['sha256']==pins[c['file']] and len(b)<=524288 and ('import OMAReductions.R_'+pathlib.Path(paths[-1]).stem.replace('.','_')+'\n').encode()in b
L=J('ROOT-LINT.json');t,j=c['target'].rsplit('.H',1)
assert L['ok'] and L['file']==c['file'] and L['target']=='OMA.R_'+t.replace('.','_')+'.H'+j and L['prerequisite']=='reductions/'+t+'.lean' and len(L['hypotheses'])==2
print('SOLE_PACKET22_SPLIT_ROOT_PLAN',k,c['sha256'],len(paths),2,flush=True)

