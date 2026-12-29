import pathlib,json,hashlib,sys,zipfile,tempfile,re,base64,gzip,subprocess
p=pathlib.Path(sys.argv[1]);g=sys.argv[2];mode=sys.argv[3];assert mode in ('--actual','--source-only');J=lambda f:json.loads((p/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest();P=J('COHORT.json');C=J('cases.json');A=J('DEPTH4-CASE.json');assert g==P['cohort']==P['group'] and len(C)==4 and list(C)==P['keys'] and set(A)=={g} and g not in C;x=A[g];assert x['sha256']==P['parentSHA'] and x['subgoals']==4
assert set(c['target'] for c in C.values())=={pathlib.Path(x['file']).stem+f'.H{i}'for i in range(1,5)}
f={}
for k,c in C.items():
 assert c['file']=='proofs/'+c['target']+'.lean' and c['subgoals']==0 and not c['requires'] and c['zero_new_resolution_ops']
 assert c['inputs']==x['inputs']+[x['file']] and c['ordered_proposed_ancestor_sha256']==x['ordered_proposed_ancestor_sha256']+[x['sha256']]
 for path,h in zip(c['inputs']+[c['file']],c['ordered_proposed_ancestor_sha256']+[c['sha256']]):
  b=(p/path).read_bytes();assert sha(b)==h==P['sourceFiles'][path]['sha256'];f[path]=h
  if path==c['file']:assert not re.search(rb'c6FinalRef|finalPg[0-9]+',b)
 for a,b in zip(c['inputs'][1:]+[c['file']],c['inputs']):assert ('import OMAReductions.R_'+pathlib.Path(b).stem.replace('.','_')+'\n').encode()in (p/a).read_bytes()
assert set(f)==set(P['sourceFiles'])
if mode=='--source-only':print('H4_SOURCE_ONLY',g,len(C));sys.exit(0)
assert sha((p/'ACTUAL-PARENT.json').read_bytes())==P['ledgerSHA'];L=J('ACTUAL-PARENT.json');assert (L['sourceRef']==P['parentRef'] or (len(L['sourceRef'])==8 and L['sourceRef']==P['parentRef'][:8])) and L['actualAccepted']==len(L['rows']);r=next(q for q in L['rows'] if q['key']==g);assert r['sourceSHA']==x['sha256'] and r['target']==x['target'] and r['file']==x['file'] and r['guard']=='OMA guard: ok' and r['subgoals']==4 and r['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert r['orderedAncestors']==[dict(path=pathlib.Path(f).name,sha256=h)for f,h in zip(x['inputs'],x['ordered_proposed_ancestor_sha256'])] and set(r['expectedChildren'])=={c['target']for c in C.values()}
z=p/f'provider-{L.get("artifact",L.get("id"))}.zip';assert sha(z.read_bytes())==L.get('zipSHA',L.get('sha'))==P['rawSHA'];assert r['sourceSHA']==next(t for t in L['sourceReadback']if t['key']==g)['actual'];
with zipfile.ZipFile(z)as Z,tempfile.TemporaryDirectory()as t:
 assert Z.testzip() is None;log=Z.read('checker.log').decode();assert re.search(r'Q7_C6_END '+re.escape(g)+r' 0(?:\s|$)',log);T=pathlib.Path(t)
 for file,h in r['rawSHA'].items():
  m=re.findall(r'Q7_C6_RAW_FILE '+re.escape(g)+' '+re.escape(file)+r' (\d+) ([a-f0-9]{64}) (\d+)',log);assert len(m)==1;n,s,count=m[0];assert s==h
  ch=re.findall(r'Q7_C6_RAW_CHUNK '+re.escape(g)+' '+re.escape(file)+r' (\d+) (\d+) ([A-Za-z0-9+/=]+)',log);assert len(ch)==int(count) and [int(q[0])for q in ch]==list(range(1,len(ch)+1)) and all(q[1]==count for q in ch)
  b=gzip.decompress(base64.b64decode(''.join(q[2]for q in ch)));assert len(b)==int(n) and sha(b)==h and b==r['rawFiles'][file].encode();o=T/file;o.parent.mkdir(parents=True,exist_ok=True);o.write_bytes(b)
 subprocess.run([sys.executable,'-I',str(p/'verify-new.py'),str(p),g,str(T)],check=True)
print('COHORT_ACTUAL_PLAN',g,4,*P['keys'])
