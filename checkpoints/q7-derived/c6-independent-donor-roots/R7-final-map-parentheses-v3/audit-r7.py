import pathlib,glob,json,base64,zipfile,io,os,sys,hashlib,concurrent.futures,urllib.request,importlib.util,re,threading
p=pathlib.Path(__file__).parent
sp=importlib.util.spec_from_file_location('patch',p/'emit-final-map-overlay.py');m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m)
records={};other={};lock=threading.Lock()
def fetch(ref,path):
 return urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+path,timeout=75).read()
idx=json.loads(fetch('a9fe9f010593f14564c101a6460e0113097e6b98','checkpoints/q7-derived/c6-r7-independent-shared-ingress/R7-ALL-SEVEN-EIGHTHS-INDEX.json'))
def rec(k,x,b,g):
 assert m.sha(b)==x['sha256']
 for rt in re.finditer(rb'\(Classical.choose [\w.]+\.(\w+)\) (\d+|\w+(?:\.val)?)([+/%-])',b):
  typ=(rt[1].decode(),rt[3].decode())
  if typ!=('c6MidBank','+'):other[repr(typ)]=k
 if b'namespace C6Final\n' not in b or not m.P.search(b): return
 a,n=m.fix(b)
 data={'key':k,'sourceRef':g['sourceRef'],'sourceContainer':g['sourcePath'],'original':x,'newSha256':m.sha(a),'newBytes':len(a),'pages':n,'status':'CONDITIONAL_UNACCEPTED_INACTIVE_ONLY'}
 with lock:
  if k in records:assert records[k]['newSha256']==data['newSha256'] and records[k]['original']['sha256']==data['original']['sha256']
  records[k]=data
def task(g):
 ref=g['sourceRef'];path=g['sourcePath']
 if g['transport']=='direct':
  # direct originals near 32–63, only final-map targets via .H3.R1.H* terminal subtree.
  raw=fetch(ref,path+'/EXACT-HANDOFF.json');assert m.sha(raw)==g['handoffSHA'];c=json.loads(raw)['cases']
  for k,x in c.items():
   if x['file'].startswith('proofs/') and '.H3.R1.H' in x['file']:rec(k,x,fetch(ref,path+'/'+x['file']),g)
 else:
  q=fetch(ref,path+'/PARTS-MANIFEST.json');assert m.sha(q)==g['partsManifestSHA']
  j=json.loads(q);chunks=[]
  for x in j['parts']:
   t=fetch(ref,path+'/'+x['path']);assert m.sha(t)==x['textSHA256'];b=base64.b64decode(t);assert m.sha(b)==x['decodedSHA256'];chunks.append(b)
  b=b''.join(chunks);assert m.sha(b)==j['zipSHA256']==g['zipSHA'];z=zipfile.ZipFile(io.BytesIO(b));assert z.testzip() is None
  raw=z.read('EXACT-HANDOFF.json');assert m.sha(raw)==g['handoffSHA'];c=json.loads(raw)['cases']
  for k,x in c.items():
   if x['file'].startswith('proofs/'):rec(k,x,z.read(x['file']),g)
 print('DONE',g['packetRange'],len(records),flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=12) as pool:list(pool.map(task,idx['cohorts']))
(p/'R7-FINAL-MAP-OVERLAY-MANIFEST.json').write_text(json.dumps({'schema':'final-map-parentheses-v3','status':'SOURCE_ONLY_EXACT_INVERSE_NO_KERNEL','otherArithmeticPatterns':other,'records':records},indent=2)+'\n')
print('TOTAL',len(records),'maxbytes',max(x['newBytes'] for x in records.values()),'other',other,flush=True)
