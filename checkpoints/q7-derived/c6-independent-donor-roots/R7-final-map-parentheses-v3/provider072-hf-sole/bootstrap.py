import hashlib,io,json,pathlib,subprocess,sys,tempfile,zipfile,concurrent.futures,re,shutil,base64
assert len(sys.argv)==3
ref,mode=sys.argv[1:];assert re.fullmatch(r'[a-f0-9]{40}',ref) and mode in ('--plan','--run')
root=pathlib.Path(tempfile.mkdtemp(prefix='r7-hf-p072-sole-'))
prefix="checkpoints/q7-derived/c6-independent-donor-roots/R7-final-map-parentheses-v3"
H=lambda b:hashlib.sha256(b).hexdigest()
def archive(ref,scope,mh):
 q=root/scope;q.mkdir()
 url=f'https://raw.githubusercontent.com/patriciomvera/snake_box/{ref}/{prefix}/{scope}/'
 def fetch(name,h):
  assert '/' not in name and '..' not in name
  f=q/name
  subprocess.run(['curl','-q','--proto','=https','--retry','4','--retry-all-errors','--max-time','90','-fsSL',url+name,'-o',str(f)],check=True)
  b=f.read_bytes();assert H(b)==h,name;return b
 m=json.loads(fetch('PARTS.json',mh))
 def part(x):
  b=base64.b64decode(fetch(x['path'],x['base64SHA256']),validate=True);assert H(b)==x['sha256'] and len(b)==x['bytes'];return b
 with concurrent.futures.ThreadPoolExecutor(6)as e:chunks=list(e.map(part,m['parts']))
 raw=b''.join(chunks);assert len(raw)==m['zipBytes'] and H(raw)==m['zipSHA256']
 z=zipfile.ZipFile(io.BytesIO(raw));assert z.testzip()is None
 return m,z
baseRef='a68278d6a83885bcd728de3439bc3b36f0258e3f';baseMH='6238799458da28c4af4878648a091c69d232937fa62500d2e73bff6773b6e3a1'
with concurrent.futures.ThreadPoolExecutor(2)as e:
 F=e.submit(archive,baseRef,'provider048-hf-sole',baseMH);G=e.submit(archive,ref,'provider072-hf-sole', '40278d438453dbe46f9816d5a79c5a3d58e618df442789f1b996ef4d3461a660')
 m0,z0=F.result();m,z=G.result()
 oldPins=json.loads(z0.read('PUBLIC-SHA256.json'));assert len(oldPins)==m0['fileCount']==111 and set(z0.namelist())==set(oldPins)|{'PUBLIC-SHA256.json'}
 for n,h in oldPins.items():assert H(z0.read(n))==h
 assert m['reuseBaseRef']==baseRef and m['reuseBaseManifestSHA256']==baseMH and m['target']=='r7_p072_37'
 d=json.loads(z.read('PUBLIC-DELTA-SHA256.json'));fresh,reuse=d['fresh'],d['reuse']
 assert set(fresh).isdisjoint(reuse) and len(fresh)==m['freshCount'] and len(reuse)==m['reuseCount'] and len(fresh)+len(reuse)==m['fileCount'] and set(z.namelist())==set(fresh)|{'PUBLIC-DELTA-SHA256.json'}
 p=root/'package';p.mkdir()
 for n,h in fresh.items():
  dest=p/n;assert dest.resolve().is_relative_to(p.resolve()) and '..' not in pathlib.PurePosixPath(n).parts
  b=z.read(n);assert H(b)==h;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
 for n,r in reuse.items():
  assert oldPins[r['basePath']]==r['sha256'];b=z0.read(r['basePath']);assert H(b)==r['sha256'];dest=p/n;assert dest.resolve().is_relative_to(p.resolve()) and '..' not in pathlib.PurePosixPath(n).parts
  dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
 c=json.loads((p/'cases.json').read_bytes());assert set(c)=={'r7_p072_37'} and c['r7_p072_37']['sha256']==m['sourceSHA256']
 assert len(json.loads((p/'EXTERNAL-CASES.json').read_bytes()))==37 and m['hardTimeoutSeconds']==2700 and m['maximumCostUSD']==0.0225
 if mode=='--run':assert shutil.disk_usage(p).free>40*2**30
 print('R7_HF_P072_EXACT_DELTA_PACKAGE',ref,'sole',m['sourceSHA256'],'delta bytes',m['zipBytes'],'reused',len(reuse),flush=True)
 subprocess.run(['bash','run-hf-p072-sole.sh','--plan','r7_p072_37'],cwd=p,check=True)
 if mode=='--run':subprocess.run(['bash','run-hf-p072-sole.sh','--run','r7_p072_37'],cwd=p,check=True)
