import hashlib,json,pathlib,subprocess,sys,concurrent.futures
pkg=pathlib.Path(sys.argv[1]); pkg.mkdir(parents=True,exist_ok=True)
manifest=pkg/'delivery-manifest.json'
url='https://raw.githubusercontent.com/patriciomvera/snake_box/544bf0407b595b3660dbbb115384587cbddd41f9/checkpoints/q7-derived/c5-square-closure-audit/root312-layer-repair-full-pending-v3.json'
subprocess.run(['curl','--proto','=https','--retry','3','--retry-all-errors','-fsSL',url,'-o',str(manifest)],check=True)
assert hashlib.sha256(manifest.read_bytes()).hexdigest()=='d534583a1311e1518ce672f274b0a82bb4ac0bd94b7c0208df629b6764a749f6'
m=json.loads(manifest.read_bytes()); keys=sys.argv[2:]
assert set(keys)<=set(['square5_delivery31212111111','square5_delivery312121111121','square5_delivery3121211111221'])
assert len(keys)==len(set(keys)) and set(keys)<=set(m['retryGroups']) and keys
base='https://raw.githubusercontent.com/patriciomvera/snake_box/'+m['revision']+'/checkpoints/q7-sq3-direct/'
def get(path):
    f=pkg/path; f.parent.mkdir(parents=True,exist_ok=True)
    subprocess.run(['curl','--proto','=https','--max-time','120','--retry','3','--retry-all-errors','-fsSL',base+path,'-o',str(f)],check=True)
    return f.read_bytes()
def digest(x): return hashlib.sha256(x).hexdigest()
orig=get('cases.json')
assert hashlib.sha1(b'blob '+str(len(orig)).encode()+b'\x00'+orig).hexdigest()==m['caseBlob']
full=json.loads(orig)
assert set(m['cases'])=={k for k in full if k.startswith('square5_delivery312')}
files=set()
for k in keys:
    c=full[k]; a=m['cases'][k]
    assert c['file']==a['source'] and c['sha256']==a['sha'] and c['subgoals']==a['subgoals'],k
    assert digest(''.join(m['ancestorSHA'][p]+'\n' for p in c['inputs']).encode())==a['ancestorDigest'],k
    files.add(c['file']);files.update(c['inputs'])
tools=['check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt']
files.update(tools)
def retrieve(path):
    data=get(path);h=digest(data)
    assert h==m['ancestorSHA'][path],path
    return path,h
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
    hashes=dict(ex.map(retrieve,sorted(files)))
# Header-only source was independently kernel-accepted on exact Lean4.33.1/Mathlib.
hd=m['header']
hp=pkg/'validated-header.lean'
url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+hd['sourceRef']+'/'+hd['sourcePath']
subprocess.run(['curl','--proto','=https','--retry','3','--retry-all-errors','-fsSL',url,'-o',str(hp)],check=True)
assert digest(hp.read_bytes())==hd['sourceSHA']
header=hp.read_text().split('\n#print axioms CertH5.Sinz.badCols_bound')[0]
assert digest(header.encode())==hd['headerSHA']
hp.unlink()
old='      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]\n      omega'
for k in keys:
    c=full[k]
    if k in m['repair']:
        a=m['repair'][k];f=pkg/c['file'];t=f.read_text()
        assert digest(f.read_bytes())==a['sourceSHA']
        first=t.index('\n')+1; end=t.index('\nnamespace C5Leaf\n')
        assert digest(t[first:end].encode())==hd['oldHeaderSHA']
        t=t[:first]+header+t[end:]
        if a['patch'] is not None:
            assert t.count(old)==1
            assert 'have hk : k ∈ ['+', '.join(map(str,a['bits']))+']' in t
            t=t.replace(old,a['patch'])
        f.write_bytes(t.encode())
        assert digest(f.read_bytes())==a['newSHA'] and len(f.read_bytes())<=512*1024
        hashes[c['file']]=a['newSHA'];c['sha256']=a['newSHA']
    if k in m['layerRepair']:
        import re
        a=m['layerRepair'][k];f=pkg/c['file'];t=f.read_text()
        assert digest(f.read_bytes())==a['oldSHA']
        pos='by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all'
        neg='by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢'
        lines=t.split('\n');changes=[]
        for j,line in enumerate(lines):
            if pos in line:
                z=re.search(r'jall \(\d+, (true|false), true\)',lines[j-1]);assert z
                layer=0 if z[1]=='true' else 1
                lines[j]=line.replace(pos,f'(C5Format.layer{layer}_iff s q i).mpr hs')
                changes.append(dict(line=j+1,kind='positive',layer=layer))
            elif neg in line:
                z=re.search(r'jall \(\d+, (true|false), false\)',line)
                if z is None:continue
                layer=0 if z[1]=='true' else 1
                lines[j]=line.replace(neg,f'(C5Format.layer{layer}_iff s q i).mp hl')
                changes.append(dict(line=j+1,kind='negative',layer=layer))
        t='\n'.join(lines);assert pos not in t and changes==a['changes']
        if changes:t=t.replace('\nnamespace C5Leaf\n',m['layerHelper']+'\nnamespace C5Leaf\n')
        f.write_bytes(t.encode())
        assert digest(f.read_bytes())==a['newSHA'] and len(f.read_bytes())==a['bytes']<=512*1024
        hashes[c['file']]=a['newSHA'];c['sha256']=a['newSHA']
    print('HF_PIN',k,c['sha256'],c['target'],flush=True)
(pkg/'cases.json').write_text(json.dumps({k:full[k] for k in keys},indent=2)+'\n')
hashes['cases.json']=digest((pkg/'cases.json').read_bytes())
(pkg/'SHA256SUMS').write_text(''.join(f'{h}  {p}\n' for p,h in sorted(hashes.items())))
(pkg/'keys.txt').write_text('\n'.join(keys)+'\n')
