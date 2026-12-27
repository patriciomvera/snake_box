#!/usr/bin/env python3
# Exact one-case staging for genuine shared-root314 lineage. No checker modifications.
import concurrent.futures,hashlib,json,pathlib,subprocess,sys,shutil
BASE='https://raw.githubusercontent.com/patriciomvera/snake_box/'
REF='187c7f06323d574be54a0959fbd3324013678c18'; PATH='checkpoints/q7-derived/c5-square-closure-audit/free-actions-314-remainder/manifest.json'; SHA='392c6a2604a599fb907d2185858e8743ccbdb72117e62626a227a2383797a318'
def sha(b):return hashlib.sha256(b).hexdigest()
def get(url,path,h=None):
    path=pathlib.Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    subprocess.run(['curl','--proto','=https','--retry','3','--retry-all-errors','--max-time','120','-fsSL',url,'-o',str(path)],check=True)
    b=path.read_bytes()
    if h is not None: assert sha(b)==h,(str(path),sha(b),h)
    return b
def pinned(x,path):return get(BASE+x['ref']+'/'+x['path'],path,x['sha'])
key,pkg=sys.argv[1],pathlib.Path(sys.argv[2]);pkg.mkdir(parents=True,exist_ok=False)
outer=json.loads(get(BASE+REF+'/'+PATH,pkg.parent/'closure-manifest.json',SHA))
assert key in outer['requiredNewExactKeys'] and key not in outer['existingAccepted'] and key not in outer['currentlyActive']['keys'] and len(outer['requiredNewExactKeys'])==40
mp=pkg.parent/'root314-manifest.json';m=json.loads(pinned(outer['root314Manifest'],mp))
assert m['root']=='314' and key not in m['excluded'] and m['shared']['root']==outer['actualRoot']
if key in outer['directPacked']:
    stage=pkg.parent/'stage-packed-shard.py';pinned(outer['stagePacked'],stage)
    work=pkg.parent/'packed-stage'
    subprocess.run(['python3','-B',str(stage),'314',str(work),key],check=True)
    pkg.rmdir();shutil.move(str(work/'pkg'),str(pkg))
    c=json.loads((pkg/'cases.json').read_bytes())[key];info=outer['caseInfo'][key]
    assert c['target']==info['target'] and c['subgoals']==0 and c['sha256']==info['actualSourceSHA']
    assert sha((pkg/c['file']).read_bytes())==c['sha256']
    hashes={p:sha((pkg/p).read_bytes()) for p in c['inputs']}
    assert sha(''.join(hashes[p]+'\n' for p in c['inputs']).encode())==info['actualAncestorDigest']
    subprocess.run(['sha256sum','-c','SHA256SUMS'],cwd=pkg,check=True)
    print('Q7_PIN',key,c['sha256'],c['target'],flush=True)
    raise SystemExit(0)
base=BASE+m['revision']+'/checkpoints/q7-sq3-direct/'
orig=get(base+'cases.json',pkg.parent/'v4-cases.json')
assert hashlib.sha1(b'blob '+str(len(orig)).encode()+b'\x00'+orig).hexdigest()==m['caseBlob']
allcases=json.loads(orig);c=allcases[key];a=m['cases'][key]
assert (c['file'],c['sha256'],c['subgoals'])==(a['source'],a['sha'],a['subgoals'])
assert sha(''.join(m['ancestorSHA'][p]+'\n' for p in c['inputs']).encode())==a['ancestorDigest']
files=set(c['inputs'])|{c['file'],'check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt'}
def retrieve(p):
    h=m['ancestorSHA'][p];get(base+p,pkg/p,h);return p,h
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:hashes=dict(ex.map(retrieve,sorted(files)))
ar=m['shared']['root'];f=pkg/ar['file'];assert sha(f.read_bytes())==ar['oldSHA']
get(BASE+ar['sourceRef']+'/'+ar['path'],f,ar['newSHA']);hashes[ar['file']]=ar['newSHA']
assert sha(''.join(hashes[p]+'\n' for p in c['inputs']).encode())==a['actualAncestorDigest']==outer['caseInfo'][key]['actualAncestorDigest']
if key in m['fastCandidates']:
    z=m['fastCandidates'][key];f=pkg/c['file'];assert sha(f.read_bytes())==z['sourceOriginal']
    converter=pkg.parent/'convert-existing-store4-shared.mjs';pinned(outer['converter'],converter)
    tmp=pkg.parent/'converted.lean';aud=pkg.parent/'converted.audit.json'
    subprocess.run(['node',str(converter),str(mp),key,str(f),str(tmp),str(aud)],check=True)
    assert json.loads(aud.read_bytes())==z
    b=tmp.read_bytes();assert sha(b)==z['source'] and len(b)==z['bytes']<=512*1024
    f.write_bytes(b);c['sha256']=z['source'];hashes[c['file']]=z['source']
assert c['sha256']==a['actualSourceSHA']==outer['caseInfo'][key]['actualSourceSHA']
(pkg/'cases.json').write_bytes((json.dumps({key:c},indent=2)+'\n').encode())
hashes['cases.json']=sha((pkg/'cases.json').read_bytes())
(pkg/'SHA256SUMS').write_bytes(''.join(h+'  '+p+'\n' for p,h in sorted(hashes.items())).encode())
print('Q7_PIN',key,c['sha256'],c['target'])
