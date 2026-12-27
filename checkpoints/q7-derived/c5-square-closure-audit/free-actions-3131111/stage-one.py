#!/usr/bin/env python3
# Exact required six light C5 gates; this stages one checker package only.
import concurrent.futures, hashlib, json,pathlib,subprocess,sys
BASE='https://raw.githubusercontent.com/patriciomvera/snake_box/'
REF='8388a372ad662294878b5cfef24d79e5e2f9d30e'; PATH='checkpoints/q7-derived/c5-square-closure-audit/free-actions-3131111/manifest.json'; SHA='2ca84ec5ea7a78df455f96970b55d85380dcda76248e7cc668e5a05a3b5aa47a'
def sha(b):return hashlib.sha256(b).hexdigest()
def get(url,path,h):
    path=pathlib.Path(path); path.parent.mkdir(parents=True,exist_ok=True)
    subprocess.run(['curl','--proto','=https','--retry','3','--retry-all-errors','--max-time','120','-fsSL',url,'-o',str(path)],check=True)
    b=path.read_bytes();assert sha(b)==h,(str(path),sha(b),h)
    return b
key,pkg=sys.argv[1],pathlib.Path(sys.argv[2]);pkg.mkdir(parents=True,exist_ok=False)
mf=json.loads(get(BASE+REF+'/'+PATH,pkg.parent/'closure-manifest.json',SHA))
assert key in mf['requiredNewExactKeys'] and key not in mf['existingAccepted'] and len(mf['requiredNewExactKeys'])==6
c=dict(mf['cases'][key]);candidate=c.pop('candidate');orig=c.pop('originalSHA');digest=c.pop('ancestorDigest')
assert c['sha256']==orig and sha(''.join(mf['orderedAncestorSHA'][p]+'\n' for p in c['inputs']).encode())==digest
files=set(c['inputs'])|{'check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt'}
base=BASE+mf['revision']+'/checkpoints/q7-sq3-direct/'
def fetch(p):
    h=mf['orderedAncestorSHA'][p];get(base+p,pkg/p,h);return p,h
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex: hashes=dict(ex.map(fetch,sorted(files)))
b=get(BASE+candidate['ref']+'/'+candidate['path'],pkg/c['file'],candidate['sha'])
assert len(b)==candidate['bytes']<=512*1024
if 'blob' in candidate: assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()==candidate['blob']
c['sha256']=candidate['sha'];hashes[c['file']]=c['sha256']
(pkg/'cases.json').write_bytes((json.dumps({key:c},indent=2)+'\n').encode())
hashes['cases.json']=sha((pkg/'cases.json').read_bytes())
(pkg/'SHA256SUMS').write_bytes(''.join(h+'  '+p+'\n' for p,h in sorted(hashes.items())).encode())
print('Q7_PIN',key,c['sha256'],c['target'])
