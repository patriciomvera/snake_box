from pathlib import Path
import hashlib,json,urllib.request,re
p=json.load(open('sole0052-fallback-plan.json'));ref='7e6726f9806bb16e7f5cd689fba1ce8f8210222f';prefix='checkpoints/juanito-c5-c7/c7/tripleA/pending_unverified_v1/'
raw=urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+prefix+'LOCAL_CLAIMS.json',timeout=60).read();j=json.loads(raw);res=[x['target']if isinstance(x,dict)else x for x in j['local_active_or_reserved']];t=p['cases']['repair_0052_00_00']['target'];assert 'tripa_0052'in j['excluded_kai_hf_priority8']['keys'] and not set([t])&(set(j['accepted'])|set(res))
keys=p['shards']['sole0052fallback'];assert len(keys)==9
p.update(schema='q7-triplea-sole0052-fallback-hf3-v1',shards={'shard_left':keys[:3],'shard_middle':keys[3:6],'shard_right':keys[6:]},claims_ref=ref,claims_path=prefix+'LOCAL_CLAIMS.json',claims_sha256=hashlib.sha256(raw).hexdigest(),excluded_accepted=j['accepted'],excluded_reserved=res)
p['dependency_policy']='Cross-shard genuine ancestor source is staged and kernel compiled by unchanged checker; no acceptance or credit for any ancestor or full parent without its own successful exact receipt. Each named node dispatched once.'
p['thread_transport_policy']=json.load(open('hf-0052-j1-plan.json'))['thread_transport_policy']
b=(json.dumps(p,indent=2)+'\n').encode();Path('hf-0052-fallback3-plan.json').write_bytes(b);sha=hashlib.sha256(b).hexdigest()
s=Path('run-triplea-hf0052-j1.sh').read_text()
# Exact normal fallback source staging Python block; replace original direct-leaf-only staging code.
a=s.index("<<'PY'\n")+len("<<'PY'\n");z=s.index('\nPY\n',a)
q=Path('run-triplea-sole0052-fallback.sh').read_text();aa=q.index("<<'PY'\n")+len("<<'PY'\n");zz=q.index('\nPY\n',aa);block=q[aa:zz]
block=block.replace('ab7a2f7a9f85f93fa2248175a58a537104b51b899ca2bad1a3c0be3e4dc797d1',sha).replace('q7-triplea-sole0052-fallback-activation-v1','q7-triplea-sole0052-fallback-hf3-v1')
block=block.replace("set(G)=={'sole0052fallback'}","G=="+repr(p['shards']))
old="for i,key in enumerate(keys):\n assert all(f0 not in byfile or next(k for k,v in C.items()if v['file']==f0) in keys[:i] for f0 in C[key]['inputs'])"
new="for i,key in enumerate(keys):\n for f0 in C[key]['inputs']:\n  if f0 in byfile:\n   ancestor=next(k for k,v in C.items()if v['file']==f0);assert ancestor in flat and flat.index(ancestor)<flat.index(key)\n   if ancestor in keys:assert ancestor in keys[:i]"
assert old in block;block=block.replace(old,new)
# Verify the exact user-team claim exclusion snapshot, in addition to source-only pins.
needle="tools={'check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt'}"
claims="""claims_url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+p['claims_ref']+'/'+p['claims_path']
claims_file=pkg/'source-claims.json';subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',claims_url,'-o',str(claims_file)],check=True)
cb=claims_file.read_bytes();assert sha(cb)==p['claims_sha256'];claims=json.loads(cb)
assert 'tripa_0052' in claims['excluded_kai_hf_priority8']['keys']
reserved={x['target'] if isinstance(x,dict) else x for x in claims['local_active_or_reserved']};assert reserved==set(p['excluded_reserved']) and set(claims['accepted'])==set(p['excluded_accepted'])
assert not {p['cases']['repair_0052_00_00']['target']} &(reserved|set(claims['accepted']))
"""
assert needle in block;block=block.replace(needle,claims+needle)
# Include claim metadata in exact staged checksum.
block=block.replace("hashes['cases.json']=sha((pkg/'cases.json').read_bytes())","hashes['cases.json']=sha((pkg/'cases.json').read_bytes());hashes['source-claims.json']=p['claims_sha256']")
s=s[:a]+block+s[z:]
# Existing production shell retains native32 + stock -j1 + offline adapter + raw receipt behavior unchanged.
Path('run-triplea-hf0052-fallback3.sh').write_text(s)
print(sha,hashlib.sha256(s.encode()).hexdigest())
