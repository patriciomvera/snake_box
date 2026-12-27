#!/usr/bin/env python3
"""Materialize exact source-only checker package for one explicitly selected disjoint packed shard.
No SAT, no Lean work, no checker edits, no credentials. Plan is a snapshot; re-audit current accepted/live
keys externally before use. This tool NEVER launches a job."""
import concurrent.futures, hashlib, json, pathlib, shutil, subprocess, sys
PINS=json.loads("{\"p\":{\"32\":{\"ref\":\"0faeb7fd2f2de9d2175d59da62c353883072527d\",\"path\":\"checkpoints/q7-derived/c5-square-closure-audit/root32-store4-format/full-root32-manifest.json\",\"sha\":\"69a266688e6a0c3793b5323eeed8225ffcc47c0466b05dc838a941a1671764f5\",\"root\":\"32\",\"caseCount\":419,\"fastCount\":210},\"33\":{\"ref\":\"63a1dd25a90b18ac381aaa76328db2a1038b734b\",\"path\":\"checkpoints/q7-derived/c5-square-closure-audit/original-root33-source-manifest.json\",\"sha\":\"ddf9cdf29d6ac4ba76b9dbe1adeaee78c7fce16d05c6c1425eab092959dd5d84\",\"root\":\"33\",\"caseCount\":939,\"fastCount\":0},\"34\":{\"ref\":\"e0a19ffc68737a3a02b44ea399c00476d418e7bb\",\"path\":\"checkpoints/q7-derived/c5-square-closure-audit/root34-store4-format/full-root34-manifest.json\",\"sha\":\"8b12f0a5c1e2b39ec1873d98c3b1cad5b6906917eec995b456274cffedfb908c\",\"root\":\"34\",\"caseCount\":369,\"fastCount\":185},\"312\":{\"ref\":\"6132adacadd715f22fe6af2aef56ac875a11a2ce\",\"path\":\"checkpoints/q7-derived/c5-square-closure-audit/root312-store4-format/full-unassigned-root312-manifest.json\",\"sha\":\"cf793885f96403fb60f43e8946ebcc4faba40e0b53fd36fd4d42ff2ea008459e\",\"root\":\"312\",\"caseCount\":157,\"fastCount\":59},\"313\":{\"ref\":\"301d228687310361face2194f4599d47ab9fe12e\",\"path\":\"checkpoints/q7-derived/c5-square-closure-audit/root313-store4-format/full-root313-nonoverlap-manifest.json\",\"sha\":\"fd18cfb326468e0e346707a9fd9702718d24ad05d9c2d1f33d4d5e53a103f0e8\",\"root\":\"313\",\"caseCount\":193,\"fastCount\":84},\"314\":{\"ref\":\"549d4737372a18b1c1163f380ae04723729a8080\",\"path\":\"checkpoints/q7-derived/c5-square-closure-audit/root314-shared-theorem-variant/dead-shards2-5-6-store4/manifest.json\",\"sha\":\"88c03433716bf390a1b5ea5be5fff57f5fe020ac7ebc11913fa7ccde3587e1f0\",\"root\":\"314\",\"caseCount\":173,\"fastCount\":34},\"root33Audit\":{\"ref\":\"5be273c07c080c6e38da130fc7154cc521360bab\",\"path\":\"checkpoints/q7-derived/c5-square-closure-audit/root33-store4-format/full-root33-conversion-audit.json\",\"sha\":\"4ee008c0dbae531d8814e29b1cc466a5d0bd48982b2afe52a10a40ce765e15b5\",\"root\":\"33\",\"caseCount\":0,\"fastCount\":470}},\"plan\":{\"ref\":\"207e757c9acf457c972b4f11b1b6e265b0aeefd9\",\"path\":\"checkpoints/q7-derived/c5-square-closure-audit/shared-root-bank-packing/FULL-OLD-TREE-REPLACEMENT-PLAN-v4.json\",\"sha\":\"d41af3c36ffe1dd28bb89a7c7f72ddb5969763542fb58284ba1b4ea0cea44119\"},\"packer\":{\"ref\":\"f89928de0318e8baf2249c5b37ccc0375af4af59\",\"path\":\"checkpoints/q7-derived/c5-square-closure-audit/shared-root-bank-packing/pack-existing-subtree.mjs\",\"sha\":\"565b546e32b92b220f20dd2f8368520eb18c64bb3522fc6b5a9c2251e6ee451b\"}}")
BASE='https://raw.githubusercontent.com/patriciomvera/snake_box/'
def sha(b): return hashlib.sha256(b).hexdigest()
def get(url, path, expected=None):
    path=pathlib.Path(path); path.parent.mkdir(parents=True,exist_ok=True)
    if not path.exists():
        subprocess.run(['curl','--proto','=https','--max-time','120','--retry','3','--retry-all-errors','-fsSL',url,'-o',str(path)],check=True)
    b=path.read_bytes()
    if expected is not None and sha(b)!=expected: raise ValueError('checksum '+str(path))
    return b
def pinned(item,path):
    return get(BASE+item['ref']+'/'+item['path'],path,item['sha'])
def checked_case(full,m,key):
    c=full[key]; x=m['cases'][key]
    if (c['file'],c['sha256'],c['subgoals'])!=(x['source'],x['sha'],x['subgoals']): raise ValueError('case identity '+key)
    if sha(''.join(m['ancestorSHA'][p]+'\n' for p in c['inputs']).encode())!=x['ancestorDigest']: raise ValueError('old ancestry '+key)
    if m['root']=='314' and sha(''.join(m['actualAncestorSHA'][p]+'\n' for p in c['inputs']).encode())!=x['actualAncestorDigest']: raise ValueError('actual ancestry '+key)
    return c
def main():
    if len(sys.argv)<4: raise SystemExit('usage: stage-packed-shard.py ROOT NEW_DIRECTORY exact_group [exact_group ...]')
    root,dest,keys=sys.argv[1],pathlib.Path(sys.argv[2]),sys.argv[3:]
    if root not in ('312','313','314','32','33','34') or len(keys)!=len(set(keys)): raise ValueError('arguments')
    dest.mkdir(parents=False,exist_ok=False)
    raw=dest/'v4';pkg=dest/'pkg';proofmeta=dest/'proofmeta';pkg.mkdir();proofmeta.mkdir()
    planfile=dest/'plan.json';plan=json.loads(pinned(PINS['plan'],planfile))
    manifest=dest/'manifest.json';m=json.loads(pinned(PINS['p'][root],manifest))
    if m['root']!=root: raise ValueError('root manifest')
    conv33=dest/'conversion33.json'
    if root=='33': pinned(PINS['p']['root33Audit'],conv33)
    packer=dest/'pack-existing-subtree.mjs';pinned(PINS['packer'],packer)
    blocked=set(plan['acceptedKeys'])|set(plan['activeKeys'])|set(plan.get('directDischargedKeys',[]))
    seen=set()
    for k in keys:
        g=plan['groups'][k]
        if g['root']!=root or g['bytes']>524288 or g['ops']>65000 or set(g['nodes'])&(blocked|seen): raise ValueError('overlap/size '+k)
        seen.update(g['nodes'])
    sourcebase=BASE+m['revision']+'/checkpoints/q7-sq3-direct/'
    casesraw=get(sourcebase+'cases.json',raw/'cases.json')
    if hashlib.sha1(b'blob '+str(len(casesraw)).encode()+b'\x00'+casesraw).hexdigest()!=m['caseBlob']: raise ValueError('original case blob')
    full=json.loads(casesraw)
    node_sources={checked_case(full,m,k)['file'] for k in seen}
    upstream={p for k in keys for p in checked_case(full,m,k)['inputs']}
    tools=set(['check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt'])
    files=node_sources|upstream|tools
    def retrieve(p): get(sourcebase+p,raw/p,m['ancestorSHA'][p])
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool: list(pool.map(retrieve,sorted(files)))
    hashes={}
    for p in sorted(upstream|tools):
        out=pkg/p;out.parent.mkdir(parents=True,exist_ok=True)
        b=(raw/p).read_bytes()
        if root=='314' and p==m['shared']['root']['file']:
            x=m['shared']['root']
            if sha(b)!=x['oldSHA']: raise ValueError('changed ancestor old SHA')
            b=get(BASE+x['sourceRef']+'/'+x['path'],dest/'accepted-root314.lean',x['newSHA'])
        expected=(m.get('actualAncestorSHA') or m['ancestorSHA'])[p]
        if sha(b)!=expected: raise ValueError('actual staging SHA '+p)
        out.write_bytes(b);hashes[p]=sha(b)
    candidates={}
    for k in keys:
        c=dict(checked_case(full,m,k));g=plan['groups'][k]
        c['file']='proofs/'+c['target']+'.lean';c['sha256']=g['sourceSHA'];c['subgoals']=0
        target=pkg/c['file'];target.parent.mkdir(parents=True,exist_ok=True)
        args=['node',str(packer),str(raw),str(manifest),str(planfile),k,str(target),str(proofmeta/(k+'.json'))]
        if root=='33': args.append(str(conv33))
        subprocess.run(args,check=True)
        b=target.read_bytes()
        if len(b)!=g['bytes'] or sha(b)!=g['sourceSHA']: raise ValueError('packed identity '+k)
        candidates[k]=c;hashes[c['file']]=sha(b)
        print('PACKED',k,len(g['nodes']),len(b),g['ops'],sha(b),flush=True)
    (pkg/'cases.json').write_bytes((json.dumps(candidates,indent=2)+'\n').encode())
    hashes['cases.json']=sha((pkg/'cases.json').read_bytes())
    (pkg/'SHA256SUMS').write_bytes(''.join(h+'  '+p+'\n' for p,h in sorted(hashes.items())).encode())
    (pkg/'keys.txt').write_bytes(('\n'.join(keys)+'\n').encode())
    (dest/'PACKED-COVERAGE.json').write_text(json.dumps(dict(plan=PINS['plan'],root=root,keys=keys,coveredOldNodes=sorted(seen),sourceFiles={k:c['sha256'] for k,c in candidates.items()},status='source-only, checker pending'),indent=2)+'\n')
    print('Prepared exact checker package, no checker executed',pkg)
if __name__=='__main__': main()
