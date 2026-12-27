#!/usr/bin/env python3
"""Pack a complete existing indexed proof subtree without changing its mathematical statements.
Inputs: V4 checkout package directory, exact root manifest JSON, validated header source, root group, output .lean.
The only transformations are removal of redundant exact imports/header, reversible symbol names, and already verified
header + deterministic exact mask proof-body conversion. No solver/search/checker changes.
"""
import argparse,hashlib,json,pathlib,re
def H(s):return hashlib.sha256(s.encode() if isinstance(s,str) else s).hexdigest()
def patch_block(s,bits):
    old='      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]\n      omega'
    assert len(bits)>1 and s.count(old)==1 and 'have hk : k ∈ ['+', '.join(map(str,bits))+']' in s
    expr=' ||| '.join([f'(2 ^ {bits[0]} : Nat)']+[f'2 ^ {b}' for b in bits[1:]])
    p='      change ('+expr+').testBit k = false\n'+'\n'.join(f'      have h{b} : (2 ^ {b} : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)' for b in bits)+'\n      rw ['+', '.join(['Nat.testBit_or']*(len(bits)-1)+[f'h{b}' for b in bits])+']\n      rfl'
    return s.replace(old,p)
def rename(s,m):
    for a,b in sorted(m.items(),key=lambda z:-len(z[0])):
        s=re.sub(re.escape(a)+r'(?![A-Za-z0-9_])',lambda _:b,s)
    return s
def ns(c):return 'OMA.R_'+pathlib.Path(c['file']).stem.replace('.','_')
def pack(v4,manifest,headerfile,key):
    m=json.loads(manifest.read_bytes());raw=(v4/'cases.json').read_bytes()
    assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\x00'+raw).hexdigest()==m['caseBlob']
    cases=json.loads(raw);allowed=set(x for a in m['shards'] for x in a)
    seen=[]
    def walk(k):
        assert k in allowed and k not in seen and k not in m['excluded'],k
        seen.append(k);c=cases[k];a=m['cases'][k]
        assert c['file']==a['source'] and c['sha256']==a['sha'] and c['subgoals']==a['subgoals']
        assert H(''.join(m['ancestorSHA'][p]+'\n' for p in c['inputs']))==a['ancestorDigest']
        for i in range(1,c['subgoals']+1):walk(k+str(i))
    walk(key)
    assert set(seen)=={k for k in m['cases'] if k.startswith(key)}
    pre=headerfile.read_bytes();assert H(pre)==m['header']['sourceSHA']
    fixed_header=pre.decode().split('\n#print axioms CertH5.Sinz.badCols_bound')[0]
    assert H(fixed_header)==m['header']['headerSHA']
    src={}
    for k in seen:
        c=cases[k];s=(v4/c['file']).read_bytes().decode();assert H(s)==c['sha256']
        if c['subgoals']==0:
            q=m['repair'][k];assert H(s)==q['sourceSHA']
            first=s.index('\n')+1;end=s.index('\nnamespace C5Leaf\n')
            if q['headerRepair']:
                assert H(s[first:end])==m['header']['oldHeaderSHA'];s=s[:first]+fixed_header+s[end:]
            if q['bits']:s=patch_block(s,q['bits'])
            assert H(s)==q['newSHA']
        src[k]=s
    reds=sorted([k for k in seen if cases[k]['subgoals']],key=lambda k:(len(k),k))
    leaves=sorted([k for k in seen if not cases[k]['subgoals']])
    assert reds and leaves
    root=cases[key];prefix='Packed'+m['root'];nsmap={ns(cases[k]):prefix+'.R'+str(i) for i,k in enumerate(reds)};leafmap={};prov=[]
    # Every shared header byte (excluding each leaf's own ancestor import) must be identical.
    first=src[leaves[0]].index('\n')+1;end=src[leaves[0]].index('\nnamespace C5Leaf\n')
    h=src[leaves[0]][first:end]
    for k in leaves:
        s=src[k];assert s[s.index('\n')+1:s.index('\nnamespace C5Leaf\n')]==h
    if m['repair'][leaves[0]]['headerRepair']:assert H(h)==m['header']['headerSHA']
    assert h.startswith('import Mathlib\n')
    out='\n'.join(src[key].split('\n')[:2])+'\n\n'+h.removeprefix('import Mathlib\n')+'\n'
    for k in reds:
        s=src[k];body=re.sub(r'^import [^\n]+\nimport Mathlib\n','',s,count=1)
        packed=rename(body,nsmap);assert rename(packed,{v:k for k,v in nsmap.items()})==body
        out+=packed+'\n';prov.append(dict(group=k,type='reduction',sourceSHA=H(s),originalBodySHA=H(body),packedBodySHA=H(packed),reverseExact=True))
    for i,k in enumerate(leaves):
        s=src[k];tail=s[s.index('\nnamespace C5Leaf\n'):]
        mp={**nsmap,'C5Leaf':prefix+'.L'+str(i)+'Data','OMA.solution':prefix+'.L'+str(i)+'Proof'}
        packed=rename(tail,mp);assert rename(packed,{v:k for k,v in mp.items()})==tail
        leafmap[k]=mp['OMA.solution'];out+=packed+'\n'
        prov.append(dict(group=k,type='terminal',sourceSHA=H(s),originalTailSHA=H(tail),packedTailSHA=H(packed),reverseExact=True,renames={'C5Leaf':mp['C5Leaf'],'OMA.solution':mp['OMA.solution']}))
    def expr(k):
        if k in leafmap:return leafmap[k]
        return '('+nsmap[ns(cases[k])]+'.main '+' '.join(expr(k+str(i)) for i in range(1,cases[k]['subgoals']+1))+')'
    p=root['target'].rfind('.H');goal='OMA.R_'+root['target'][:p].replace('.','_')+root['target'][p:]
    out+='\ntheorem OMA.solution : '+goal+' :=\n  '+expr(key)+'\n'
    assert out.count('theorem OMA.solution')==1
    report=dict(key=key,caseTarget=root['target'],exactGoal=goal,originalNodes=len(seen),internal=len(reds),terminals=len(leaves),bytes=len(out.encode()),sha256=H(out),sharedHeaderSHA=H(h),headerReceipt=m['header']['receipt'],sourceRevision=m['revision'],nsmap=nsmap,leafMap=leafmap,prov=prov,finalExpression=expr(key),inputs=root['inputs'])
    assert report['bytes']<=512*1024,report
    return out,report
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('v4',type=pathlib.Path);p.add_argument('manifest',type=pathlib.Path);p.add_argument('header',type=pathlib.Path);p.add_argument('group');p.add_argument('out',type=pathlib.Path);p.add_argument('--expected');a=p.parse_args()
    out,report=pack(a.v4,a.manifest,a.header,a.group)
    if a.expected:assert report['sha256']==a.expected
    a.out.write_bytes(out.encode());a.out.with_suffix('.provenance.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
