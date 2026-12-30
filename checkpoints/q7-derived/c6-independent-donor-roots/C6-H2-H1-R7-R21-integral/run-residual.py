"""Single residual proof using pinned checker, guard, verified support and accepted H3.R1."""
import json,hashlib,os,sys,time,pathlib,tempfile,gzip,base64,subprocess,concurrent.futures,re
D=pathlib.Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
BASE='https://raw.githubusercontent.com/patriciomvera/snake_box/'
OLD='febff5b221cb1b423a617db1f89941d45e8522b2/checkpoints/q7-derived/c6-independent-donor-roots/R7-p056-whole-H3-v6c-provider-stage/'
NEW='5d180cddc5c8fddf3c0dde511a8f22741ca6eb03/checkpoints/q7-derived/c6-independent-donor-roots/C6-H2-H1-R7-R21-integral/'
def fetch(rel,pin=None):
    b=subprocess.check_output(['curl','-q','-fsSL','--proto','=https','--retry','3','--max-time','90',BASE+rel])
    if pin:assert H(b)==pin,rel
    return b
def pull(item):
    path,pin=item
    out=D/path
    out.parent.mkdir(parents=True,exist_ok=True)
    out.write_bytes(fetch(OLD+path,pin))
pins=json.loads(fetch(OLD+'WRAPPER-PINS.json','d12fc27d7b05293668e9abc5d7b21dde74726bea3e451204e39c91767a081040'))
with concurrent.futures.ThreadPoolExecutor(5)as e:list(e.map(pull,pins['files'].items()))
import importlib.util
spec=importlib.util.spec_from_file_location('provider',D/'provider.py')
m=importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
m.gate()
work=D/'work'
root=work/'oma'
root.mkdir(parents=True)
out=work/'receipts'
out.mkdir()
m.unpack((D/'SUPPORT-PARTS-MANIFEST.json').read_bytes(),lambda p:(D/p).read_bytes(),root)
plan=json.loads((D/'PHYSICAL-PLAN-IMPORTS.json').read_bytes())
prior=plan['importClosurePhysicalRootFirst']
assert len(prior)==13
parent='reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R4.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.lean'
psha='ca0405576e2d43324fc7c10a392aa668f2400d75adcd0d09af3c7d4cb670a465'
(root/parent).write_bytes(fetch('c129948cb9a185db59ad3511b3366e55e0356da9/checkpoints/q7-derived/c6-r7-independent-shared-ingress/R7-shared-balanced-p056-063-source-only/'+parent,psha))
raw=json.loads(fetch(NEW+'ACTIONS-RAW.json'))['sources']['18174377126']
b=base64.b64decode(raw['payload'],validate=True)
assert H(b)==raw['sha']
f=next(data for path,data in json.loads(gzip.decompress(b)) if path.endswith('/r7_p056_36/'))
v=json.loads(f['verdict.json'])
assert H(f['verdict.json'].encode())=='6820af7ca5185387109b8f6a7aeb580cd21e3cc4bb9be4208e2ab15205beba09' and H(f['tests/lineage.json'].encode())=='0fc9674b4c7702c1f456121631ddfba7789b50274157ffb3b7a8286de7a284f0'
assert v['verdict']=='accepted' and v['ok'] and v['file']==parent and 'OMA guard: ok' in v['log'] and len(v['hypotheses'])==4
assert json.loads(f['tests/lineage.json'])['sha256']==psha
assert set(re.split(r',\s*',re.search(r'depends on axioms:\s*\[([^\]]*)\]',v['log'])[1]))<={'propext','Classical.choice','Quot.sound'}
candidate='proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R4.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.lean'
src='1e28171b213db0113571132aa6eff2fc0988399133b4a116dd7073860bfc5a13'
b=fetch(NEW+'R7-p056-H3-R1-H1-v7.lean',src)
assert len(b)==526827 and b'sorry' not in b and b'native_decide' not in b
(root/'proofs').mkdir(exist_ok=True)
(root/candidate).write_bytes(b)
mod='OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1'
physical=[dict(module=mod,path=parent,sha256=psha)]+prior
assert all(H((root/x['path']).read_bytes())==x['sha256'] for x in physical)
assert H((root/'tools/check.sh').read_bytes())=='abdf1a2f5d7f981c146e1ac3b7576aaccc53c746022b068c4ee096ae6cb8e7b1'
assert H((root/'tools/lint.py').read_bytes())=='a96b6f5b5b11804f68b2adcabd533e7a468b22a656eaeebee992ddc023c2be65'
m.ENV['OMA_LINT_BASE_FILES']=str(root/'BASE-PATHS.txt')
(out/'candidate').write_text(candidate+'\n')
(out/'identifier').write_text(candidate[7:-5]+'\n')
m.invoke(['bash','tools/check.sh',candidate,str(out/'lint.json'),'--batch-lint-only'],root)
l=json.loads((out/'lint.json').read_bytes())
assert l['ok'] and l['type']=='step' and l['file']==candidate and l['theorem']=='OMA.solution' and l['imports']==mod and l['prerequisite']==parent and l['target']=='OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1'
st=work/'stage'
(st/'OMAReductions').mkdir(parents=True)
(st/'OMAStatements').mkdir()
for x in physical:(st/(x['module'].replace('.','/')+'.lean')).write_bytes((root/x['path']).read_bytes())
with (out/'ancestors.json').open('wb')as target:m.invoke(['python3','-I','tools/lint.py','--merged',str(st),mod],root,stdout=target)
check=json.loads((out/'ancestors.json').read_bytes())
assert check['ok'] and len(check['checked'])==14
ordered=[x['sha256'] for x in reversed(physical[:10])]
assert ordered==[x['sha256'] for x in json.loads((D/'EXACT-WHOLE-AUDIT.json').read_bytes())['orderedInputs']]+[psha]
(out/'lineage.json').write_text(json.dumps(dict(sha256=src,checker=m.CHECKER,ordered=ordered,physical=physical),indent=1))
print('RESIDUAL_GATE_OK',src,14,ordered,flush=True)
m.warm(work)
print('RESIDUAL_BEGIN',time.time(),flush=True)
result=1
try:
    with (out/'check.log').open('wb')as log:
        result=m.invoke(['python3','-I',str(D/'native-memory-guard.py'),'/usr/bin/time','-v','-o',str(out/'metrics.txt'),'timeout','--kill-after=10s','1800','bash','tools/check.sh',candidate,str(out/'verdict.json')],root,check=False,stdout=log,stderr=subprocess.STDOUT).returncode
    assert H((root/candidate).read_bytes())==src
    if result==0:
        verdict=json.loads((out/'verdict.json').read_bytes())
        assert verdict['ok'] and verdict['verdict']=='accepted' and 'OMA guard: ok' in verdict['log']
        assert all(verdict.get(k)==l.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
        ax=re.search(r"'OMA.solution' depends on axioms:\s*\[([^\]]*)\]",verdict['log'])
        assert ax and set(re.split(r',\s*',ax[1]))<={'propext','Classical.choice','Quot.sound',''}
        print('RESIDUAL_ACCEPTED',src,flush=True)
finally:
    for name in ['metrics.txt','check.log','verdict.json']:
        if (out/name).exists():print(name,(out/name).read_text()[:2000],flush=True)
    (out/'checked.sha256').write_text(''.join(H(p.read_bytes())+'  '+p.name+'\n' for p in sorted(out.iterdir()) if p.is_file()))
    m.invoke(['python3','-I',str(D/'emit-hf-bundle.py'),str(out),str(result)],work)
sys.exit(result)
