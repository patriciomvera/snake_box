"""Negative import test only. Never use lint-only controls as proof receipts."""
import runpy,pathlib
globals().update({k:v for k,v in runpy.run_path(str(pathlib.Path(__file__).with_name('warm.py'))).items() if not k.startswith('__')})
def prepare():
    import importlib.util
    spec=importlib.util.spec_from_file_location('provider',support/'provider.py')
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod.gate()
    base=work/'base'
    sm=mod.unpack((support/'SUPPORT-PARTS-MANIFEST.json').read_bytes(),lambda p:(support/p).read_bytes(),base)
    keep=J(support/'PHYSICAL-PLAN-IMPORTS.json')['importClosurePhysicalRootFirst'][-4:]
    for x in sm['members']:
        if x['path'].startswith('reductions/') and x['path'] not in [a['path'] for a in keep]:
            (base/x['path']).unlink()
    assert H((base/'tools/check.sh').read_bytes())=='abdf1a2f5d7f981c146e1ac3b7576aaccc53c746022b068c4ee096ae6cb8e7b1'
    assert H((base/'tools/lint.py').read_bytes())=='a96b6f5b5b11804f68b2adcabd533e7a468b22a656eaeebee992ddc023c2be65'
    assert (base/'BASE-PATHS.txt').read_bytes()==b''

    return base
base=prepare()
src30=json.loads(raw('f203ee122a29253ae9be71f0b7c191a58537f60d','checkpoints/q7-derived/c6-independent-donor-roots/C6-H2-H1-R7-R21-integral/C6-H2-H1-ORIGINAL-30-SEAL.json'))
rev,source=src30['original']['reduction'][0].split(':')
verdict=json.loads(raw(rev,source,src30['original']['reduction'][2]))
assert verdict['verdict']=='accepted' and verdict['ok'] and src30['original']['closed']
old=verdict['problem']
a='SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1'
newsrc=raw('febff5b221cb1b423a617db1f89941d45e8522b2','checkpoints/q7-derived/c6-triangle-whole/'+rows[a][4],rows[a][0])
put(base,'reductions/'+a+'.lean',newsrc)
for k,pin in known.items():
    if not a.startswith(k+'.H'):continue
    path=rows[k][4] if k in rows else 'G25-upper-p168-175-v6-math-handoff/parents/'+k+'.lean'
    put(base,'reductions/'+k+'.lean',raw('febff5b221cb1b423a617db1f89941d45e8522b2','checkpoints/q7-derived/c6-triangle-whole/'+path,pin))
def mod(s):return 'R_'+s.replace('.','_')
env=dict(os.environ,OMA_LINT_BASE_FILES=str(base/'BASE-PATHS.txt'),OMA_LINT_MERGED='1')
report=[]
for i,g in enumerate(['R7','R21'],1):
    donor=src30['donors'][g]
    t=a+'.H'+str(i)
    assert t in holes and donor['closed'] and not donor['holes']
    assert donor['root'].rsplit('.R',1)[0]==old+'.H'+str(i+1)
    wanted=newsrc.decode().split('def H'+str(i)+' : Prop :=')[1].split('\ndef ')[0].split('\ntheorem ')[0].strip()
    assert wanted==verdict['hypotheses'][i].strip()
    path='proofs/'+t+'.lean'
    tests=[]
    for extra in ['', 'import OMAReductions.'+mod(old)+'\n']:
        probe='import OMAReductions.'+mod(a)+'\n'+extra+'import Mathlib\ntheorem OMA.solution : OMA.'+mod(a)+'.H'+str(i)+' := by assumption\n'
        (base/'proofs').mkdir(exist_ok=True)
        (base/path).write_text(probe)
        out=work/'test.json'
        c=subprocess.run(['bash','tools/check.sh',path,out,'--batch-lint-only'],cwd=base,env=env)
        v=J(out);print('TEST',v.get('errors'),v.get('problem'),v.get('prerequisite'))
        if not extra:
            assert v['ok'] and v['problem']==t and v['prerequisite']=='reductions/'+a+'.lean'
        else:
            assert not v['ok'] and any('only Mathlib' in e for e in v['errors'])
        tests.append(dict(extra=extra,ok=v['ok'],errors=v['errors']))
        (base/path).unlink()
    report.append(dict(donor=g,sourceTarget=donor['root'].rsplit('.R',1)[0],sourceDigest=donor['digest'],sourceSeal=donor['sealSHA256'],destination=t,sourceParent=src30['original']['reduction'][1],destinationParent=rows[a][0],trimmedPropositionSHA256=H(wanted.encode()),staticSyntaxOnly=tests))
print('BINDINGS',json.dumps(report))
