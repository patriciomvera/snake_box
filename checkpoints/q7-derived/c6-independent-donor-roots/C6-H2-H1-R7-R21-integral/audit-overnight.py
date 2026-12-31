from pathlib import Path
import hashlib,base64,gzip,json,os,zipfile,io,subprocess,runpy,contextlib
D=Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
A=[["nested","R7p104",52921918043,18314085369,"e7eb8747dbaa2507f979b0eb2176ef83f1fe6d9b0202ca6a141d01642efe3ecd"],["sets","R7p136",52908657567,18314419260,"61e1f9ed1c0b5dfc2c71cf07cab3e9dafea342564c98e50d424667b152f37fb3"],["sets","R7p144",52912199458,18316894765,"fc6257f2239c33c919303ec75647708a043cde3c69627875561ecd397f228f97"],["sets","R7p164",52914750914,18318588799,"46f186da8bc15e393fc4312e79cd3e96d4131ac12c407e5376c726e4b7203613"],["sets","R21p96",52913879573,18316361583,"4dfeb6bf5bc203ff4e81eb08e7515aaf8fcc5d01e0193ec06b467db13d1e98d4"],["sets","R21p136",52914725789,18317271630,"be0cd1f4be5d365e03532967228a144608a960261afe261b6d85c000566d5c8a"],["nested","R21p140",52922501681,18313652977,"f80f80d603711dcaf28d3fcfcfbc85463c497e4aa2f5428781c2d4eee2776287"],["sets","R21p144",52923080583,18321512480,"d48c63341efd295fd8bcd861bcc57598d7f77093a194549d527b7a630010e9a4"]]
for dir,g,run,aid,h in A:
    sub=D/dir
    rec=json.loads((sub/(g+'-receipts.json')).read_bytes())
    plan=json.loads((sub/(g+'-sources.json')).read_bytes())
    assert run==rec['run']==plan['officialRun'] and aid==rec['artifact']
    cmd=['curl','-q','-fsSL','--retry','3','-H','@-','https://api.github.com/repos/patriciomvera/snake_box/actions/artifacts/'+str(aid)+'/zip']
    z=subprocess.check_output(cmd,input=('Authorization: Bearer '+os.environ['GH_TOKEN']+'\n').encode())
    assert H(z)==h
    f=zipfile.ZipFile(io.BytesIO(z))
    assert f.testzip()==None and H(f.read('queue.json'))==plan['digest']
    q=json.loads(f.read('queue.json'))
    assert len(q)-len(rec['raw'])==(1 if dir=='sets' else 0)
    for t,(key,pin,payload) in zip(q,rec['raw']):
        assert key==t['key']
        block=base64.b64decode(payload,validate=True)
        assert H(block)==pin
        prefix='receipts/'+key+'/'
        for name,data in json.loads(gzip.decompress(block)).items():assert f.read(prefix+name)==data.encode()
        for line in f.read(prefix+'checked.sha256').decode().splitlines():
            digest,name=line.split('  ')
            assert H(f.read(prefix+name))==digest
    print('ZIP_PIN',g,run,aid,h,len(rec['raw']),flush=True)
os.environ.pop('GH_TOKEN')
with contextlib.redirect_stdout(io.StringIO()):
    state=runpy.run_path(str(D/'verify-subinterval.py'))
for dir,g,run,aid,h in A:
    seen=[];holes=[]
    root=json.loads((D/'sets'/(g+'-sources.json')).read_bytes())['maps'][0]['root']
    state['visit'](root,seen,holes)
    assert holes==([root+'.R1.H3.R1.H4.R1.H2'] if dir=='sets' else [])
    print('ZIP_TREE',json.dumps(dict(group=g,root=root,holes=holes,nodes={t:state['prior'][t] for t in seen}),separators=(',',':')))
