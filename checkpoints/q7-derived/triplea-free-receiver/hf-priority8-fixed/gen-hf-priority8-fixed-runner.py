import json,hashlib
from pathlib import Path
P=json.load(open('hf-priority8-plan.json'));ref='fec111ace797d1f4a49d8aea168c6168d05755ee'
P['schema']='q7-triplea-hf-priority8-fixed-v1';P['corrected_ref']=ref;P['corrections']={}
for k,c in P['cases'].items():
 d=Path('hf-priority8-fixed');m=json.load(open(d/(k+'.json')));b=(d/(k+'.lean')).read_bytes();assert m['original_sha256']==c['sha256'] and m['corrected_sha256']==hashlib.sha256(b).hexdigest() and m['static_lint']['ok'] and len(b)<=524288
 P['corrections'][k]={f:m[f]for f in ['original_sha256','corrected_sha256','bytes','layer_rewrites','scoped_heartbeat_added']};P['corrections'][k].update(path='checkpoints/q7-derived/triplea-free-receiver/hf-priority8-fixed/hf-priority8-fixed/'+k+'.lean',git_blob=hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest())
b=(json.dumps(P,indent=2)+'\n').encode();Path('hf-priority8-fixed-plan.json').write_bytes(b);sha=hashlib.sha256(b).hexdigest()
s=Path('run-triplea-hf-priority8.sh').read_text().replace('f51706b3ab5be54b290832c12ca192108faf80ea7621fd377b747222bbbc48d8',sha).replace('q7-triplea-hf-priority8-source-only-v1','q7-triplea-hf-priority8-fixed-v1')
s=s.replace("assert 'tripa_0245' not in C and all(len(v)==1 for v in G.values())","assert 'tripa_0245' not in C and all(len(v)==1 for v in G.values())\nK=p['corrections'];assert set(K)==set(C) and p['corrected_ref']=='"+ref+"'")
s=s.replace("print('Q7_A_PLAN',shard,key,C[key]['sha256'],","print('Q7_A_PLAN',shard,key,K[key]['corrected_sha256'],")
oldsrc=Path('run-triplea-layer-final-nine.sh').read_text();start=oldsrc.index(" old='by unfold Q7.OrbitH7.layer");end=oldsrc.index(" print('Q7_A_LINEAGE'",start)
block=oldsrc[start:end].replace("K[key]['rewrites']","K[key]['layer_rewrites']").replace("assert scope+head not in corrected;corrected=corrected.replace(head,scope+head,1)","added=scope+head not in corrected\n assert added==K[key]['scoped_heartbeat_added']\n if added:corrected=corrected.replace(head,scope+head,1)").replace("rev=corrected.replace(scope+head,head,1)","rev=corrected.replace(scope+head,head,1) if added else corrected").replace("'d72251411d112affcbaa6c7028627f291fd93471'","p['corrected_ref']")
assert "assert rev==src" in block
needle=" print('Q7_A_LINEAGE',key,c['sha256']"
assert s.count(needle)==1
s=s.replace(needle," assert c['sha256']==K[key]['original_sha256']\n"+block+needle)
Path('run-triplea-hf-priority8-fixed.sh').write_text(s)
print(sha,hashlib.sha256(s.encode()).hexdigest())
