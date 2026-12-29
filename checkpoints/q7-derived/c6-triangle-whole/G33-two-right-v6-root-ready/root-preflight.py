import pathlib,json,hashlib,re,sys
p=pathlib.Path(sys.argv[1]);key=sys.argv[2];C=json.load(open(p/'cases.json'));P=json.load(open(p/'PARENTS.json'));L=json.load(open(p/'SOURCE-LINT.json'));A=json.load(open(p/'ACTUAL-EXTERNAL-PINS.json'));c=C[key];sha=lambda b:hashlib.sha256(b).hexdigest();assert key in ['g33v6_other_00','g33v6_other_01'];assert len(c['inputs'])==7 and c['subgoals']==2
v=L[key]['lint'];t=c['target'];a,b=t.rsplit('.H',1);assert v['ok'] and v['target']=='OMA.R_'+a.replace('.','_')+'.H'+b and v['prerequisite']=='reductions/'+a+'.lean' and v['file']==c['file'] and len(v['hypotheses'])==c['subgoals']
rule=[l for l in (p/'validate.py').read_text().splitlines() if "'filename')" in l];assert len(rule)==1;exec(rule[0],dict(fn=c['file'],target=t,n=c['subgoals'],need=lambda ok,msg:None if ok else (_ for _ in ()).throw(AssertionError(msg))))
assert sha((p/c['file']).read_bytes())==c['sha256']==L[key]['sha256']
for i,x in enumerate(c['inputs']):
 h=P[x];assert sha((p/x).read_bytes())==h==c['ordered_proposed_ancestor_sha256'][i]
 if i:assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][i-1]).stem.replace('.','_')+'\n').encode()in (p/x).read_bytes()
 if i<2:continue
 m=A[h];q=p/'accepted-ancestors'/h;vb=(q/'verdict.json').read_bytes();v=json.loads(vb);assert sha(vb)==m['verdict_sha256'] and v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok'in v['log'] and 'Client exit 0'in (q/'check.log').read_text()
 axes=re.findall(r'depends on axioms: \[([^\]]*)\]',v['log']);assert axes and all(set(z.strip()for z in ax.split(',')if z.strip())<={'propext','Classical.choice','Quot.sound'}for ax in axes)
 li=json.load(open(q/'tests/lineage.json'));assert li['sha256']==h and li['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and not li['present']
 assert re.findall(r'^Proposed ancestor \S+ ([a-f0-9]{64})$',(q/'lint.log').read_text(),re.M)==c['ordered_proposed_ancestor_sha256'][:i]==m['proposed_ancestry']
 a=json.load(open(q/'tests/ancestors.json'));assert a['ok'] and len(a['checked'])==i+4
 for z in (q/'checked.sha256').read_text().splitlines():h2,f=z.split(None,1);assert sha((q/f.strip()).read_bytes())==h2
assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][-1]).stem.replace('.','_')+'\n').encode()in (p/c['file']).read_bytes()
print('EXACT_G33_ROOT_PLAN',key,c['sha256'],c['target'],*c['ordered_proposed_ancestor_sha256'],flush=True)
