from pathlib import Path
import json,hashlib,subprocess,os,re
p=Path('c6-r2-static.8EjD5wbL/shared-R7-recovery/higher-sib23-private')
base=Path('c6triangle-recovery/triangle-root')
o=base/'G33-045-inherited-map-source-only';stage=base/'G33-quarter-dormant'
audit=json.loads((o/'AUDIT.json').read_text());target=audit['source_target'];red=target+'.R2';right=red+'.H2';rightsplit=right+'.R1';R=lambda s:'OMA.R_'+s.replace('.','_')
rn=R(red);rs=R(rightsplit);A=json.loads((o/'PRIVATE-left-packet.json').read_text());C=json.loads((o/'PRIVATE-right-packet.json').read_text());sha=lambda b:hashlib.sha256(b).hexdigest()
def getns(x):return re.search(r'Classical.choose (\S+)\.c6MidBank',x)[1]
ri=getns(A['input_expr']);ro=getns(C['output_expr']);D={'input_before_count':5037,'input_after_result':A['input_expr'].split(' else ')[1],'middle_count':4981,'result':C['input_expr'].split(' else ')[1],'input_ns':ri,'output_ns':ro}
rootfile=o/'reductions'/(red+'.lean');root=rootfile.read_text();assert sha(root.encode())==audit['new_source_sha256']
old=next((p/'R7-complementary-split-official/proofs').glob('*.H2.lean')).read_text()
engine=old[old.index('namespace Replay\n'):old.index('namespace C6CarryV4')]
script=(p/'emit-r7-inherited-complete-sibling.py').read_text()
# Reuse exact shared verified engine and deterministic source emission functions.
part=script[script.index('def header('):script.index('# Genuine right-output complementary split')]
part=part.replace('{D["input_before_count"]}','{D["input_before_count"]}').replace('{ri}.c6MidBank','{ri}.c6MidBank').replace('{ro}.c6MidBank','{ro}.c6MidBank')
exec(part)
assert leftInput==A['input_expr'] and rightOutput==C['output_expr']
# Right route is new exact R2 ancestor's bank: its mask function is proved by direct inherited construction.
assert rightInput==C['input_expr'].replace(getns(C['input_expr']),rn)
part=script[script.index('# Genuine right-output complementary split'):script.index('out=proto/')]
# Use exact output route, preserving original input dependent mask statement.
exec(part)
assert 'runProg' not in old
files=[('reductions/'+red+'.lean',root),('proofs/'+red+'.H1.lean',left),('reductions/'+rightsplit+'.lean',split),('proofs/'+rightsplit+'.H1.lean',old),('proofs/'+rightsplit+'.H2.lean',new)]
assert all(len(s.encode())<=524288 for _,s in files),[(x,len(s))for x,s in files]
(o/'proofs').mkdir(exist_ok=True)
for rel,s in files:
    f=o/rel
    if f.exists():assert f.read_text()==s
    else:f.write_text(s)
# Static checker staging via only exact ancestors; no Lean execution.
mir=o/'lint-mirror';(mir/'reductions').mkdir(parents=True,exist_ok=True);(mir/'proofs').mkdir(exist_ok=True)
for rel in audit['ordered_original_proposed_ancestors']:
    f=stage/rel;q=mir/'reductions'/f.name
    if not q.exists():os.link(f,q)
for rel,s in files:
    q=mir/rel
    if not q.exists():os.link(o/rel,q)
(mir/'base-paths').write_text('');env=dict(os.environ,OMA_LINT_BASE_FILES=str(mir/'base-paths'),OMA_LINT_MERGED='1')
B=Path('lintbase').resolve();rec=[]
for rel,s in files:
    res=subprocess.run(['python','-I',str(B/'tools/lint.py'),rel,str(B/'data/catalog.json')],cwd=mir,env=env,capture_output=True,text=True)
    j=json.loads(res.stdout);rec.append({'path':rel,'bytes':len(s.encode()),'sha256':sha(s.encode()),'lint':j});assert j['ok'],j
result={'status':'Source-only five exact genuine root and complete child scopes; no checker runtime','target':target,'archived_ops':A['summary']['exact_ops']+C['summary']['exact_ops']+1,'left_packet_summary':A['summary'],'right_packet_summary':C['summary'],'right_H_chars':[len(h1),len(h2)],'records':rec}
(o/'DESCENDANTS-AUDIT.json').write_text(json.dumps(result,indent=2)+'\n')
print([(x['path'],x['bytes'],x['sha256'],x['lint']['ok'])for x in rec])
