"""Source-only contingency: exact C6 fork donor namespace retarget.
No checker, no proof claim, no automatic alias, no runtime dispatch.
This tool is dormant until explicit official equivalence decision and parent scope allocation.
Input must be a normalized authorized source package with exact old sources and cases.json.
Usage: python retarget-exact-donor-source.py OLD_SOURCE_DIR NEW_ROOT.lean OUT_DIR CASE [CASE ...]
Only explicit selected source keys. Preserve all old/accepted files and receipts; new receipts required.
"""
from pathlib import Path
import hashlib,json,re,sys
OLD="SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1"
NEW="SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1"
OLD_SHA="d1654f849be0a2078ef120143405c1fcb2829dd4083aaef7370b976babf2aeea"
NEW_SHA="fd26b3e50c1686785b42de7a8b1ed73cae1dccb113fa64d871926d8fafed4f1c"
CAP=524288
def sha(x):return hashlib.sha256(x).hexdigest()
def safe(p):
 p=Path(p);assert not p.is_absolute() and '..' not in p.parts
 return p
def rename_path(x):
 p=safe(x); n=p.name
 if n.startswith(OLD+'.'): n=NEW+n[len(OLD):]
 return p.with_name(n)
def target_new(x):
 assert x.startswith(OLD+'.H2') or x.startswith(OLD+'.H3'),x
 return NEW+x[len(OLD):]
def read(p,expect):
 b=p.read_bytes();assert sha(b)==expect,(str(p),sha(b),expect)
 return b
src,newroot,out=map(Path,sys.argv[1:4]);keys=sys.argv[4:]
assert keys and len(keys)==len(set(keys)) and src.resolve()!=out.resolve()
assert not out.exists() or not any(out.iterdir())
C=json.loads((src/'cases.json').read_text());assert set(keys)<=set(C)
replacement=read(newroot,NEW_SHA);assert len(replacement)<=CAP
old_root_seen=False
def rewrite_bytes(path,b):
 global old_root_seen
 p=safe(path)
 if p.name==OLD+'.lean':
  assert sha(b)==OLD_SHA
  old_root_seen=True;return replacement
 if not p.name.startswith(OLD+'.'):
  # Exact shared upstream ancestor; never modify.
  assert OLD not in b.decode() and OLD.replace('.','_') not in b.decode()
  return b
 text=b.decode();assert NEW not in text and NEW.replace('.','_') not in text,('unexpected existing sibling',path)
 new=text.replace(OLD,NEW).replace(OLD.replace('.','_'),NEW.replace('.','_'))
 assert new!=text
 inverse=new.replace(NEW,OLD).replace(NEW.replace('.','_'),OLD.replace('.','_'))
 assert inverse==text and OLD not in new and OLD.replace('.','_') not in new
 return new.encode()
F={}
def materialize(path,expect):
 p=safe(path);b=read(src/p,expect);n=rename_path(p);x=rewrite_bytes(p,b);assert len(x)<=CAP
 if n in F:assert F[n]==x
 else:F[n]=x
 return str(n),sha(x)
new_cases={};target_old_to_new={}
for key in keys:
 c=C[key]; t=target_new(c['target']); f,hs=materialize(c['file'],c['sha256'])
 inp=c.get('inputs');order=c.get('ordered_proposed_ancestor_sha256')
 if inp is None:
  inp=[a['path']for a in c['orderedInputs']]
  order=[a['sha256']for a in c['orderedInputs']]
 assert len(inp)==len(order) and order.count(OLD_SHA)==1
 assert inp[-1].endswith('.lean')
 deps=[materialize(q,h)for q,h in zip(inp,order)]
 new_cases[key]={'target':t,'file':f,'sha256':hs,'bytes':len(F[Path(f)]),'subgoals':c['subgoals'],'inputs':[q for q,h in deps],'ordered_proposed_ancestor_sha256':[h for q,h in deps],'oldTarget':c['target'],'oldSourceSHA256':c['sha256'],'oldOrderedAncestorSHA256':order,'status':'SOURCE_ONLY_NOT_ACCEPTED'}
 assert c['target']not in target_old_to_new;target_old_to_new[c['target']]=t
assert old_root_seen
edges=[];unresolved=[]
for k,c in new_cases.items():
 if c['subgoals']:
  r=Path(c['file']).stem
  assert r.rsplit('.R',1)[0]==c['target']
  for i in range(1,c['subgoals']+1):
   a=r+'.H'+str(i)
   if a in target_old_to_new.values():edges.append([c['target'],a])
   else:unresolved.append(a)
out.mkdir(parents=True,exist_ok=True)
for path,b in F.items():
 dest=out/path;assert dest.resolve().is_relative_to(out.resolve()) and not dest.exists()
 dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
(out/'cases.json').write_text(json.dumps(new_cases,indent=2)+'\n')
(out/'RETARGET-AUDIT.json').write_text(json.dumps({'status':'SOURCE_ONLY exact namespace retarget; no actual receipt reuse, no alias granted, no checker run, static pinned lint mandatory','oldRootSHA':OLD_SHA,'newRootSHA':NEW_SHA,'selectedKeys':keys,'edges':edges,'unresolvedChildTargets':unresolved,'sourceFiles':{str(p):sha(b)for p,b in F.items()},'scopeClosed':False},indent=2)+'\n')
print('SOURCE_ONLY',len(keys),'new cases',len(unresolved),'unresolved immediate child targets; no actual credit')
