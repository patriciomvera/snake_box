"""Store byte-verified public source candidates and a ledger in local Git.
The repository is dedicated and bare. No remote operations or raw data."""
import subprocess,json,os,hashlib,sys
from pathlib import Path
def git(*args,data=None):
 return subprocess.check_output(['git','-C','candidates.git',*args],input=data,env=dict(os.environ,GIT_AUTHOR_NAME='Q7 conversion',GIT_AUTHOR_EMAIL='q7@localhost',GIT_COMMITTER_NAME='Q7 conversion',GIT_COMMITTER_EMAIL='q7@localhost')).decode().strip()
def tree(files):
 return git('mktree',data=''.join(f'{mode} {kind} {obj}\t{name}\n' for name,(mode,kind,obj) in sorted(files.items())).encode())
def blob(data):
 return ('100644','blob',git('hash-object','-w','--stdin',data=data))
def commit(g):
 d=Path(g)
 entries=(d/'verified.jsonl').read_bytes().splitlines(keepends=True)
 rows=[json.loads(s) for s in entries if s.endswith(b'\n')]
 if not rows:return
 by={v['key']:v for v in rows}
 assert len(rows)==len(by)
 missing=[];dirs={'proofs':{},'reductions':{}}
 for k,v in by.items():
    dr,fn=v['file'].split('/')
    assert fn.endswith('.lean') and v['lint']=='pass' and k.startswith(g)
    assert v['ancestors']==[by[k[:i]]['sha256'] for i in range(len(g),len(k))]
    assert fn not in dirs[dr]
    dirs[dr][fn]=('100644','blob',v['blob'])
    missing.extend(k+str(i) for i in range(1,v['subgoals']+1) if k+str(i) not in by)
 root={n:('040000','tree',tree(files)) for n,files in dirs.items() if files}
 root['verified.jsonl']=blob(b''.join(e for e in entries if e.endswith(b'\n')))
 root['frontier.json']=blob((json.dumps(dict(root=g,missing=missing,source_only=True,official=False),indent=1)+'\n').encode())
 rev=tree(root)
 ref='refs/heads/checkpoint/odd'+g
 parent=git('for-each-ref','--format=%(objectname)',ref)
 if parent and git('rev-parse',parent+'^{tree}')==rev:return
 head=git('commit-tree',rev,*(['-p',parent] if parent else []),'-m',f'[skip ci] Candidate sources {g} after pinned lint')
 git('update-ref',ref,head,parent or '0'*40)
 print(g,head,len(rows),len(missing),flush=True)
for group in sys.argv[1:]:
 if (Path(group)/'verified.jsonl').is_file():commit(group)
