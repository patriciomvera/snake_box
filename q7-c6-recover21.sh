#!/usr/bin/env bash
# Recover only actual already accepted 24111121 after watchdog ProcessLookupError, never rerun checker.
set -euo pipefail
umask 077
cd /tmp/q7c6
test "$(git branch --show-current)" = q7-codespace-check
key=pair6_delivery24111121
export KEY="$key"
export SRC=/workspaces/snake_box/checkpoints/q7-terminal
export REPO="$PWD"
python3 -I - <<'PY'
import pathlib,os,json,hashlib,subprocess,re,shutil
key=os.environ['KEY'];src=pathlib.Path(os.environ['SRC']);repo=pathlib.Path(os.environ['REPO'])
v=json.loads((src/'cases.json').read_text())[key]
expected=json.loads("{\"target\":\"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1\",\"file\":\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.lean\",\"sha256\":\"898aa84c5b8ae8ec72b6967f60276f48dc901b70aca8281e42a8b82566780bb5\",\"inputs\":[\"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.lean\",\"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean\",\"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean\"],\"subgoals\":2}")
assert v==expected and v['sha256']=='898aa84c5b8ae8ec72b6967f60276f48dc901b70aca8281e42a8b82566780bb5'
for f in [v['file'],*v['inputs']]:
 assert (src/f).read_bytes()==subprocess.check_output(['git','-C','/workspaces/snake_box','show','5e5861fdc7a457a9d6c18df71a4e396b6a288353:checkpoints/q7-terminal/'+f]),f
prior='checkpoints/q7-derived/codespace-receipts/'+key+'-native13-unverified/'
readprior=lambda f:subprocess.check_output(['git','-C',str(repo),'show','6fc856d79c79b03c6a46c7d8e6d51730e49c2447:'+prior+f])
assert b'ProcessLookupError' in readprior('scope.log')
data=readprior('verdict.json');assert json.loads(data)['verdict']=='accepted'
roots=[*pathlib.Path('/tmp').glob('q7-c6-native.*'),*pathlib.Path('/tmp').glob('q7-c6-next7.*')]
found=[]
for r in roots:
 for f in r.glob('result.*/'+key+'/checked.sha256'):
  d=f.parent
  if (d/'verdict.json').read_bytes()!=data:continue
  found.append(d)
assert len(found)==1,found
d=found[0];a=json.loads((d/'verdict.json').read_text());l=json.loads((d/'tests/lint.json').read_text());li=json.loads((d/'tests/lineage.json').read_text());an=json.loads((d/'tests/ancestors.json').read_text())
assert a['ok'] and a['verdict']=='accepted' and a['file']==v['file'] and 'OMA guard: ok' in a['log']
m=re.search(r'depends on axioms:\s*\[([^\]]*)\]',a['log']);assert m and set(re.split(r',\s*',m[1].strip()))<={'propext','Classical.choice','Quot.sound'}
assert len(a['hypotheses'])==v['subgoals'] and all(a.get(k)==l.get(k)for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
assert li['sha256']==v['sha256'] and li['rev']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and li['present']==[]
assert an['ok'] and len(an['checked'])==4+len(v['inputs'])
assert hashlib.sha256((d/'oma'/v['file']).read_bytes()).hexdigest()==v['sha256']
for f in v['inputs']:
 assert hashlib.sha256((d/'oma'/'reductions'/pathlib.Path(f).name).read_bytes()).hexdigest()==hashlib.sha256((src/f).read_bytes()).hexdigest()
subprocess.check_call(['sha256sum','--quiet','-c','checked.sha256'],cwd=d)
dest=repo/'checkpoints/q7-derived/codespace-receipts'/key
assert not dest.exists();(dest/'tests').mkdir(parents=True)
for f in ['checked.sha256','check.log','lint.log','verdict.json','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']:
 shutil.copyfile(d/f,dest/f)
subprocess.check_call(['sha256sum','--quiet','-c','checked.sha256'],cwd=dest)
print('RECOVERED accepted exact '+key+'; no checker rerun',flush=True)
PY
git add --sparse -- "checkpoints/q7-derived/codespace-receipts/$key"
git commit -m "Recover exact accepted 24111121 after wrapper-only watchdog race [skip ci]"
git push origin HEAD:q7-codespace-check
