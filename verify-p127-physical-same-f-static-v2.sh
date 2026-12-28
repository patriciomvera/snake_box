#!/usr/bin/env bash
# Exact source-only lint and selector. No Lean kernel execution or submission.
set -euo pipefail
umask 077
[[ $# == 2 && "$2" == /* && ! -e "$2" ]] || exit 64
pkg="$(cd "$1" && pwd)"; work="$2"
test "$(git -C "$pkg" rev-parse HEAD)" = d78139b9e6d4034a1ae145b08f1d62b5159a31b7
(cd "$pkg"; echo '73cb31e65adb4f2f28b923518153bf46a0ee6f035b1359f9097a62f51d419793  P127-PHYSICAL-SAME-F-SPLIT-MANIFEST.json' | sha256sum -c -; sha256sum --quiet -c SHA256SUMS; sha256sum --quiet -c H4-SHA256SUMS; sha256sum --quiet -c P127-SHA256SUMS; sha256sum --quiet -c P127-PURE-SHA256SUMS)
mkdir -p "$work"
bash "$pkg/prepare-oma-offline.sh" "$pkg/oma-vendor" "$pkg/oma-objects.txt" "$work/oma" "$pkg/oma-metadata" > "$work/offline.log" 2>&1
export OMA_LINT_BASE=26b4f6bc54ca49aa93a9f51111849daac01d9519 OMA_LINT_MERGED=1 GIT_NO_LAZY_FETCH=1 GIT_TERMINAL_PROMPT=0
unset OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES LEAN_PATH LEAN_SRC_PATH
python3 -I - "$pkg" "$work" <<'PY'
import hashlib,json,pathlib,shutil,subprocess,sys
pkg,work=map(pathlib.Path,sys.argv[1:]);oma=work/'oma'
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=oma,text=True).strip()=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
m=json.loads((pkg/'P127-PHYSICAL-SAME-F-SPLIT-MANIFEST.json').read_text())
assert len(m['files'])==7 and [len(c['orderedAncestors']) for c in m['files']]==[9,10,10,11,11,11,11]
assert m['coverage']['rangeCounts']==[1280,1280,1280,1282]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
out=[]
for i,c in enumerate(m['files']):
 staged=[]
 try:
  for rel,h in c['orderedAncestors']:
   src=pkg/rel;dst=oma/'reductions'/src.name
   assert sha(src)==h
   if dst.exists():assert sha(dst)==h
   else:shutil.copyfile(src,dst);staged.append(dst)
  src=pkg/c['path'];dst=oma/c['path'];dst.parent.mkdir(exist_ok=True)
  assert sha(src)==c['sha'] and src.stat().st_size==c['bytes'] and not dst.exists()
  shutil.copyfile(src,dst);staged.append(dst)
  pp=subprocess.run(['python3','-I','tools/lint.py','--base-paths',c['path']],cwd=oma,text=True,capture_output=True,check=True).stdout.splitlines()
  assert not subprocess.check_output(['git','--literal-pathspecs','ls-tree','--name-only','HEAD','--',*pp],cwd=oma,text=True).strip()
  v=work/f'lint-{i}.json';log=work/f'lint-{i}.log'
  with log.open('wb') as f:rc=subprocess.run(['bash','tools/check.sh',c['path'],str(v),'--batch-lint-only'],cwd=oma,stdout=f,stderr=subprocess.STDOUT).returncode
  j=json.loads(v.read_text());n=2 if i==0 else 4 if i==2 else 0;kind='reduction' if n else 'step'
  if rc==0 and j.get('ok'):assert j['target']==c['target'] and j['type']==kind and len(j.get('hypotheses',[]))==n
  out.append({'sourceSHA':c['sha'],'orderedAncestors':c['orderedAncestors'],'target':c['target'],'verdict':j,'rc':rc})
  print('EXACT_STATIC_LINT',i,c['sha'],rc,j.get('errors'),flush=True)
 finally:
  for f in staged:f.unlink()
(work/'ALL-STATIC.json').write_text(json.dumps(out,indent=2)+'\n')
assert len(out)==7 and all(v['rc']==0 and v['verdict']['ok'] for v in out)
print('ALL_SEVEN_PINNED_STATIC_PASS',flush=True)
PY
