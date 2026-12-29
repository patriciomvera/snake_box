#!/usr/bin/env bash
# Publish only actual accepted exact P127 native next6 public checker evidence. No source or worktree mutation.
set -euo pipefail
umask 077
[[ $# == 0 ]] || exit 64
export GIT_TERMINAL_PROMPT=0
W=/tmp/q7-g033-native.xxV7rm
R="$W/checkwork-p127-native-next-six/receipts"
TMP="$(mktemp -d /tmp/q7-p127-native-next-six-publish.XXXXXXXX)"
echo "Q7_NATIVE_UPLOAD_STAGE $TMP"
curl --proto '=https' -fLsS --retry 3 --retry-delay 5 --retry-all-errors https://raw.githubusercontent.com/patriciomvera/snake_box/e338c65e54bb7a214e0a1d1f46167daef7a0112f/harvest-p127-native-next-six-receipts.sh -o "$TMP/harvest.sh"
echo '298aebeba81b1d93d40bc22143a9192c63129df6f554c7ae5dd5b1842fc801f5  '"$TMP/harvest.sh" | sha256sum -c -
bash "$TMP/harvest.sh" > "$TMP/verified.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 6' "$TMP/verified.log" >/dev/null || { grep '^Q7_NATIVE_' "$TMP/verified.log"; echo 'All six exact actual receipts not ready; no upload'; exit 2; }
grep '^Q7_NATIVE_HARVEST_ACCEPTED ' "$TMP/verified.log"
mkdir "$TMP/repo"
python3 - "$R" "$TMP/repo" "$TMP/verified.log" <<'PY'
import pathlib,sys,json,hashlib,shutil,re
r,repo,verified=map(pathlib.Path,sys.argv[1:]);allowed={'lineage.json','lint.json','lint.log','ancestors.json','ancestor-stage.log','ancestor-warm.log','verdict.json','check.log','checked.sha256','actual-result.json'}
keys={"p127NativeSibling1Child1":"d4cb51fa362083c0ae2dab7ec9ac2e2404dab7a7c62b3d5b752cae680249e597","p127NativeSibling1Child2":"a398731f6969c5362c927097a4fd1e3977c0d43b710f3e679b85b12520482a15","p127NativeSibling2Child1":"284cc58d31a8b3f63f2372cfad8fe51c5589b80b45bfa39ca56aa19252b7d155","p127NativeSibling2Child2":"1dc97fd9cff2813a3bfdef8e29cc3dec6d81e2ac5031ee188034bd4486164b31","p127NativeSibling3Child1":"da9feaf116b2a6283599fc926b6a77aaedda1e08df91d77b2cb91ed6eab34454","p127NativeSibling3Child2":"d6cdb3d9833d160adb28fb17f39a2e1e0da018204e6afc0d9c5267445174bf01"}
sha=lambda b:hashlib.sha256(b).hexdigest()
paths={}
patterns=[
 rb'-----BEGIN (?:[A-Z0-9 ]*PRIVATE KEY|OPENSSH PRIVATE KEY)-----',
 rb'\b(?:gh[pousr]_[A-Za-z0-9]{12,}|github_pat_[A-Za-z0-9_]{12,}|hf_[A-Za-z0-9]{16,}|sk-(?:proj-|svcacct-)?[A-Za-z0-9_-]{16,}|xox[baprs]-[A-Za-z0-9-]{12,}|AKIA[A-Z0-9]{16}|ASIA[A-Z0-9]{16}|AIza[A-Za-z0-9_-]{30,})\b',
 rb'(?i)\b(?:authorization|proxy-authorization)\s*[:=]\s*(?:bearer|basic)\s+[A-Za-z0-9+/_=.-]{8,}',
 rb'(?i)\b(?:password|passwd|secret[_-]?key|client[_-]?secret|access[_-]?token|api[_-]?key|github_token|hf_token|openai_api_key)\s*[:=]\s*["\']?[^\s"\'{}<>]{8,}',
 rb'(?i)https?://[^/\s:@]+:[^/\s@]+@',
 rb'(?i)\b(?:cookie|set-cookie)\s*:\s*[^\r\n]{8,}'
]
rx=[re.compile(p) for p in patterns]
verdictPins={}
for line in verified.read_text().splitlines():
 if line.startswith('Q7_NATIVE_HARVEST_ACCEPTED '):
  _,key,source,verdict=line.split()
  assert key in keys and key not in verdictPins and source==keys[key] and re.fullmatch(r'[0-9a-f]{64}',verdict)
  verdictPins[key]=verdict
assert set(verdictPins)==set(keys)
for k,h in keys.items():
 d=r/k;f={x.name for x in d.iterdir() if x.is_file()}
 assert {'lineage.json','lint.json','lint.log','verdict.json','check.log','checked.sha256','actual-result.json'}<=f<=allowed
 assert json.loads((d/'lineage.json').read_text())['sourceSHA']==h
 assert sha((d/'verdict.json').read_bytes())==verdictPins[k]
 idx={}
 for line in (d/'checked.sha256').read_text().splitlines():
  digest,n=line.split('  ',1);assert n in f and n not in idx;idx[n]=digest
 assert set(idx)==f-{'checked.sha256'}
 dest=repo/k;dest.mkdir()
 for n in sorted(f):
  p=d/n;assert not p.is_symlink() and p.stat().st_size<5*1024**2
  data=p.read_bytes();assert n=='checked.sha256' or sha(data)==idx[n]
  if any(r.search(data) for r in rx):raise SystemExit('Q7_RECEIPT_SECRET_SCAN_REJECTED: no upload; match suppressed')
  (dest/n).write_bytes(data);paths[k+'/'+n]=sha(data)
manifest={'scope':'P127 native next6 exact native six accepted child reduction receipts only','sourcePack':'3e787495204de2f715bfea6af20efcb8504d68e5','checker':'26b4f6bc54ca49aa93a9f51111849daac01d9519','sourceSHA':keys,'files':paths}
(repo/'MANIFEST.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print('Q7_NATIVE_UPLOAD_FILES',len(paths)+1)
PY
repo=https://github.com/patriciomvera/snake_box.git
ref=refs/heads/checkpoint/c5-p127-native-raw-v1
base=e85dc8b1b4044bf80d50e490488c47631a08daab
[[ "$(git ls-remote --heads "$repo" "$ref" | awk '{print $1}')" == "$base" ]]
mkdir "$TMP/append"
git -C "$TMP/append" init -q
git -C "$TMP/append" remote add origin "$repo"
git -C "$TMP/append" fetch -q --depth=1 origin "$ref"
[[ "$(git -C "$TMP/append" rev-parse FETCH_HEAD)" == "$base" ]]
git -C "$TMP/append" checkout -q --detach FETCH_HEAD
for k in p127NativeSibling1Child1 p127NativeSibling1Child2 p127NativeSibling2Child1 p127NativeSibling2Child2 p127NativeSibling3Child1 p127NativeSibling3Child2; do
 [[ ! -e "$TMP/append/$k" ]]; cp -a "$TMP/repo/$k" "$TMP/append/$k"
done
[[ ! -e "$TMP/append/P127-NEXT-SIX-MANIFEST.json" ]]
cp "$TMP/repo/MANIFEST.json" "$TMP/append/P127-NEXT-SIX-MANIFEST.json"
cd "$TMP/append"
git add -- p127NativeSibling1Child1 p127NativeSibling1Child2 p127NativeSibling2Child1 p127NativeSibling2Child2 p127NativeSibling3Child1 p127NativeSibling3Child2 P127-NEXT-SIX-MANIFEST.json
python3 - <<'PY'
import pathlib,json,subprocess,hashlib
name='P127-NEXT-SIX-MANIFEST.json';m=json.loads(pathlib.Path(name).read_text());want=set(m['files'])|{name}
assert all(hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest()==h for f,h in m['files'].items())
diff=[x for x in subprocess.check_output(['git','diff','--cached','--name-status','-z']).decode().split('\0') if x]
assert len(diff)==2*len(want) and set(diff[::2])=={'A'} and set(diff[1::2])==want
PY
git -c user.name='Q7 checker evidence' -c user.email='q7-checker@users.noreply.github.com' commit -q -m 'Append exact six accepted native P127 child reduction checker receipts'
head="$(git rev-parse HEAD)"
git push --porcelain origin "HEAD:$ref"
[[ "$(git ls-remote --heads origin "$ref" | awk '{print $1}')" == "$head" ]]
git fetch -q --depth=1 origin "$ref"
[[ "$(git rev-parse FETCH_HEAD)" == "$head" ]]
python3 - <<'PY'
import pathlib,subprocess,json,hashlib
for name in ['MANIFEST.json','P127-NEXT-SIX-MANIFEST.json']:
 m=json.loads(pathlib.Path(name).read_text())
 assert subprocess.check_output(['git','show','FETCH_HEAD:'+name])==pathlib.Path(name).read_bytes()
 for p,h in m['files'].items():assert hashlib.sha256(subprocess.check_output(['git','show','FETCH_HEAD:'+p])).hexdigest()==h
 print('Q7_NATIVE_UPLOAD_REMOTE_READBACK_OK',name,len(m['files'])+1)
PY
echo "Q7_NATIVE_UPLOAD_COMMIT $head $ref"
