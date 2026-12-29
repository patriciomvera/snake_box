#!/usr/bin/env bash
# Publish only actual accepted exact P127 native mid37 roots8 public checker evidence. No source or worktree mutation.
set -euo pipefail
umask 077
[[ $# == 0 ]] || exit 64
export GIT_TERMINAL_PROMPT=0
W=/tmp/q7-g033-native.xxV7rm
R="$W/checkwork-p127-native-mid37-roots/receipts"
TMP="$(mktemp -d /tmp/q7-p127-native-mid37-roots-publish.XXXXXXXX)"
echo "Q7_NATIVE_UPLOAD_STAGE $TMP"
curl --proto '=https' -fLsS --retry 3 --retry-delay 5 --retry-all-errors https://raw.githubusercontent.com/patriciomvera/snake_box/d5868bc19317a94012110f282984fb52435c2f6f/harvest-p127-native-mid37-roots-receipts.sh -o "$TMP/harvest.sh"
echo '9165ac111b0bc7ad194216bad216800fcc472b36d82390eca00890413a9bbcce  '"$TMP/harvest.sh" | sha256sum -c -
bash "$TMP/harvest.sh" > "$TMP/verified.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 8' "$TMP/verified.log" >/dev/null || { grep '^Q7_NATIVE_' "$TMP/verified.log"; echo 'All eight exact actual receipts not ready; no upload'; exit 2; }
grep '^Q7_NATIVE_HARVEST_ACCEPTED ' "$TMP/verified.log"
mkdir "$TMP/repo"
python3 - "$R" "$TMP/repo" "$TMP/verified.log" <<'PY'
import pathlib,sys,json,hashlib,shutil,re
r,repo,verified=map(pathlib.Path,sys.argv[1:]);allowed={'lineage.json','lint.json','lint.log','ancestors.json','ancestor-stage.log','ancestor-warm.log','verdict.json','check.log','checked.sha256','actual-result.json'}
keys={"p127NativeMid37R1":"c5077bf48ad9e1fb97a310d61465a3b56883ab83eb855179f275c6ee635af6f7","p127NativeMid37R2":"23f26acc38fcc0d502a538380a33ebffc065ec0f86944c64322bf0bae47cf799","p127NativeMid37R3":"716a378522426ece2154eb8a38c7cd1a7a2b6901e1d5556c4c281aea2dc83a0d","p127NativeMid37R4":"b69143b7a6c656400b15556a9c8ae95b6b9bca5306c29daa323007b082def2b4","p127NativeMid37R5":"f537f7dfea131f9f8a50cd6c5f2eb96c5bff64111f5e75c06164b4178cca49dd","p127NativeMid37R6":"abc88310371648864508bd48b113cb63fbcde4b36a04e4d46945b5fa53ef0e10","p127NativeMid37R7":"cd77f9e7f5fba4605011314d9639164405dfc68587df650d423fba302632be0a","p127NativeMid37R8":"3a4766157737d26e307d97afbe527deefdd3b12c34fb81dc8fd99c867207cd9b"}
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
manifest={'scope':'P127 native mid37 roots8 exact native eight accepted internal reduction receipts only','sourcePack':'754b3efc7c0e8557aeb9250b3017f65ef3dc5ce2','checker':'26b4f6bc54ca49aa93a9f51111849daac01d9519','sourceSHA':keys,'files':paths}
(repo/'MANIFEST.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print('Q7_NATIVE_UPLOAD_FILES',len(paths)+1)
PY
repo=https://github.com/patriciomvera/snake_box.git
ref=refs/heads/checkpoint/c5-p127-native-raw-v1
base=ea40f39196d9469f2e595a3cf7fba1ff69c47523
[[ "$(git ls-remote --heads "$repo" "$ref" | awk '{print $1}')" == "$base" ]]
mkdir "$TMP/append"
git -C "$TMP/append" init -q
git -C "$TMP/append" remote add origin "$repo"
git -C "$TMP/append" fetch -q --depth=1 origin "$ref"
[[ "$(git -C "$TMP/append" rev-parse FETCH_HEAD)" == "$base" ]]
git -C "$TMP/append" checkout -q --detach FETCH_HEAD
for k in p127NativeMid37R1 p127NativeMid37R2 p127NativeMid37R3 p127NativeMid37R4 p127NativeMid37R5 p127NativeMid37R6 p127NativeMid37R7 p127NativeMid37R8; do
 [[ ! -e "$TMP/append/$k" ]]; cp -a "$TMP/repo/$k" "$TMP/append/$k"
done
[[ ! -e "$TMP/append/P127-MID37-ROOTS-MANIFEST.json" ]]
cp "$TMP/repo/MANIFEST.json" "$TMP/append/P127-MID37-ROOTS-MANIFEST.json"
cd "$TMP/append"
git add -- p127NativeMid37R1 p127NativeMid37R2 p127NativeMid37R3 p127NativeMid37R4 p127NativeMid37R5 p127NativeMid37R6 p127NativeMid37R7 p127NativeMid37R8 P127-MID37-ROOTS-MANIFEST.json
python3 - <<'PY'
import pathlib,json,subprocess,hashlib
name='P127-MID37-ROOTS-MANIFEST.json';m=json.loads(pathlib.Path(name).read_text());want=set(m['files'])|{name}
assert all(hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest()==h for f,h in m['files'].items())
diff=[x for x in subprocess.check_output(['git','diff','--cached','--name-status','-z']).decode().split('\0') if x]
assert len(diff)==2*len(want) and set(diff[::2])=={'A'} and set(diff[1::2])==want
PY
git -c user.name='Q7 checker evidence' -c user.email='q7-checker@users.noreply.github.com' commit -q -m 'Append exact eight accepted native P127 mid37 root checker receipts'
head="$(git rev-parse HEAD)"
git push --porcelain origin "HEAD:$ref"
[[ "$(git ls-remote --heads origin "$ref" | awk '{print $1}')" == "$head" ]]
git fetch -q --depth=1 origin "$ref"
[[ "$(git rev-parse FETCH_HEAD)" == "$head" ]]
python3 - <<'PY'
import pathlib,subprocess,json,hashlib
for name in ['MANIFEST.json','P127-NEXT-SIX-MANIFEST.json','P127-SMALL17-ROOTS-MANIFEST.json','P127-SMALL19-ROOTS-MANIFEST.json','P127-MID37-ROOTS-MANIFEST.json']:
 m=json.loads(pathlib.Path(name).read_text())
 assert subprocess.check_output(['git','show','FETCH_HEAD:'+name])==pathlib.Path(name).read_bytes()
 for p,h in m['files'].items():assert hashlib.sha256(subprocess.check_output(['git','show','FETCH_HEAD:'+p])).hexdigest()==h
 print('Q7_NATIVE_UPLOAD_REMOTE_READBACK_OK',name,len(m['files'])+1)
PY
echo "Q7_NATIVE_UPLOAD_COMMIT $head $ref"
