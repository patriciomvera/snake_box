#!/usr/bin/env bash
# Publish only actual accepted exact P127 native small17 roots7 public checker evidence. No source or worktree mutation.
set -euo pipefail
umask 077
[[ $# == 0 ]] || exit 64
export GIT_TERMINAL_PROMPT=0
W=/tmp/q7-g033-native.xxV7rm
R="$W/checkwork-p127-native-small17-roots/receipts"
TMP="$(mktemp -d /tmp/q7-p127-native-small17-roots-publish.XXXXXXXX)"
echo "Q7_NATIVE_UPLOAD_STAGE $TMP"
curl --proto '=https' -fLsS --retry 3 --retry-delay 5 --retry-all-errors https://raw.githubusercontent.com/patriciomvera/snake_box/18a4e328ae68aa86f372977397b6bf232cd7e40c/harvest-p127-native-small17-roots-receipts.sh -o "$TMP/harvest.sh"
echo '850bf4ad9d6c01502449a66575f6c02bf9988b82dda8cb445a4234b418f8bb1d  '"$TMP/harvest.sh" | sha256sum -c -
bash "$TMP/harvest.sh" > "$TMP/verified.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 7' "$TMP/verified.log" >/dev/null || { grep '^Q7_NATIVE_' "$TMP/verified.log"; echo 'All seven exact actual receipts not ready; no upload'; exit 2; }
grep '^Q7_NATIVE_HARVEST_ACCEPTED ' "$TMP/verified.log"
mkdir "$TMP/repo"
python3 - "$R" "$TMP/repo" "$TMP/verified.log" <<'PY'
import pathlib,sys,json,hashlib,shutil,re
r,repo,verified=map(pathlib.Path,sys.argv[1:]);allowed={'lineage.json','lint.json','lint.log','ancestors.json','ancestor-stage.log','ancestor-warm.log','verdict.json','check.log','checked.sha256','actual-result.json'}
keys={"p127NativeSmall17R1":"a654b000c851d4331460322c864e6c08b7cc87e95609560fc20734ac26c6373b","p127NativeSmall17R2":"9292e82e749ffaa68fe393d79a0166d60d1b774fc682fe619c7d7315c72369c9","p127NativeSmall17R3":"cccaba82353cf4e623c8742a7a69234c7f45065cddd488d7125892ce10102974","p127NativeSmall17R4":"9a6d78b834b0922d04770f6c6f3e6c629867db75793a401f4a40eb8e99c97d09","p127NativeSmall17R5":"8859aac8c376a60283d76087d65c6042946bee2b60e83ab80b0e5007bacea6ae","p127NativeSmall17R6":"35c1afa748c9aa688c9b96f3c73b10f0ef3147ce58e4b23c1db451dfae540648","p127NativeSmall17R7":"92ce5ae169a1e3f71a4d2d8110f39e19af1345de6d8b9d4d6669f57c2c3d60b7"}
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
manifest={'scope':'P127 native small17 roots7 exact native seven accepted internal reduction receipts only','sourcePack':'6eaaa2bfb5a2f7da4eb7f048874d86794b465fe6','checker':'26b4f6bc54ca49aa93a9f51111849daac01d9519','sourceSHA':keys,'files':paths}
(repo/'MANIFEST.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print('Q7_NATIVE_UPLOAD_FILES',len(paths)+1)
PY
repo=https://github.com/patriciomvera/snake_box.git
ref=refs/heads/checkpoint/c5-p127-native-raw-v1
base=ce847093296b9024d47d6865a7f6ff8d71eda8a0
[[ "$(git ls-remote --heads "$repo" "$ref" | awk '{print $1}')" == "$base" ]]
mkdir "$TMP/append"
git -C "$TMP/append" init -q
git -C "$TMP/append" remote add origin "$repo"
git -C "$TMP/append" fetch -q --depth=1 origin "$ref"
[[ "$(git -C "$TMP/append" rev-parse FETCH_HEAD)" == "$base" ]]
git -C "$TMP/append" checkout -q --detach FETCH_HEAD
for k in p127NativeSmall17R1 p127NativeSmall17R2 p127NativeSmall17R3 p127NativeSmall17R4 p127NativeSmall17R5 p127NativeSmall17R6 p127NativeSmall17R7; do
 [[ ! -e "$TMP/append/$k" ]]; cp -a "$TMP/repo/$k" "$TMP/append/$k"
done
[[ ! -e "$TMP/append/P127-SMALL17-ROOTS-MANIFEST.json" ]]
cp "$TMP/repo/MANIFEST.json" "$TMP/append/P127-SMALL17-ROOTS-MANIFEST.json"
cd "$TMP/append"
git add -- p127NativeSmall17R1 p127NativeSmall17R2 p127NativeSmall17R3 p127NativeSmall17R4 p127NativeSmall17R5 p127NativeSmall17R6 p127NativeSmall17R7 P127-SMALL17-ROOTS-MANIFEST.json
python3 - <<'PY'
import pathlib,json,subprocess,hashlib
name='P127-SMALL17-ROOTS-MANIFEST.json';m=json.loads(pathlib.Path(name).read_text());want=set(m['files'])|{name}
assert all(hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest()==h for f,h in m['files'].items())
diff=[x for x in subprocess.check_output(['git','diff','--cached','--name-status','-z']).decode().split('\0') if x]
assert len(diff)==2*len(want) and set(diff[::2])=={'A'} and set(diff[1::2])==want
PY
git -c user.name='Q7 checker evidence' -c user.email='q7-checker@users.noreply.github.com' commit -q -m 'Append exact seven accepted native P127 small17 root checker receipts'
head="$(git rev-parse HEAD)"
git push --porcelain origin "HEAD:$ref"
[[ "$(git ls-remote --heads origin "$ref" | awk '{print $1}')" == "$head" ]]
git fetch -q --depth=1 origin "$ref"
[[ "$(git rev-parse FETCH_HEAD)" == "$head" ]]
python3 - <<'PY'
import pathlib,subprocess,json,hashlib
for name in ['MANIFEST.json','P127-NEXT-SIX-MANIFEST.json','P127-SMALL17-ROOTS-MANIFEST.json']:
 m=json.loads(pathlib.Path(name).read_text())
 assert subprocess.check_output(['git','show','FETCH_HEAD:'+name])==pathlib.Path(name).read_bytes()
 for p,h in m['files'].items():assert hashlib.sha256(subprocess.check_output(['git','show','FETCH_HEAD:'+p])).hexdigest()==h
 print('Q7_NATIVE_UPLOAD_REMOTE_READBACK_OK',name,len(m['files'])+1)
PY
echo "Q7_NATIVE_UPLOAD_COMMIT $head $ref"
