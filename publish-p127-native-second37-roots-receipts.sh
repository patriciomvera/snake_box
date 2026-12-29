#!/usr/bin/env bash
# Publish only actual accepted exact P127 native second37 roots8 public checker evidence. No source or worktree mutation.
set -euo pipefail
umask 077
[[ $# == 0 ]] || exit 64
export GIT_TERMINAL_PROMPT=0
W=/tmp/q7-g033-native.xxV7rm
R="$W/checkwork-p127-native-second37-roots/receipts"
TMP="$(mktemp -d /tmp/q7-p127-native-second37-roots-publish.XXXXXXXX)"
echo "Q7_NATIVE_UPLOAD_STAGE $TMP"
curl --proto '=https' -fLsS --retry 3 --retry-delay 5 --retry-all-errors https://raw.githubusercontent.com/patriciomvera/snake_box/37b42f5eadf51f5e36ff67ea79d2bd789a55fcd3/harvest-p127-native-second37-roots-receipts.sh -o "$TMP/harvest.sh"
echo 'a21ae839808d7ea987ed5d29964b729af304e6b7a258a4ada435e660e31f10e7  '"$TMP/harvest.sh" | sha256sum -c -
bash "$TMP/harvest.sh" > "$TMP/verified.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 8' "$TMP/verified.log" >/dev/null || { grep '^Q7_NATIVE_' "$TMP/verified.log"; echo 'All eight exact actual receipts not ready; no upload'; exit 2; }
grep '^Q7_NATIVE_HARVEST_ACCEPTED ' "$TMP/verified.log"
mkdir "$TMP/repo"
python3 - "$R" "$TMP/repo" "$TMP/verified.log" <<'PY'
import pathlib,sys,json,hashlib,shutil,re
r,repo,verified=map(pathlib.Path,sys.argv[1:]);allowed={'lineage.json','lint.json','lint.log','ancestors.json','ancestor-stage.log','ancestor-warm.log','verdict.json','check.log','checked.sha256','actual-result.json'}
keys={"p127NativeSecond37R1":"aea370132223c75f6039128115ae2ce67ad0bcab9b9df27694bcfc5e0b9ac184","p127NativeSecond37R2":"c39c4b9c8681f8e4ecc8c83fba847b3447fabdd3aaab7642cb47eb201497551e","p127NativeSecond37R3":"2dbcf9860277f1ed6d263323b8a41110d91ef11e11a44592e4d44b759b283e40","p127NativeSecond37R4":"f553d4caf5ae11a8a176113e9631b53aee8128f62ee2dd7c26c8f265151c8470","p127NativeSecond37R5":"a00a06c0a1cd14da7908e7fe7535d189397dba0fb9fd23a8a1be88a0b01a1fba","p127NativeSecond37R6":"6785975d2e07114190de0117656da39ec4a1c28145f2de8913ebe9066eefbf58","p127NativeSecond37R7":"cc269e9b8aa1be23697e2668e088a3a19bfd5e976141e7711f19585621a5f1d5","p127NativeSecond37R8":"16fbfa23d9ac9eda989bd256ac37daa51c82b4650cccf487a1a231253a423f44"}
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
manifest={'scope':'P127 native second37 roots8 exact native eight accepted internal reduction receipts only','sourcePack':'6e4d3281a2ae163361a8be0068f7c92d423c220c','checker':'26b4f6bc54ca49aa93a9f51111849daac01d9519','sourceSHA':keys,'files':paths}
(repo/'MANIFEST.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print('Q7_NATIVE_UPLOAD_FILES',len(paths)+1)
PY
repo=https://github.com/patriciomvera/snake_box.git
ref=refs/heads/checkpoint/c5-p127-native-raw-v1
base=2ca5497a18418486ac75b639b9df6881b2473edc
[[ "$(git ls-remote --heads "$repo" "$ref" | awk '{print $1}')" == "$base" ]]
mkdir "$TMP/append"
git -C "$TMP/append" init -q
git -C "$TMP/append" remote add origin "$repo"
git -C "$TMP/append" fetch -q --depth=1 origin "$ref"
[[ "$(git -C "$TMP/append" rev-parse FETCH_HEAD)" == "$base" ]]
git -C "$TMP/append" checkout -q --detach FETCH_HEAD
for k in p127NativeSecond37R1 p127NativeSecond37R2 p127NativeSecond37R3 p127NativeSecond37R4 p127NativeSecond37R5 p127NativeSecond37R6 p127NativeSecond37R7 p127NativeSecond37R8; do
 [[ ! -e "$TMP/append/$k" ]]; cp -a "$TMP/repo/$k" "$TMP/append/$k"
done
[[ ! -e "$TMP/append/P127-SECOND37-ROOTS-MANIFEST.json" ]]
cp "$TMP/repo/MANIFEST.json" "$TMP/append/P127-SECOND37-ROOTS-MANIFEST.json"
cd "$TMP/append"
git add -- p127NativeSecond37R1 p127NativeSecond37R2 p127NativeSecond37R3 p127NativeSecond37R4 p127NativeSecond37R5 p127NativeSecond37R6 p127NativeSecond37R7 p127NativeSecond37R8 P127-SECOND37-ROOTS-MANIFEST.json
python3 - <<'PY'
import pathlib,json,subprocess,hashlib
name='P127-SECOND37-ROOTS-MANIFEST.json';m=json.loads(pathlib.Path(name).read_text());want=set(m['files'])|{name}
assert all(hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest()==h for f,h in m['files'].items())
diff=[x for x in subprocess.check_output(['git','diff','--cached','--name-status','-z']).decode().split('\0') if x]
assert len(diff)==2*len(want) and set(diff[::2])=={'A'} and set(diff[1::2])==want
PY
git -c user.name='Q7 checker evidence' -c user.email='q7-checker@users.noreply.github.com' commit -q -m 'Append exact eight accepted native P127 second37 root checker receipts'
head="$(git rev-parse HEAD)"
git push --porcelain origin "HEAD:$ref"
[[ "$(git ls-remote --heads origin "$ref" | awk '{print $1}')" == "$head" ]]
git fetch -q --depth=1 origin "$ref"
[[ "$(git rev-parse FETCH_HEAD)" == "$head" ]]
python3 - <<'PY'
import pathlib,subprocess,json,hashlib
for name in ['MANIFEST.json','P127-NEXT-SIX-MANIFEST.json','P127-SMALL17-ROOTS-MANIFEST.json','P127-SMALL19-ROOTS-MANIFEST.json','P127-MID37-ROOTS-MANIFEST.json','P127-MID37-RIGHT-ROOTS-MANIFEST.json','P127-SECOND37-ROOTS-MANIFEST.json']:
 m=json.loads(pathlib.Path(name).read_text())
 assert subprocess.check_output(['git','show','FETCH_HEAD:'+name])==pathlib.Path(name).read_bytes()
 for p,h in m['files'].items():assert hashlib.sha256(subprocess.check_output(['git','show','FETCH_HEAD:'+p])).hexdigest()==h
 print('Q7_NATIVE_UPLOAD_REMOTE_READBACK_OK',name,len(m['files'])+1)
PY
echo "Q7_NATIVE_UPLOAD_COMMIT $head $ref"
