#!/usr/bin/env bash
# Publish only actual accepted exact P127 native mid37-right roots9 public checker evidence. No source or worktree mutation.
set -euo pipefail
umask 077
[[ $# == 0 ]] || exit 64
export GIT_TERMINAL_PROMPT=0
W=/tmp/q7-g033-native.xxV7rm
R="$W/checkwork-p127-native-mid37-right-roots/receipts"
TMP="$(mktemp -d /tmp/q7-p127-native-mid37-right-roots-publish.XXXXXXXX)"
echo "Q7_NATIVE_UPLOAD_STAGE $TMP"
curl --proto '=https' -fLsS --retry 3 --retry-delay 5 --retry-all-errors https://raw.githubusercontent.com/patriciomvera/snake_box/b23b6da069dcfb1a84e4db6cb2731f68e886788b/harvest-p127-native-mid37-right-roots-receipts.sh -o "$TMP/harvest.sh"
echo '247c33bbd12af2267b814d2a3b5885aa6fb1c2ec9ac6527abf15d936e37e9a91  '"$TMP/harvest.sh" | sha256sum -c -
bash "$TMP/harvest.sh" > "$TMP/verified.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 9' "$TMP/verified.log" >/dev/null || { grep '^Q7_NATIVE_' "$TMP/verified.log"; echo 'All nine exact actual receipts not ready; no upload'; exit 2; }
grep '^Q7_NATIVE_HARVEST_ACCEPTED ' "$TMP/verified.log"
mkdir "$TMP/repo"
python3 - "$R" "$TMP/repo" "$TMP/verified.log" <<'PY'
import pathlib,sys,json,hashlib,shutil,re
r,repo,verified=map(pathlib.Path,sys.argv[1:]);allowed={'lineage.json','lint.json','lint.log','ancestors.json','ancestor-stage.log','ancestor-warm.log','verdict.json','check.log','checked.sha256','actual-result.json'}
keys={"p127NativeMid37RightR1":"ce343e44b1b3b4a2b677246eee3144b50fd2b6003d68db117b8558f2e01d677e","p127NativeMid37RightR2":"19cf6f77388e48203cda4ee19881c0e99f0164730c561ceff96428996b87c9c2","p127NativeMid37RightR3":"27cd97a2d116214d32fedf4b85db6bac08613df77740bb498d60548ff40d3bb8","p127NativeMid37RightR4":"28a50efcd082bb5664fae0a44ed28d0337078461edca21a7db9a63f7abcba7fb","p127NativeMid37RightR5":"c5d71a509761cf7b744533250f8b1c54441d9ae42bc42af115b80d9e20c65fda","p127NativeMid37RightR6":"1095462d350f4f5754af8bdebe3d82588c85e724d83267b3c233c9c85162dcb6","p127NativeMid37RightR7":"303177f11031a3473af23b0a746f3b32b3ce43275573ec935989edd321cccc52","p127NativeMid37RightR8":"da904e741d3804c48742734cc22b8f79fa0359907517d4721443a4c6a89b724b","p127NativeMid37RightR9":"fd968bd9591054e8850ba829f5aba62fea979c596470e9253806b9abb24a1f7c"}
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
manifest={'scope':'P127 native mid37-right roots9 exact native nine accepted internal reduction receipts only','sourcePack':'896cb7ff1c0688094a730f4fb2965aad39ea6106','checker':'26b4f6bc54ca49aa93a9f51111849daac01d9519','sourceSHA':keys,'files':paths}
(repo/'MANIFEST.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print('Q7_NATIVE_UPLOAD_FILES',len(paths)+1)
PY
repo=https://github.com/patriciomvera/snake_box.git
ref=refs/heads/checkpoint/c5-p127-native-raw-v1
base=dcfa6ba8d5200393fb970b0db130a32b36c048ef
[[ "$(git ls-remote --heads "$repo" "$ref" | awk '{print $1}')" == "$base" ]]
mkdir "$TMP/append"
git -C "$TMP/append" init -q
git -C "$TMP/append" remote add origin "$repo"
git -C "$TMP/append" fetch -q --depth=1 origin "$ref"
[[ "$(git -C "$TMP/append" rev-parse FETCH_HEAD)" == "$base" ]]
git -C "$TMP/append" checkout -q --detach FETCH_HEAD
for k in p127NativeMid37RightR1 p127NativeMid37RightR2 p127NativeMid37RightR3 p127NativeMid37RightR4 p127NativeMid37RightR5 p127NativeMid37RightR6 p127NativeMid37RightR7 p127NativeMid37RightR8 p127NativeMid37RightR9; do
 [[ ! -e "$TMP/append/$k" ]]; cp -a "$TMP/repo/$k" "$TMP/append/$k"
done
[[ ! -e "$TMP/append/P127-MID37-RIGHT-ROOTS-MANIFEST.json" ]]
cp "$TMP/repo/MANIFEST.json" "$TMP/append/P127-MID37-RIGHT-ROOTS-MANIFEST.json"
cd "$TMP/append"
git add -- p127NativeMid37RightR1 p127NativeMid37RightR2 p127NativeMid37RightR3 p127NativeMid37RightR4 p127NativeMid37RightR5 p127NativeMid37RightR6 p127NativeMid37RightR7 p127NativeMid37RightR8 p127NativeMid37RightR9 P127-MID37-RIGHT-ROOTS-MANIFEST.json
python3 - <<'PY'
import pathlib,json,subprocess,hashlib
name='P127-MID37-RIGHT-ROOTS-MANIFEST.json';m=json.loads(pathlib.Path(name).read_text());want=set(m['files'])|{name}
assert all(hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest()==h for f,h in m['files'].items())
diff=[x for x in subprocess.check_output(['git','diff','--cached','--name-status','-z']).decode().split('\0') if x]
assert len(diff)==2*len(want) and set(diff[::2])=={'A'} and set(diff[1::2])==want
PY
git -c user.name='Q7 checker evidence' -c user.email='q7-checker@users.noreply.github.com' commit -q -m 'Append exact nine accepted native P127 mid37-right root checker receipts'
head="$(git rev-parse HEAD)"
git push --porcelain origin "HEAD:$ref"
[[ "$(git ls-remote --heads origin "$ref" | awk '{print $1}')" == "$head" ]]
git fetch -q --depth=1 origin "$ref"
[[ "$(git rev-parse FETCH_HEAD)" == "$head" ]]
python3 - <<'PY'
import pathlib,subprocess,json,hashlib
for name in ['MANIFEST.json','P127-NEXT-SIX-MANIFEST.json','P127-SMALL17-ROOTS-MANIFEST.json','P127-SMALL19-ROOTS-MANIFEST.json','P127-MID37-ROOTS-MANIFEST.json','P127-MID37-RIGHT-ROOTS-MANIFEST.json']:
 m=json.loads(pathlib.Path(name).read_text())
 assert subprocess.check_output(['git','show','FETCH_HEAD:'+name])==pathlib.Path(name).read_bytes()
 for p,h in m['files'].items():assert hashlib.sha256(subprocess.check_output(['git','show','FETCH_HEAD:'+p])).hexdigest()==h
 print('Q7_NATIVE_UPLOAD_REMOTE_READBACK_OK',name,len(m['files'])+1)
PY
echo "Q7_NATIVE_UPLOAD_COMMIT $head $ref"
