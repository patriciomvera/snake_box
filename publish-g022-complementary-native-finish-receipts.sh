#!/usr/bin/env bash
# Publish only actual accepted exact G022 new-only complementary public checker evidence. No source or worktree mutation.
set -euo pipefail
umask 077
[[ $# == 0 ]] || exit 64
export GIT_TERMINAL_PROMPT=0
W=/tmp/q7-g033-native.xxV7rm
R="$W"
TMP="$(mktemp -d /tmp/q7-g022-complementary-finish-native-publish.XXXXXXXX)"
echo "Q7_NATIVE_UPLOAD_STAGE $TMP"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/4e86d58093661d79b71d3764e2cd1436fb0978d8/harvest-complementary-native-g022-finish-receipts.sh' -o "$TMP/harvest.sh"
echo '85367c6d4d748abb2a97cdc9aca9b57f61139dc68300b952e8fb5cfd8cb13170  '"$TMP/harvest.sh" | sha256sum -c -
bash "$TMP/harvest.sh" > "$TMP/verified.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 2' "$TMP/verified.log"
grep '^Q7_NATIVE_HARVEST_ACCEPTED ' "$TMP/verified.log"
mkdir "$TMP/repo"
python3 - "$R" "$TMP/repo" <<'PY'
import pathlib,sys,json,hashlib,shutil,re
r,repo=map(pathlib.Path,sys.argv[1:]);allowed={'lineage.json','lint.json','lint.log','ancestors.json','ancestor-stage.log','ancestor-warm.log','verdict.json','check.log','checked.sha256'}
keys={"R1222111_inherited":"cc6e51538e684ca44aa490271ebfa33eb0766401269b8ae9ca0b9e81d4c16989","R1222111_new":"36a9cec5f110062e897554fcb1d60761cb280378fe8fcd25cfa08bb934763b15"}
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
for k,h in keys.items():
 d=r/'checkwork-complementary-g022-finish'/'receipts'/k;f={x.name for x in d.iterdir() if x.is_file()}
 assert {'lineage.json','lint.json','lint.log','verdict.json','check.log','checked.sha256'}<=f<=allowed
 assert json.loads((d/'lineage.json').read_text())['sourceSHA']==h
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
manifest={'scope':'P40331 G022 new-only complementary exact native two accepted complementary inherited and new children receipts only','sourcePack':'73e8c1272de98d8bebad1d5714d75314348a316d','checker':'26b4f6bc54ca49aa93a9f51111849daac01d9519','sourceSHA':keys,'files':paths}
(repo/'MANIFEST.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print('Q7_NATIVE_UPLOAD_FILES',len(paths)+1)
PY
repo=https://github.com/patriciomvera/snake_box.git
ref=refs/heads/checkpoint/c5-g022-native-raw-v1
base=4f88edcfd166e904150eaac08e614e62c888906d
[[ "$(git ls-remote --heads "$repo" "$ref" | awk '{print $1}')" == "$base" ]]
mkdir "$TMP/g022"
git -C "$TMP/g022" init -q
git -C "$TMP/g022" remote add origin "$repo"
git -C "$TMP/g022" fetch -q --depth=1 origin "$ref"
[[ "$(git -C "$TMP/g022" rev-parse FETCH_HEAD)" == "$base" ]]
git -C "$TMP/g022" checkout -q --detach FETCH_HEAD
[[ ! -e "$TMP/g022/R1222111_inherited" && ! -e "$TMP/g022/R1222111_new" && ! -e "$TMP/g022/G022-FINISH-MANIFEST.json" ]]
cp -a "$TMP/repo/R1222111_inherited" "$TMP/repo/R1222111_new" "$TMP/g022/"
cp "$TMP/repo/MANIFEST.json" "$TMP/g022/G022-FINISH-MANIFEST.json"
cd "$TMP/g022"
git add -- R1222111_inherited R1222111_new G022-FINISH-MANIFEST.json
python3 - <<'PY'
import pathlib,json,subprocess,hashlib
name='G022-FINISH-MANIFEST.json';m=json.loads(pathlib.Path(name).read_text());want=set(m['files'])|{name}
assert all(hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest()==h for f,h in m['files'].items())
diff=[x for x in subprocess.check_output(['git','diff','--cached','--name-status','-z']).decode().split('\0') if x]
assert len(diff)==2*len(want) and set(diff[::2])=={'A'} and set(diff[1::2])==want
PY
git -c user.name='Q7 checker evidence' -c user.email='q7-checker@users.noreply.github.com' commit -q -m 'Append exact accepted G022 two complementary terminal checker receipts'
head="$(git rev-parse HEAD)"
git push --porcelain origin "HEAD:$ref"
[[ "$(git ls-remote --heads origin "$ref" | awk '{print $1}')" == "$head" ]]
git fetch -q --depth=1 origin "$ref"
[[ "$(git rev-parse FETCH_HEAD)" == "$head" ]]
python3 - <<'PY'
import pathlib,subprocess,json,hashlib
for name in ['G022-COMPLEMENTARY-MANIFEST.json','G022-FINISH-MANIFEST.json']:
 m=json.loads(pathlib.Path(name).read_text())
 assert subprocess.check_output(['git','show','FETCH_HEAD:'+name])==pathlib.Path(name).read_bytes()
 for p,h in m['files'].items():assert hashlib.sha256(subprocess.check_output(['git','show','FETCH_HEAD:'+p])).hexdigest()==h
 print('Q7_NATIVE_UPLOAD_REMOTE_READBACK_OK',name,len(m['files'])+1)
PY
echo "Q7_NATIVE_UPLOAD_COMMIT $head $ref"
