#!/usr/bin/env bash
# Publish only actual accepted exact G021/G022 complementary public checker evidence. No source or worktree mutation.
set -euo pipefail
umask 077
[[ $# == 0 ]] || exit 64
export GIT_TERMINAL_PROMPT=0
W=/tmp/q7-g033-native.xxV7rm
R="$W"
TMP="$(mktemp -d /tmp/q7-g021-g022-complementary-native-publish.XXXXXXXX)"
echo "Q7_NATIVE_UPLOAD_STAGE $TMP"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/ca3d48acfb30a6e14dcba0ca50d1b4986a254c0b/harvest-complementary-native-root-receipt.sh' -o "$TMP/harvest-root.sh"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/bf045e910f1960355eacbc947a4d80fb9a72d7d6/harvest-complementary-native-next-receipts.sh' -o "$TMP/harvest-next.sh"
echo 'd35fb6ccbcad188cf2ced26a4de6bf8339090a9077583d6e02f3b3b89c58e41d  '"$TMP/harvest-root.sh" | sha256sum -c -
echo 'f1b5b8bc99497b7acbf4f442830e275d16421dc7df48262d23a903208b4ab3be  '"$TMP/harvest-next.sh" | sha256sum -c -
bash "$TMP/harvest-root.sh" > "$TMP/verified-root.log"
bash "$TMP/harvest-next.sh" > "$TMP/verified-next.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 1' "$TMP/verified-root.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 2' "$TMP/verified-next.log"
grep '^Q7_NATIVE_HARVEST_ACCEPTED ' "$TMP/verified-root.log" "$TMP/verified-next.log"
mkdir "$TMP/repo"
python3 - "$R" "$TMP/repo" <<'PY'
import pathlib,sys,json,hashlib,shutil,re
r,repo=map(pathlib.Path,sys.argv[1:]);allowed={'lineage.json','lint.json','lint.log','ancestors.json','ancestor-stage.log','ancestor-warm.log','verdict.json','check.log','checked.sha256'}
keys={"R1221121_root":"1ad699679483ccb91201868e32b19313a8cb41677f455c0343e8ea1971b67293","R1221121_inherited":"3edcb4c41311d6dc04c3dbab16ac1afdc165f19ac83754862bdeae98d08e305c","R1222111_root":"0460cdccd331daf3702693bbdcf24de21a13bb1df378fe2601f63b8e5883cc82"}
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
 d=r/('checkwork-complementary-native' if k=='R1221121_root' else 'checkwork-complementary-next')/'receipts'/k;f={x.name for x in d.iterdir() if x.is_file()}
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
manifest={'scope':'P40331 G021/G022 complementary exact native three accepted complementary root/inherited receipts only','sourcePack':'73e8c1272de98d8bebad1d5714d75314348a316d','checker':'26b4f6bc54ca49aa93a9f51111849daac01d9519','sourceSHA':keys,'files':paths}
(repo/'MANIFEST.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print('Q7_NATIVE_UPLOAD_FILES',len(paths)+1)
PY
cd "$TMP/repo"
git init -q
git checkout -q --orphan checkpoint/c5-g021-g022-complementary-native-raw-v1
git remote add origin https://github.com/patriciomvera/snake_box.git
[[ "$(git remote get-url origin)" == https://github.com/patriciomvera/snake_box.git ]]
ref=refs/heads/checkpoint/c5-g021-g022-complementary-native-raw-v1
old="$(git ls-remote --heads origin "$ref")" || { echo 'Remote read failed'; exit 2; }
[[ -z "$old" ]] || { echo 'Exact receipt branch exists; no overwrite'; exit 2; }
git add -- MANIFEST.json R1221121_root R1221121_inherited R1222111_root
python3 - <<'PY'
import pathlib,subprocess,json,hashlib
m=json.loads(pathlib.Path('MANIFEST.json').read_text());want=set(m['files'])|{'MANIFEST.json'}
got={x.decode() for x in subprocess.check_output(['git','ls-files','-z']).split(b'\0') if x}
assert got==want and all(hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()==h for p,h in m['files'].items())
PY
git -c user.name='Q7 checker evidence' -c user.email='q7-checker@users.noreply.github.com' commit -q -m 'Preserve exact native G021/G022 complementary three accepted checker receipts only'
head="$(git rev-parse HEAD)"
git push --porcelain origin "HEAD:$ref"
[[ "$(git ls-remote --heads origin "$ref" | awk '{print $1}')" == "$head" ]]
git fetch -q --depth=1 origin "$ref"
[[ "$(git rev-parse FETCH_HEAD)" == "$head" ]]
python3 - <<'PY'
import pathlib,subprocess,json,hashlib
m=json.loads(pathlib.Path('MANIFEST.json').read_text())
assert subprocess.check_output(['git','show','FETCH_HEAD:MANIFEST.json'])==pathlib.Path('MANIFEST.json').read_bytes()
for p,h in m['files'].items():assert hashlib.sha256(subprocess.check_output(['git','show','FETCH_HEAD:'+p])).hexdigest()==h
print('Q7_NATIVE_UPLOAD_REMOTE_READBACK_OK',len(m['files'])+1)
PY
echo "Q7_NATIVE_UPLOAD_COMMIT $head $ref"
