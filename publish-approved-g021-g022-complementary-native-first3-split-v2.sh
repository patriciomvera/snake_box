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
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/c2b63baa20abc980c7e0c10675ee390cfb032601/harvest-complementary-native-next-receipts-v2.sh' -o "$TMP/harvest-next.sh"
echo 'd35fb6ccbcad188cf2ced26a4de6bf8339090a9077583d6e02f3b3b89c58e41d  '"$TMP/harvest-root.sh" | sha256sum -c -
echo '95a9ab0c2293bf57b9a2cecc75ccec185cd958db1ccb9b6a578bc02763ce20af  '"$TMP/harvest-next.sh" | sha256sum -c -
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
# Both finished receipt batches have passed the full scanner before either upload.
# G021 append only to the exact already published old two-receipt head; preserve all old files.
repo=https://github.com/patriciomvera/snake_box.git
ref21=refs/heads/checkpoint/c5-g021-native-raw-v1
ref22=refs/heads/checkpoint/c5-g022-native-raw-v1
base21=6e9d0423963fb3c022dc0ed77661a312a1c56bbf
[[ "$(git ls-remote --heads "$repo" "$ref21" | awk '{print $1}')" == "$base21" ]]
[[ -z "$(git ls-remote --heads "$repo" "$ref22")" ]]
python3 - "$TMP/repo" <<'PY'
import pathlib,json,sys
p=pathlib.Path(sys.argv[1]);m=json.loads((p/'MANIFEST.json').read_text())
for group,keys in [('G021',['R1221121_root','R1221121_inherited']),('G022',['R1222111_root'])]:
 n=dict(m);n['scope']='P40331 '+group+' exact native complementary accepted receipts only';n['sourceSHA']={k:m['sourceSHA'][k] for k in keys};n['files']={k:v for k,v in m['files'].items() if k.split('/')[0] in keys}
 (p/(group+'-COMPLEMENTARY-MANIFEST.json')).write_text(json.dumps(n,indent=2,sort_keys=True)+'\n')
PY
mkdir "$TMP/g021" "$TMP/g022"
git -C "$TMP/g021" init -q
git -C "$TMP/g021" remote add origin "$repo"
git -C "$TMP/g021" fetch -q --depth=1 origin "$ref21"
[[ "$(git -C "$TMP/g021" rev-parse FETCH_HEAD)" == "$base21" ]]
git -C "$TMP/g021" checkout -q --detach FETCH_HEAD
for f in R1221121_root R1221121_inherited G021-COMPLEMENTARY-MANIFEST.json; do
 [[ ! -e "$TMP/g021/$f" ]]; cp -a "$TMP/repo/$f" "$TMP/g021/$f"
done
git -C "$TMP/g021" add -- R1221121_root R1221121_inherited G021-COMPLEMENTARY-MANIFEST.json
git -C "$TMP/g022" init -q
git -C "$TMP/g022" checkout -q --orphan checkpoint/c5-g022-native-raw-v1
git -C "$TMP/g022" remote add origin "$repo"
cp -a "$TMP/repo/R1222111_root" "$TMP/repo/G022-COMPLEMENTARY-MANIFEST.json" "$TMP/g022/"
git -C "$TMP/g022" add -- R1222111_root G022-COMPLEMENTARY-MANIFEST.json
python3 - "$TMP" <<'PY'
import pathlib,sys,json,subprocess,hashlib
p=pathlib.Path(sys.argv[1]);sha=lambda b:hashlib.sha256(b).hexdigest()
for group in ['G021','G022']:
 d=p/group.lower();name=group+'-COMPLEMENTARY-MANIFEST.json';m=json.loads((d/name).read_text());want=set(m['files'])|{name}
 assert all(sha((d/f).read_bytes())==h for f,h in m['files'].items())
 if group=='G021':
  diff=subprocess.check_output(['git','diff','--cached','--name-status','-z'],cwd=d).decode().split('\0');diff=[x for x in diff if x]
  assert len(diff)==2*len(want) and set(diff[::2])=={'A'} and set(diff[1::2])==want
 else:
  got={x.decode() for x in subprocess.check_output(['git','ls-files','-z'],cwd=d).split(b'\0') if x};assert got==want
print('Q7_NATIVE_UPLOAD_EXACT_SPLIT_STAGED')
PY
for pair in "G021:$ref21" "G022:$ref22"; do
 group="${pair%%:*}";ref="${pair#*:}";d="$TMP/${group,,}"
 cd "$d"
 git -c user.name='Q7 checker evidence' -c user.email='q7-checker@users.noreply.github.com' commit -q -m "Append exact $group accepted complementary checker receipts only"
 head="$(git rev-parse HEAD)"
 git push --porcelain origin "HEAD:$ref"
 [[ "$(git ls-remote --heads origin "$ref" | awk '{print $1}')" == "$head" ]]
 git fetch -q --depth=1 origin "$ref"
 [[ "$(git rev-parse FETCH_HEAD)" == "$head" ]]
 python3 - "$group" <<'PY'
import pathlib,subprocess,json,hashlib,sys
name=sys.argv[1]+'-COMPLEMENTARY-MANIFEST.json';m=json.loads(pathlib.Path(name).read_text())
assert subprocess.check_output(['git','show','FETCH_HEAD:'+name])==pathlib.Path(name).read_bytes()
for p,h in m['files'].items():assert hashlib.sha256(subprocess.check_output(['git','show','FETCH_HEAD:'+p])).hexdigest()==h
if sys.argv[1]=='G021':
 old=json.loads(pathlib.Path('MANIFEST.json').read_text())
 assert subprocess.check_output(['git','show','FETCH_HEAD:MANIFEST.json'])==pathlib.Path('MANIFEST.json').read_bytes()
 for p,h in old['files'].items():assert hashlib.sha256(subprocess.check_output(['git','show','FETCH_HEAD:'+p])).hexdigest()==h
print('Q7_NATIVE_UPLOAD_REMOTE_READBACK_OK',sys.argv[1],len(m['files'])+1)
PY
 echo "Q7_NATIVE_UPLOAD_COMMIT $head $ref"
done
echo Q7_EXACT_APPROVED_COMPLEMENTARY_BACKUPS_FIRST3_COMPLETE
