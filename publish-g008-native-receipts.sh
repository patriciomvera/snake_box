#!/usr/bin/env bash
# Publish only actual accepted exact G008 public checker evidence. No source or worktree mutation.
set -euo pipefail
umask 077
[[ $# == 0 ]] || exit 64
export GIT_TERMINAL_PROMPT=0
W=/tmp/q7-g033-native.xxV7rm
R="$W/checkwork-g008/receipts"
TMP="$(mktemp -d /tmp/q7-g008-native-publish.XXXXXXXX)"
echo "Q7_NATIVE_UPLOAD_STAGE $TMP"
curl --proto '=https' -fLsS --retry 3 --retry-delay 5 --retry-all-errors https://raw.githubusercontent.com/patriciomvera/snake_box/ba6deeddc544a34ac1e565c6436f981006a15b90/harvest-g008-native-receipts.sh -o "$TMP/harvest.sh"
echo '5ee2bc964952f1004bbe7462e79f3efe974d640fa28e3faf1a7aa73153d2d632  '"$TMP/harvest.sh" | sha256sum -c -
bash "$TMP/harvest.sh" > "$TMP/verified.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 4' "$TMP/verified.log" >/dev/null || { grep '^Q7_NATIVE_' "$TMP/verified.log"; echo 'All four exact actual receipts not ready; no upload'; exit 2; }
grep '^Q7_NATIVE_HARVEST_ACCEPTED ' "$TMP/verified.log"
mkdir "$TMP/repo"
python3 - "$R" "$TMP/repo" <<'PY'
import pathlib,sys,json,hashlib,shutil
r,repo=map(pathlib.Path,sys.argv[1:]);allowed={'lineage.json','lint.json','lint.log','ancestors.json','ancestor-stage.log','ancestor-warm.log','verdict.json','check.log','checked.sha256'}
keys={"R12211":"5afb6777d2fe4ed3718d5b836c1bd9a3db2d2ab2b177b8464dbbcd8e94953c7d","R12212":"6f849fcf53884e3e72dea8115a4a838367d1d51345ce6fc4e7770c4adfdf3e63","R12221":"59d21f378b3cc9f9eb4be8bc44f9bc5e2c528b530ba21f6a07d6132a92d1dad0","R12222":"3e3371570e5386d1555abec4b00713d15fe13349ea07b97869a1801c54cb1ce4"}
sha=lambda b:hashlib.sha256(b).hexdigest()
paths={}
for k,h in keys.items():
 d=r/k;f={x.name for x in d.iterdir() if x.is_file()}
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
  (dest/n).write_bytes(data);paths[k+'/'+n]=sha(data)
manifest={'scope':'P40331 G008 exact native official accepted reduction receipts only','sourcePack':'c20c7d426dfc4ed1276e15438bab18a89226ebfb','checker':'26b4f6bc54ca49aa93a9f51111849daac01d9519','sourceSHA':keys,'files':paths}
(repo/'MANIFEST.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print('Q7_NATIVE_UPLOAD_FILES',len(paths)+1)
PY
cd "$TMP/repo"
git init -q
git checkout -q --orphan checkpoint/c5-g008-native-raw-v1
git remote add origin https://github.com/patriciomvera/snake_box.git
[[ "$(git remote get-url origin)" == https://github.com/patriciomvera/snake_box.git ]]
ref=refs/heads/checkpoint/c5-g008-native-raw-v1
old="$(git ls-remote --heads origin "$ref")" || { echo 'Remote read failed'; exit 2; }
[[ -z "$old" ]] || { echo 'Exact receipt branch exists; no overwrite'; exit 2; }
git add -- MANIFEST.json R12211 R12212 R12221 R12222
python3 - <<'PY'
import pathlib,subprocess,json,hashlib
m=json.loads(pathlib.Path('MANIFEST.json').read_text());want=set(m['files'])|{'MANIFEST.json'}
got={x.decode() for x in subprocess.check_output(['git','ls-files','-z']).split(b'\0') if x}
assert got==want and all(hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()==h for p,h in m['files'].items())
PY
git -c user.name='Q7 checker evidence' -c user.email='q7-checker@users.noreply.github.com' commit -q -m 'Preserve exact native G008 accepted checker receipts only'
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
