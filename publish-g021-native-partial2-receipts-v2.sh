#!/usr/bin/env bash
# Publish only actual accepted exact G021 public checker evidence. No source or worktree mutation.
set -euo pipefail
umask 077
[[ $# == 0 ]] || exit 64
export GIT_TERMINAL_PROMPT=0
W=/tmp/q7-g033-native.xxV7rm
R="$W/checkwork-g021/receipts"
TMP="$(mktemp -d /tmp/q7-g021-native-publish.XXXXXXXX)"
echo "Q7_NATIVE_UPLOAD_STAGE $TMP"
curl --proto '=https' -fLsS --retry 3 --retry-delay 5 --retry-all-errors https://raw.githubusercontent.com/patriciomvera/snake_box/391d63c455e1d2ac9df5a706e2ffd9bbfe24563f/harvest-g021-native-partial2-receipts-v2.sh -o "$TMP/harvest.sh"
echo 'f113c041da4549dca020aff86df7875adab35e21c9fbce36279500d55a69b59f  '"$TMP/harvest.sh" | sha256sum -c -
bash "$TMP/harvest.sh" > "$TMP/verified.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 2' "$TMP/verified.log" >/dev/null || { grep '^Q7_NATIVE_' "$TMP/verified.log"; echo 'Both exact actual receipts not ready; no upload'; exit 2; }
grep '^Q7_NATIVE_HARVEST_ACCEPTED ' "$TMP/verified.log"
mkdir "$TMP/repo"
python3 - "$R" "$TMP/repo" <<'PY'
import pathlib,sys,json,hashlib,shutil
r,repo=map(pathlib.Path,sys.argv[1:]);allowed={'lineage.json','lint.json','lint.log','ancestors.json','ancestor-stage.log','ancestor-warm.log','verdict.json','check.log','checked.sha256','actual-result.json'}
keys={"R1221111":"3aed02cb19489dc8b8eee3c8d5a40ea5b4f9555cbb890401e23aed9b72e9e9fb","R1221112":"50f6c353386bd8426d82ff0d5d4270c1504473194bdf705acabbd0b9e481879d"}
sha=lambda b:hashlib.sha256(b).hexdigest()
paths={}
for k,h in keys.items():
 d=r/k;f={x.name for x in d.iterdir() if x.is_file()}
 assert {'lineage.json','lint.json','lint.log','verdict.json','check.log','checked.sha256','actual-result.json'}<=f<=allowed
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
manifest={'scope':'P40331 G021 exact native first two accepted terminal receipts only','sourcePack':'c20c7d426dfc4ed1276e15438bab18a89226ebfb','checker':'26b4f6bc54ca49aa93a9f51111849daac01d9519','sourceSHA':keys,'files':paths}
(repo/'MANIFEST.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print('Q7_NATIVE_UPLOAD_FILES',len(paths)+1)
PY
cd "$TMP/repo"
git init -q
git checkout -q --orphan checkpoint/c5-g021-native-raw-v1
git remote add origin https://github.com/patriciomvera/snake_box.git
[[ "$(git remote get-url origin)" == https://github.com/patriciomvera/snake_box.git ]]
ref=refs/heads/checkpoint/c5-g021-native-raw-v1
old="$(git ls-remote --heads origin "$ref")" || { echo 'Remote read failed'; exit 2; }
[[ -z "$old" ]] || { echo 'Exact receipt branch exists; no overwrite'; exit 2; }
git add -- MANIFEST.json R1221111 R1221112
python3 - <<'PY'
import pathlib,subprocess,json,hashlib
m=json.loads(pathlib.Path('MANIFEST.json').read_text());want=set(m['files'])|{'MANIFEST.json'}
got={x.decode() for x in subprocess.check_output(['git','ls-files','-z']).split(b'\0') if x}
assert got==want and all(hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()==h for p,h in m['files'].items())
PY
git -c user.name='Q7 checker evidence' -c user.email='q7-checker@users.noreply.github.com' commit -q -m 'Preserve exact native G021 first two accepted checker receipts only'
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
