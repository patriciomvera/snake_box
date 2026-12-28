#!/usr/bin/env bash
# Publish only actual accepted exact G013014 public checker evidence. No source or worktree mutation.
set -euo pipefail
umask 077
[[ $# == 0 ]] || exit 64
export GIT_TERMINAL_PROMPT=0
W=/tmp/q7-g033-native.xxV7rm
R="$W/checkwork-g013014/receipts"
TMP="$(mktemp -d /tmp/q7-g013014-native-publish.XXXXXXXX)"
echo "Q7_NATIVE_UPLOAD_STAGE $TMP"
curl --proto '=https' -fLsS --retry 3 --retry-delay 5 --retry-all-errors https://raw.githubusercontent.com/patriciomvera/snake_box/47c0f80c50049255d7d4d60928a92c71dfa75d7a/harvest-g013014-native-receipts.sh -o "$TMP/harvest.sh"
echo '158366a0ba279f075234a39ca940fb6eb2bdaeb5a616e58aa400b89b215f2301  '"$TMP/harvest.sh" | sha256sum -c -
bash "$TMP/harvest.sh" > "$TMP/verified.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 8' "$TMP/verified.log" >/dev/null || { grep '^Q7_NATIVE_' "$TMP/verified.log"; echo 'All eight exact actual receipts not ready; no upload'; exit 2; }
grep '^Q7_NATIVE_HARVEST_ACCEPTED ' "$TMP/verified.log"
mkdir "$TMP/repo"
python3 - "$R" "$TMP/repo" <<'PY'
import pathlib,sys,json,hashlib,shutil
r,repo=map(pathlib.Path,sys.argv[1:]);allowed={'lineage.json','lint.json','lint.log','ancestors.json','ancestor-stage.log','ancestor-warm.log','verdict.json','check.log','checked.sha256'}
keys={"R122111":"f5f3476a2bbeca1a4b865ffd3ccb42ece46a00c984f50953bd42fa810d451e85","R122112":"91b8b0f33a01a980bc13b3e2a78afca238569d91f60afe6cadac9bdb928fd08a","R122121":"ad7974d9a951471d2db8bd419167b8005cafc1867d39b167ee5e67352e2a54a3","R122122":"a7c3bb8de56fde4d1bf107c0cd430627e886ed4d3c8ab632e580ae75d7143e66","R122211":"1c0fc8bdf99a7493ff4477d1ecad20ac0b23d62cd3fe0d5e0e5bf6e1e5f2784a","R122212":"d34aea73ed49122e84138abdd5dc753545439127401ec55eb3a4ef1ccc54d807","R122221":"e9e730633672d66e269dedffa71fd2dde875a9f0bc69a944aee65fd19e000ce8","R122222":"76c74fbe7d1dcc86e795414bde5096df6666dee3c3fa650452ffd1df7b4b8653"}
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
manifest={'scope':'P40331 G013014 exact native official accepted reduction receipts only','sourcePack':'c20c7d426dfc4ed1276e15438bab18a89226ebfb','checker':'26b4f6bc54ca49aa93a9f51111849daac01d9519','sourceSHA':keys,'files':paths}
(repo/'MANIFEST.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print('Q7_NATIVE_UPLOAD_FILES',len(paths)+1)
PY
cd "$TMP/repo"
git init -q
git checkout -q --orphan checkpoint/c5-g013014-native-raw-v1
git remote add origin https://github.com/patriciomvera/snake_box.git
[[ "$(git remote get-url origin)" == https://github.com/patriciomvera/snake_box.git ]]
ref=refs/heads/checkpoint/c5-g013014-native-raw-v1
old="$(git ls-remote --heads origin "$ref")" || { echo 'Remote read failed'; exit 2; }
[[ -z "$old" ]] || { echo 'Exact receipt branch exists; no overwrite'; exit 2; }
git add -- MANIFEST.json R122111 R122112 R122121 R122122 R122211 R122212 R122221 R122222
python3 - <<'PY'
import pathlib,subprocess,json,hashlib
m=json.loads(pathlib.Path('MANIFEST.json').read_text());want=set(m['files'])|{'MANIFEST.json'}
got={x.decode() for x in subprocess.check_output(['git','ls-files','-z']).split(b'\0') if x}
assert got==want and all(hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()==h for p,h in m['files'].items())
PY
git -c user.name='Q7 checker evidence' -c user.email='q7-checker@users.noreply.github.com' commit -q -m 'Preserve exact native G013014 accepted checker receipts only'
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
