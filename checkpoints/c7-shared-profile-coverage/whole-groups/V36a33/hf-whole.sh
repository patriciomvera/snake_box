#!/usr/bin/env bash
# Public exact whole V36a33 retarget only. No repeated old IDs, no submission.
set -euo pipefail
umask 077
exec /usr/bin/env -i PATH=/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin LANG=C.UTF-8 LC_ALL=C.UTF-8 /bin/bash -s -- "$@" <<'Q7_CLEAN_ENV'
set -euo pipefail
umask 077
mode="${1:---run}"
[[ "$mode" = --run || "$mode" = --verify-only ]] || exit 64
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_CONFIG_NOSYSTEM=1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
work="$(mktemp -d /tmp/v36whole.XXXXXXXX)"
export HOME="$work/home"
export PATH="$HOME/.elan/bin:$PATH"
pkg="$work/pkg"
mkdir -p "$pkg" "$work/run" "$HOME"
echo "HF WORK $work"
python3 -I - "$pkg" <<'PY'
import pathlib,sys,json,hashlib,subprocess
pkg=pathlib.Path(sys.argv[1])
spec=json.loads(r'''{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1","candidate":{"path":"checkpoints/c7-shared-profile-coverage/whole-groups/V36a33/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.lean","ref":"7754f6878fb946a2e85a8639f840909a981743e2","sha256":"3751ae6a9baf4ad117d625d5f5429144b34bcc40f84f971811e90da15a3ce9f2","bytes":470457},"inputs":[{"ref":"38ecd3dc554b3d1a7135446ee6f2f0f7c6ccdad9","path":"checkpoints/c7-shared-profile-coverage/ancestors/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.lean","local":"ancestors/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.lean","sha256":"76a6ee0a77c0a235fb67b3a790c12e3b965465c9533787876b93e03bb2d4df89","bytes":6082},{"ref":"38ecd3dc554b3d1a7135446ee6f2f0f7c6ccdad9","path":"checkpoints/c7-shared-profile-coverage/ancestors/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.lean","local":"ancestors/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.lean","sha256":"583314427162c7a1aaee52b4e6cf2812a2273690883df26801903f9571858a05","bytes":2726},{"ref":"38ecd3dc554b3d1a7135446ee6f2f0f7c6ccdad9","path":"checkpoints/c7-shared-profile-coverage/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.lean","local":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.lean","sha256":"19d4edcadcbe75a7c1c066393eb29ba17130641ed412dab26abb68862b0840f3","bytes":5515},{"ref":"38ecd3dc554b3d1a7135446ee6f2f0f7c6ccdad9","path":"checkpoints/c7-shared-profile-coverage/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.lean","local":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.lean","sha256":"2031f187b83386ee461c651f1cc605c5d09ecd85b7b192379ab7ac8acd195301","bytes":4320}],"tools":[{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/check-leaves.sh","local":"check-leaves.sh","sha256":"83ca8cca8bc5fed8fd145502c1728ba1e66367dc5f6331e5d47d1257cdd4a6a8","bytes":5416},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/validate.py","local":"validate.py","sha256":"df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1","bytes":3451},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/fetch-inputs.py","local":"fetch-inputs.py","sha256":"58efbcb984d4aa4c96a48c592458fa2f2184058636ab74797a20839349b459d6","bytes":1531},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/pins.py","local":"pins.py","sha256":"372cb83fae2055c45c37d93d57df08648dbb2b4a4892626bd30492435fabcf67","bytes":649},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/oma-main.txt","local":"oma-main.txt","sha256":"30fe9af76dedb6acb8371e7457221fc71a90b8f9d5914e50bf9b2ece242ac91a","bytes":41},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/oma-objects.txt","local":"oma-objects.txt","sha256":"f680f3e1630b2ef140f741807e851cd31080a17b5cd16e10283f6c10b4093909","bytes":2082}]}''')
c=spec['candidate']
candidate='proofs/'+spec['target']+'.lean'
def get(x,local):
    path=pkg/local
    path.parent.mkdir(parents=True,exist_ok=True)
    url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+x['ref']+'/'+x['path']
    subprocess.run(['curl','--proto','=https','--max-time','120','--retry','3','--retry-all-errors','-fsSL',url,'-o',str(path)],check=True)
    data=path.read_bytes()
    assert len(data)==x['bytes'] and hashlib.sha256(data).hexdigest()==x['sha256'],local
    return x['sha256']
hashes={candidate:get(c,candidate)}
assert c['bytes']<=524288
for x in spec['tools']+spec['inputs']:hashes[x['local']]=get(x,x['local'])
case={'target':spec['target'],'file':candidate,'sha256':c['sha256'],'inputs':[x['local'] for x in spec['inputs']],'subgoals':0}
(pkg/'cases.json').write_text(json.dumps({'v36whole':case},indent=2)+'\n')
hashes['cases.json']=hashlib.sha256((pkg/'cases.json').read_bytes()).hexdigest()
(pkg/'SHA256SUMS').write_text(''.join(f'{h}  {p}\n' for p,h in sorted(hashes.items())))
print('Q7_HF_PIN v36whole',c['sha256'],c['bytes'],spec['target'],flush=True)
PY
if [[ "$mode" = --verify-only ]]; then exit 0; fi
for c in git curl python3 tar gzip; do command -v "$c" >/dev/null || exit 69; done
if ! command -v gh >/dev/null; then
  if [[ $(id -u) == 0 ]]; then apt-get update -qq && apt-get install -y -qq gh;
  else sudo -n apt-get update -qq && sudo -n apt-get install -y -qq gh; fi
fi
if ! command -v elan >/dev/null; then
  curl --proto '=https' -fsSL --retry 3 https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$work/elan.tar.gz"
  tar -xzf "$work/elan.tar.gz" -C "$work" elan-init
  "$work/elan-init" -y --no-modify-path --default-toolchain none
fi
elan toolchain install "$ELAN_TOOLCHAIN"
lean --version
run="$work/run"
bash "$pkg/check-leaves.sh" probe "$run"
bash "$pkg/check-leaves.sh" warm "$run"
echo "Q7_HF_BEGIN v36whole $(date -u)"
start=$SECONDS
rc=0
GROUP=v36whole bash "$pkg/check-leaves.sh" check "$run" >"$work/check.log" 2>&1 || rc=$?
receipt="$(find "$run" -type f -path '*/v36whole/verdict.json' -print -quit)"
if [[ -n "$receipt" ]]; then
 dest="$(dirname "$receipt")"
 if [[ "$rc" = 0 ]]; then
   (cd "$dest"; sha256sum --quiet -c checked.sha256)
 fi
 python3 -I - "$dest" "$pkg" "$rc" <<'PY'
import base64,gzip,json,pathlib,sys,hashlib,re
p,pkg,rc=pathlib.Path(sys.argv[1]),pathlib.Path(sys.argv[2]),int(sys.argv[3])
c=json.loads((pkg/'cases.json').read_bytes())['v36whole']
sha=lambda b:hashlib.sha256(b).hexdigest()
v=json.loads((p/'verdict.json').read_bytes())
assert v['file']==c['file'] and sha((p/'oma'/c['file']).read_bytes())==c['sha256']
if rc==0:
    assert v['ok'] and v['verdict']=='accepted' and 'OMA guard: ok' in v['log']
    m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
    assert m and set(re.split(r',\s*',m[1].strip()))<={'propext','Classical.choice','Quot.sound'}
files=['checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']
for f in files:
    if not (p/f).is_file():continue
    raw=(p/f).read_bytes();data=base64.b64encode(gzip.compress(raw,mtime=0)).decode()
    chunks=[data[i:i+2400] for i in range(0,len(data),2400)]
    print('Q7_HF_FILE v36whole',f,len(raw),sha(raw),len(chunks),flush=True)
    for i,c in enumerate(chunks,1):print('Q7_HF_RECEIPT v36whole',f,i,len(chunks),c,flush=True)
PY
fi
if [[ "$rc" = 0 ]]; then echo "Q7_HF_ACCEPTED v36whole"; else echo "Q7_HF_UNVERIFIED v36whole exit=$rc"; tail -n 20 "$work/check.log"; fi
echo "Q7_HF_SECONDS v36whole $((SECONDS-start))"
exit "$rc"
Q7_CLEAN_ENV
