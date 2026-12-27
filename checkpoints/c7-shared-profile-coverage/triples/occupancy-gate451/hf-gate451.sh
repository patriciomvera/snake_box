#!/usr/bin/env bash
# Exact TripleB physical occupancy leaf451, both peel signs, 1 archived resolution. No submit/new SAT.
set -euo pipefail
umask 077
exec /usr/bin/env -i PATH=/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin LANG=C.UTF-8 LC_ALL=C.UTF-8 /bin/bash -s -- "$@" <<'Q7_CLEAN_ENV'
set -euo pipefail
umask 077
mode="${1:---run}"
[[ "$mode" = --run || "$mode" = --verify-only ]] || exit 64
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_CONFIG_NOSYSTEM=1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
work="$(mktemp -d /tmp/tripb451.XXXXXXXX)"
export HOME="$work/home"
export PATH="$HOME/.elan/bin:$PATH"
pkg="$work/pkg"
mkdir -p "$pkg" "$work/run" "$HOME"
echo "HF WORK $work"
python3 -I - "$pkg" <<'PY'
import pathlib,sys,json,hashlib,subprocess
pkg=pathlib.Path(sys.argv[1])
spec=json.loads(r'''{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3","candidate":{"path":"checkpoints/c7-shared-profile-coverage/triples/occupancy-gate451/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.lean","ref":"2c786b29d8f38ce503831494e9470f2ac50a4bf4","sha256":"5d3f58cd9f928405f6be003e5d872d1de53794bea246f74e8a05264635a8ff90","bytes":66547},"inputs":[{"ref":"c13d0ae334329102f5280c6222e9c038cc39e57c","path":"checkpoints/juanito-c5-c7/c7/original_submission/upstream_parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.lean","local":"ancestors/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.lean","sha256":"76a6ee0a77c0a235fb67b3a790c12e3b965465c9533787876b93e03bb2d4df89","bytes":6082},{"ref":"c13d0ae334329102f5280c6222e9c038cc39e57c","path":"checkpoints/juanito-c5-c7/c7/original_submission/upstream_parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.lean","local":"ancestors/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.lean","sha256":"cd645c3ae9cd6e123dd0654a414b51cd7cc2b3ac13048cd5654cc21652a75721","bytes":2636},{"ref":"c13d0ae334329102f5280c6222e9c038cc39e57c","path":"checkpoints/juanito-c5-c7/c7/original_submission/upstream_parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.lean","local":"ancestors/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.lean","sha256":"244f5d0509fa645f474b62968dab802319cc95286eddeefa76b311edbd37989a","bytes":3196},{"ref":"423048a028ea262e93d67fce1b4c3bdaa82b5d79","path":"checkpoints/q7-terminal/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.lean","local":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.lean","sha256":"326d1c134041b4340f82745d7b95d53a0e18fc83e84c1b70960a524e85128892","bytes":3484},{"ref":"c13d0ae334329102f5280c6222e9c038cc39e57c","path":"checkpoints/juanito-c5-c7/c7/compact_emission/v22_gates/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean","local":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean","sha256":"0162133dd98f9d5f7c18acf3afdb202f24af2689429ae3dab20abb3654cc99e8","bytes":5571},{"ref":"c13d0ae334329102f5280c6222e9c038cc39e57c","path":"checkpoints/juanito-c5-c7/c7/compact_emission/v22_gates/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean","local":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean","sha256":"8ce9df29ff9fa22fb0dbcb7f599c419a512eef063f5352fbf07d9d53c576adff","bytes":1640},{"ref":"2c786b29d8f38ce503831494e9470f2ac50a4bf4","path":"checkpoints/c7-shared-profile-coverage/triples/occupancy-gate451/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean","local":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean","sha256":"6afee0d09f01814eb73352477618d82153c1683be0b5c9deb3487a04633196ed","bytes":3983},{"ref":"2c786b29d8f38ce503831494e9470f2ac50a4bf4","path":"checkpoints/c7-shared-profile-coverage/triples/occupancy-gate451/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean","local":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean","sha256":"9b3a6fda3243dcc5c2278141b507cdb1b45e2c323e94b911c70476fb54ce0b2d","bytes":4619},{"ref":"2c786b29d8f38ce503831494e9470f2ac50a4bf4","path":"checkpoints/c7-shared-profile-coverage/triples/occupancy-gate451/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.lean","local":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.lean","sha256":"b8aebccd0e5a5b136bee3c437d52b2dc96a7c84300b042b127453415c8de5937","bytes":5255},{"ref":"2c786b29d8f38ce503831494e9470f2ac50a4bf4","path":"checkpoints/c7-shared-profile-coverage/triples/occupancy-gate451/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.lean","local":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.lean","sha256":"b7d794705c36418bf9627c55a58ba32e147c0513022ec82d1f433d8e57bff5ff","bytes":5891}],"tools":[{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/check-leaves.sh","local":"check-leaves.sh","sha256":"83ca8cca8bc5fed8fd145502c1728ba1e66367dc5f6331e5d47d1257cdd4a6a8","bytes":5416},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/validate.py","local":"validate.py","sha256":"df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1","bytes":3451},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/fetch-inputs.py","local":"fetch-inputs.py","sha256":"58efbcb984d4aa4c96a48c592458fa2f2184058636ab74797a20839349b459d6","bytes":1531},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/pins.py","local":"pins.py","sha256":"372cb83fae2055c45c37d93d57df08648dbb2b4a4892626bd30492435fabcf67","bytes":649},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/oma-main.txt","local":"oma-main.txt","sha256":"30fe9af76dedb6acb8371e7457221fc71a90b8f9d5914e50bf9b2ece242ac91a","bytes":41},{"ref":"1bad48cf51f521b85ebc401a9e80a0de29611089","path":"checkpoints/q7-terminal/oma-objects.txt","local":"oma-objects.txt","sha256":"f680f3e1630b2ef140f741807e851cd31080a17b5cd16e10283f6c10b4093909","bytes":2082}]}''')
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
(pkg/'cases.json').write_text(json.dumps({'tripb451':case},indent=2)+'\n')
hashes['cases.json']=hashlib.sha256((pkg/'cases.json').read_bytes()).hexdigest()
(pkg/'SHA256SUMS').write_text(''.join(f'{h}  {p}\n' for p,h in sorted(hashes.items())))
print('Q7_HF_PIN tripb451',c['sha256'],c['bytes'],spec['target'],flush=True)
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
echo "Q7_HF_BEGIN tripb451 $(date -u)"
start=$SECONDS
rc=0
GROUP=tripb451 bash "$pkg/check-leaves.sh" check "$run" >"$work/check.log" 2>&1 || rc=$?
receipt="$(find "$run" -type f -path '*/tripb451/verdict.json' -print -quit)"
if [[ -n "$receipt" ]]; then
 dest="$(dirname "$receipt")"
 if [[ "$rc" = 0 ]]; then
   (cd "$dest"; sha256sum --quiet -c checked.sha256)
 fi
 python3 -I - "$dest" "$pkg" "$rc" <<'PY'
import base64,gzip,json,pathlib,sys,hashlib,re
p,pkg,rc=pathlib.Path(sys.argv[1]),pathlib.Path(sys.argv[2]),int(sys.argv[3])
c=json.loads((pkg/'cases.json').read_bytes())['tripb451']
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
    print('Q7_HF_FILE tripb451',f,len(raw),sha(raw),len(chunks),flush=True)
    for i,c in enumerate(chunks,1):print('Q7_HF_RECEIPT tripb451',f,i,len(chunks),c,flush=True)
PY
fi
if [[ "$rc" = 0 ]]; then echo "Q7_HF_ACCEPTED tripb451"; else echo "Q7_HF_UNVERIFIED tripb451 exit=$rc"; tail -n 20 "$work/check.log"; fi
echo "Q7_HF_SECONDS tripb451 $((SECONDS-start))"
exit "$rc"
Q7_CLEAN_ENV
