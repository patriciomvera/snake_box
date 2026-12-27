#!/usr/bin/env bash
# Public-only exact 313 layer repair after actual deterministic heartbeat rejection. Original proof target/replay unchanged. Does not submit; no private proof bank.
set -euo pipefail
umask 077
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
unset GH_TOKEN GITHUB_TOKEN
export PATH="$HOME/.elan/bin:$PATH"
if [[ $# == 0 ]]; then echo "Pass only exact groups still not active or accepted"; exit 64; fi
work="$(mktemp -d /tmp/square5-hf.XXXXXXXX)"
pkg="$work/pkg"
mkdir -p "$pkg" "$work/run"
echo "HF WORK $work"
for c in git curl python3 tar gzip; do command -v "$c" >/dev/null || { echo "Missing required $c"; exit 69; }; done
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
elan default "$ELAN_TOOLCHAIN"
lean --version
# This package is a byte-exact public sparse projection, not altered Lean checker inputs.
python3 - "$pkg" "$@" <<'PY'
import hashlib,json,pathlib,subprocess,sys,concurrent.futures
pkg=pathlib.Path(sys.argv[1]); keys=sys.argv[2:]
spec=json.loads(r'''{"cases":{"square5_delivery313111111121":{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1","file":"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.lean","sha256":"2b2e8d203d3136c60326de9998087eb67dd37d440df5f4a5e8beba361c938152","subgoals":0,"inputs":["parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.lean","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean"]}},"files":{"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.lean","blob":"29d528ab7ff61d98a0b549663b60cff555533624","sha256":"8383e297c79143b0a0dc11c1c22cfa7303ca12b354dadd85622f33a4fe03d4de"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.lean","blob":"3ac090ac43d8ce76f3b4d99573bedd5c58e819bd","sha256":"8a75509114b41993a6611a0e8b0b41394478656dcb8b57e950757530db0fac31"},"fetch-inputs.py":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/fetch-inputs.py","blob":"f5739ccd459e192ea292ad47a6d7fab517794403","sha256":"58efbcb984d4aa4c96a48c592458fa2f2184058636ab74797a20839349b459d6"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.lean","blob":"f9abdd4ad23bbafd9df92caa5a78dab8bdb7fc97","sha256":"9f3e221b0af286b6dcee417a876c6200d22cb920c8ecda6965835d614910ca0d"},"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.lean","blob":"0416e1668abeb4883cf7372b29c5baf053119c12","sha256":"69c3cfbba6462c409597d2150336e76bbfa8b9ac00f48daaa0538a7fab611102"},"oma-main.txt":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/oma-main.txt","blob":"e82006c75e9c9eec081a9c769e98fcbe45d694f5","sha256":"30fe9af76dedb6acb8371e7457221fc71a90b8f9d5914e50bf9b2ece242ac91a"},"check-leaves.sh":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/check-leaves.sh","blob":"5c7b16e37bcdfba1dc6d3637f74d648098db9e4e","sha256":"83ca8cca8bc5fed8fd145502c1728ba1e66367dc5f6331e5d47d1257cdd4a6a8"},"pins.py":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/pins.py","blob":"7aa20f1c56fb9bf6f5a16504d81983848c64c1b6","sha256":"372cb83fae2055c45c37d93d57df08648dbb2b4a4892626bd30492435fabcf67"},"oma-objects.txt":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/oma-objects.txt","blob":"9b9b7754d863e74876bc20419ef927c20a05b608","sha256":"f680f3e1630b2ef140f741807e851cd31080a17b5cd16e10283f6c10b4093909"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean","blob":"cdd82c7a6ef1426147668e6271b4a9d49802ecd4","sha256":"ffef7bd93785c2584d449610562af9a424336f7eecfb51b003d5f7b914bcb4cf"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean","blob":"6d2e2f835886ef681a8f14dcaa078545f00edb41","sha256":"db708d681b630194a45d337332d0b1cea3d0520ca9088932013a4b9093021298"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean","blob":"192769952c6155fe0f3c735896a922272cf31a99","sha256":"ea2303cad5178b9c4630c869564329f02cbc95c325054b7b4f965e6c117a82de"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean","blob":"158b4ee670f82e7fce5856c53a7a1faeab3de779","sha256":"ec877d33f0f9b424d58e84faa96deefc6f955d97f8a09d01701d4e83b75b7c44"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean","blob":"eeacdc2b771cd4562391e40e41089d50b85c64b2","sha256":"bf64c9f0af9fb9f5df37e410c6522e398aca40a36d2396ed82f99c171620eaac"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.lean","blob":"4ee6f5c29f6948b9618fe5722bef19f9f0592fdb","sha256":"2c963ec1b8e6d13b26115c2358dfe6b11dd87c685702b3269dee3240ed9572c1"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.lean","blob":"db41e3fba0d2673b69bb45a1d712cec841a646a0","sha256":"f7b5f39421aee519b17b6fc8c89106786926286dfc3785d516503c6ed1eec901"},"validate.py":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/validate.py","blob":"79be3f848b958345788aa578c16d87b35f525157","sha256":"df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.lean","blob":"c83b7e11a9d39f677865de9045711b2ba572670f","sha256":"b4211885393f843d48418d504ebaf90810d51da4e64bd621320739311a3ab50c"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.lean","blob":"60856da5a9b12bfa46436da3b39b48db181a83e0","sha256":"f64c02bf333d46f320ac13f3db3fcb1da2b0907541db66bde9575783a41d462d"},"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.lean","blob":"d3e21d81baad2d63b01ccaf55509aa67566c96a3","sha256":"3cc20ccb5102ca419300573837dd76e53273851f6e8885b1402c0c0325dfd86d"},"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.lean","blob":"d5a9c10294b7a45f65800de8f8d04a2a825ceda4","sha256":"2b2e8d203d3136c60326de9998087eb67dd37d440df5f4a5e8beba361c938152"},"cases.json":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/cases.json","blob":"b79e36ea5180625689a5eb03d6015e75a641a18e"}},"fixed":{"revision":"ee24567ee6ffe4cc7e2ddc7bee045d23401e0a56","path":"checkpoints/q7-derived/c5-square-closure-audit/313111111121-layer-repair/candidate-fixed.lean","blob":"40ebdec1a4a6ec28606e5c3e35155070510f6897","sha256":"f6571fd353e0834c1aa483546ac6388c72c103c3df1739c21b3625e2d5419554"}}''')
assert keys==['square5_delivery313111111121'],keys
def retrieve(item):
    path,meta=item
    f=pkg/path; f.parent.mkdir(parents=True,exist_ok=True)
    url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+meta['revision']+'/'+meta['path']
    subprocess.run(['curl','--proto','=https','--max-time','90','--retry','3','--retry-all-errors','-fsSL',url,'-o',str(f)],check=True)
    data=f.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()==meta['blob'], path
    sha=hashlib.sha256(data).hexdigest()
    assert sha==meta.get('sha256',sha), path
    return path,sha
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
    hashes=dict(ex.map(retrieve,spec['files'].items()))
cases=json.loads((pkg/'cases.json').read_text());k=keys[0];c=spec['cases'][k]
assert cases[k]==c and hashes[c['file']]==c['sha256'],k
path,h=retrieve(('candidate-fixed.lean',spec['fixed']))
data=(pkg/path).read_bytes();(pkg/c['file']).write_bytes(data);(pkg/path).unlink()
cases[k]['sha256']=h;hashes[c['file']]=h
print('HF_PIN',k,h,c['target'])
(pkg/'cases.json').write_text(json.dumps({k:cases[k]},indent=2)+'\n')
hashes['cases.json']=hashlib.sha256((pkg/'cases.json').read_bytes()).hexdigest()
(pkg/'SHA256SUMS').write_text(''.join(f'{h}  {p}\n' for p,h in sorted(hashes.items())))
PY
run="$work/run"
# Warm the unchanged pinned official cache once. No fallback cold rebuild of Mathlib.
bash "$pkg/check-leaves.sh" probe "$run"
bash "$pkg/check-leaves.sh" warm "$run"
clean_generated() {
  local fc="$run/FC" save statuses
  statuses="$(git -C "$fc" status --porcelain)"
  [[ -z "$statuses" ]] && return 0
  if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$' | grep -q .; then
    printf 'Unexpected FC changes:\n%s\n' "$statuses"; return 1
  fi
  save="$(mktemp -d "$run/generated.XXXXXXXX")"
  git -C "$fc" diff -- lakefile.toml > "$save/lakefile.diff"
  if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]]; then
    cp -a "$fc/lakefile.toml" "$save/lakefile.toml"
    git -C "$fc" restore --source=HEAD -- lakefile.toml
  fi
  for d in OMAReductions OMAStatements; do [[ ! -d "$fc/$d" ]] || mv "$fc/$d" "$save/$d"; done
  test -z "$(git -C "$fc" status --porcelain)"
}
result=0
for key in "$@"; do
  clean_generated || exit 3
  echo "Q7_HF_BEGIN $key $(date -u)"
  if GROUP="$key" bash "$pkg/check-leaves.sh" check "$run"; then
    receipt="$(find "$run" -type f -path "*/$key/checked.sha256" -print -quit)"
    test -n "$receipt"
    dest="$(dirname "$receipt")"
    (cd "$dest" && sha256sum -c checked.sha256)
    python3 - "$key" "$dest" <<'PY'
import base64,gzip,json,pathlib,sys
key,p=sys.argv[1],pathlib.Path(sys.argv[2])
files=['checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']
for f in files:
    data=base64.b64encode(gzip.compress((p/f).read_bytes(),mtime=0)).decode()
    # Bounded log chunks are independently reconstructible.
    chunks=[data[i:i+3000] for i in range(0,len(data),3000)]
    for i,c in enumerate(chunks,1): print('Q7_HF_RECEIPT',key,f,i,len(chunks),c,flush=True)
PY
    echo "Q7_HF_ACCEPTED $key"
  else
    echo "Q7_HF_UNVERIFIED $key"; result=1
  fi
  df -h "$run"
done
exit "$result"
