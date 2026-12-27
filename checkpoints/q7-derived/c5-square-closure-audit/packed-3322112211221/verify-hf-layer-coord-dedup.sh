#!/usr/bin/env bash
# Public-only corrected packed13 subtree direct proof; exact same target/joins, layer emitter repaired. Does not submit; no private proof bank.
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
spec=json.loads(r'''{"cases":{"square5_delivery3322112211221":{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1","file":"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean","sha256":"780bb8551e51753ac129561e745faad0ee6f8f2e0c3acc51614e67cb1d7d14f8","subgoals":2,"inputs":["parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.lean","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean"]}},"files":{"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.lean","blob":"0416e1668abeb4883cf7372b29c5baf053119c12","sha256":"69c3cfbba6462c409597d2150336e76bbfa8b9ac00f48daaa0538a7fab611102"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.lean","blob":"7ee3d79bad4f2e70fe2767c3adcfdc6a4b3e9928","sha256":"f1c9419fba6e10bfdf50486d045e9cdefd972f8482f409dae33b5db2bac681b8"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.lean","blob":"60856da5a9b12bfa46436da3b39b48db181a83e0","sha256":"f64c02bf333d46f320ac13f3db3fcb1da2b0907541db66bde9575783a41d462d"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean","blob":"e4cfc8a9ad80426d977592638c84aa43b33aa5c1","sha256":"31575c61c000f042d9de7be395a82c4fce0d5591cfc80ea1d5e8bcb34a291eb5"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean","blob":"7b52562ff3b65aa10c03fbc615e27c9f8a47bf9c","sha256":"cb763920aa8a8804dd63cfa8a6d702252a803d99f76b0eca0d3376a5045bc7ac"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean","blob":"89ce61b5ad4817e6d07d32feac50fedb3a9be35b","sha256":"780bb8551e51753ac129561e745faad0ee6f8f2e0c3acc51614e67cb1d7d14f8"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.lean","blob":"159274dfdb91f31ab2b09e75f6b18d539d52ffa7","sha256":"6560dd3360e343f1034d4bfadcbcbf92690f95e895b4cb6b185791178bae4778"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean","blob":"96fa1791d5aa704fbeaad0a818c113d246d3578d","sha256":"f040e072f2196ba0cc37850dffb448c2d9ef2f19fcc43570a64ec7a6b3c83740"},"fetch-inputs.py":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/fetch-inputs.py","blob":"f5739ccd459e192ea292ad47a6d7fab517794403","sha256":"58efbcb984d4aa4c96a48c592458fa2f2184058636ab74797a20839349b459d6"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean","blob":"6912fdbc10c914b4f2f10ca08281e3395186e847","sha256":"13fea1e049126ba8fa9b51fa783c82f2fb051c7d77ea120e8566fe5ac17a2efa"},"check-leaves.sh":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/check-leaves.sh","blob":"5c7b16e37bcdfba1dc6d3637f74d648098db9e4e","sha256":"83ca8cca8bc5fed8fd145502c1728ba1e66367dc5f6331e5d47d1257cdd4a6a8"},"oma-main.txt":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/oma-main.txt","blob":"e82006c75e9c9eec081a9c769e98fcbe45d694f5","sha256":"30fe9af76dedb6acb8371e7457221fc71a90b8f9d5914e50bf9b2ece242ac91a"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean","blob":"7a2c93ba1b6c7de90038641c4f22f46e4652e556","sha256":"73149d283c80e1526e68ae3ead459a30747ac8c6d7385c9f35f1fdc4fac1d9d7"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.lean","blob":"f2b9b4db9ac137e5b588bedc8056af1f3b70042d","sha256":"4d78f3250d0894fffa05fab979e3beca1f3d0f122156f1be06c63b46115fe8c7"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.lean","blob":"c83b7e11a9d39f677865de9045711b2ba572670f","sha256":"b4211885393f843d48418d504ebaf90810d51da4e64bd621320739311a3ab50c"},"pins.py":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/pins.py","blob":"7aa20f1c56fb9bf6f5a16504d81983848c64c1b6","sha256":"372cb83fae2055c45c37d93d57df08648dbb2b4a4892626bd30492435fabcf67"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean","blob":"46b9e4b40e918c2da273d67568b939be7a5100a8","sha256":"b7ea4410c81f93f1bea3072cf75a0aa347c95c8e151eeee3dff0618399b248fc"},"oma-objects.txt":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/oma-objects.txt","blob":"9b9b7754d863e74876bc20419ef927c20a05b608","sha256":"f680f3e1630b2ef140f741807e851cd31080a17b5cd16e10283f6c10b4093909"},"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.lean","blob":"d3e21d81baad2d63b01ccaf55509aa67566c96a3","sha256":"3cc20ccb5102ca419300573837dd76e53273851f6e8885b1402c0c0325dfd86d"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean","blob":"981b8030f7a9d8959302d5eac71b06fbbfe02ff0","sha256":"64913a66d6177a3fa30602b721cdf788293001cf9f555aab5d3e4e8f57686623"},"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean","blob":"39d557328ce21e4e504cb4b79a84fd67421b625d","sha256":"55083c6e8bca18610fe63059d0b3c1f9f672b257193035d206c25d60921f101c"},"validate.py":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/validate.py","blob":"79be3f848b958345788aa578c16d87b35f525157","sha256":"df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1"},"cases.json":{"revision":"dc91bafac59e23dd16c4b63dc756612edd34c31c","path":"checkpoints/q7-sq3-direct/cases.json","blob":"b79e36ea5180625689a5eb03d6015e75a641a18e"}},"fixed":{"revision":"8f866433768aba21dbeb50702917c16e24a1215b","path":"checkpoints/q7-derived/c5-square-closure-audit/packed-3322112211221/proof-layer-coord-dedup.lean","blob":"52a78b804d10dd58bb77fc5e41803b8d5963de0b","sha256":"91a72c08062af85a3aa3ff4f565b5258cb1824a55e33d4c98415480fdd243619"},"directFile":"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean"}''')
assert keys==['square5_delivery3322112211221'],keys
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
assert cases[k]==c and hashes[c['file']]==c['sha256'] and c['subgoals']==2,k
path,h=retrieve((spec['directFile'],spec['fixed']))
assert len((pkg/path).read_bytes())<=512*1024
(pkg/c['file']).unlink();del hashes[c['file']]
hashes[path]=h;cases[k]['file']=path;cases[k]['sha256']=h;cases[k]['subgoals']=0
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
