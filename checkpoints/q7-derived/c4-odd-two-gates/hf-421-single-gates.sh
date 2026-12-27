#!/usr/bin/env bash
# Public sources only. No submission, dispatch, credentials or private imports.
set -euo pipefail
umask 077
exec /usr/bin/env -i PATH=/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin LANG=C.UTF-8 LC_ALL=C.UTF-8 /bin/bash -s -- "$@" <<'Q7_CLEAN_ENV'
set -euo pipefail
umask 077
{
mode=${1:-}; shard=${2:-}
case "$mode" in --plan|--verify-only|--run) ;; *) echo 'Usage: bash hf-421-single-gates.sh --plan|--verify-only|--run A|B|C|D [exact groups in that shard]' >&2; exit 64;; esac
case "$shard" in A|B|C|D) ;; *) exit 64;; esac
shift 2
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_CONFIG_NOSYSTEM=1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
pkg=.
if [[ "$mode" != --plan ]]; then
work="$(mktemp -d /tmp/odd4214-hf.XXXXXXXX)"
export HOME="$work/home"
export PATH="$HOME/.elan/bin:$PATH"
pkg="$work/pkg"
mkdir -p "$pkg" "$work/run" "$HOME"
echo "HF WORK $work"
fi
python3 -I - "$pkg" "$mode" "$shard" "$@" <<'PY'
import hashlib,json,pathlib,subprocess,sys,concurrent.futures
pkg=pathlib.Path(sys.argv[1]); mode,shard=sys.argv[2:4]
spec=json.loads(r'''{"revision":"1bad48cf51f521b85ebc401a9e80a0de29611089","cases_blob":"e909e38fb53427c2cb22a41c3af81032e772913f","cases":{"odd4_delivery42123441":{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1","file":"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.lean","sha256":"25b49eb1ea73e56bb64d87795730025ca321a2a1e61235f059567f5c7991011d","inputs":["parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.H4.R1.lean"],"subgoals":0},"odd4_delivery421132442":{"target":"SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2","file":"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2.lean","sha256":"c5c996a82027f09ea8655e6b95aaec1349712a74e4c4624d45847fb45548120f","inputs":["parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.lean","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H4.R1.lean"],"subgoals":0}},"files":{"check-leaves.sh":"5c7b16e37bcdfba1dc6d3637f74d648098db9e4e","fetch-inputs.py":"f5739ccd459e192ea292ad47a6d7fab517794403","oma-main.txt":"e82006c75e9c9eec081a9c769e98fcbe45d694f5","oma-objects.txt":"9b9b7754d863e74876bc20419ef927c20a05b608","pins.py":"7aa20f1c56fb9bf6f5a16504d81983848c64c1b6","validate.py":"79be3f848b958345788aa578c16d87b35f525157","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean":"980eb415beb45477dc0f4dde9f2b9d73c116a8d0","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean":"51000c90081ee010a9f158e5920b16615e92a69f","proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2.lean":"10dfa04d661146279719a25906d231e058136abe","proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.lean":"0ac247541017d8c89d4aa700e506e040fbde3fb8","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H4.R1.lean":"39e1caa257f872dd3b20915a315654bf1be9d6fb","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.lean":"742952c69e7937a656eb9098ab1139d2b8a3d14f","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.lean":"5f22137d60de3575c38cd899e57908ba4fe485c3","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean":"32c0b998d2329cb10709e8b28a79a0c18e5b820c","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.lean":"a5f2fab7914da4169cc424f1a70eed185f425f7e","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.H4.R1.lean":"2ddad4536997ed23e3a82cad48f1de59b98c5e40","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.lean":"92cd40f8e34b8978fc90f9e5ea70bd023c71a3d9","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.lean":"01ff833d931173c99064f2b28343f1820bdfc2bc","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.lean":"8fe7b1f47ca0dea13bd5225b2c7d12cafd6f25f8","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.lean":"0a27013c8df60eab98635ce81e20ca53d0dfaffd","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.lean":"36c46bbe566fbfe838419f8b3dda599297c7b9e2","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.lean":"a1d30a8ed08eb43b7fd2b1d2a3cdab296e40a446","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.lean":"cc75eef55ff6997d4be1f9c3c62fc3388ba5b999"},"sha256":{"check-leaves.sh":"83ca8cca8bc5fed8fd145502c1728ba1e66367dc5f6331e5d47d1257cdd4a6a8","validate.py":"df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1","fetch-inputs.py":"58efbcb984d4aa4c96a48c592458fa2f2184058636ab74797a20839349b459d6","oma-main.txt":"30fe9af76dedb6acb8371e7457221fc71a90b8f9d5914e50bf9b2ece242ac91a","pins.py":"372cb83fae2055c45c37d93d57df08648dbb2b4a4892626bd30492435fabcf67","oma-objects.txt":"f680f3e1630b2ef140f741807e851cd31080a17b5cd16e10283f6c10b4093909","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean":"9ce68eac79b41f68e925b5a16b9de8419be401257dcfc18968e2bc937b5d3d35","parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean":"7ef832941b3358f9872dd715779a282a979226ed29995344916ce47dc7373b5e","proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2.lean":"c5c996a82027f09ea8655e6b95aaec1349712a74e4c4624d45847fb45548120f","proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.lean":"25b49eb1ea73e56bb64d87795730025ca321a2a1e61235f059567f5c7991011d","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H4.R1.lean":"0add9d7f0dc177019dcae423f81fa353a41da108df6abac6a2c8ef8aa685bc8a","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.lean":"d9e6027eb539723db68cde39ebad3901ae9ddad29acf0b41df73b671f1be1648","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.lean":"d0a49ca0d7298dcd0191185f70c1cd3f27e64acbf88b1f7701e66c0ad2b4b0c1","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean":"681d01551221369b24c76a1593b99c3d39a9fb4a3639c9d91b77d4c0649cf2a3","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.lean":"d33e290d5c655b5cc5e2bdc155863ca2325c45e939beb49e4d7ff8313e7025ef","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.H4.R1.lean":"1aa32ff27e6d0beea6a0a263750ab52bb8859f1893fd10b3c2bc5c582a9bd126","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.lean":"80bf8ddeeedc592fec984a8b2a3a442e7a3070457b0fa89a0ea7b81d4794eab1","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.lean":"870419ec74dde4c82998f1377b44f00b7808fbc971f356e46bdf79a3235d528b","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.lean":"4ee6b1f8c89e2cd003e3d59424f1e93eec8f2202b9258d70722da609effea31f","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.lean":"39173751aa4fcc67367dee735d8886d4c865fda44e06011e401ff1f493e0c419","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.lean":"4931800548006b354d74d14d7b5213092876e8f1d35f441bae50abb38e25fbc1","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.lean":"92bb5d9c61af00d73c0b7ab7c758e522c8efc2203131e80d4c415e47b7a8f68e","reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.lean":"cb8176e5491472fc66aae77122e5cdd4e8a3ee16178ed15177a3b0765fa9954f"},"bytes":{"check-leaves.sh":5416,"fetch-inputs.py":1531,"oma-main.txt":41,"oma-objects.txt":2082,"pins.py":649,"validate.py":3451,"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean":7266,"parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.lean":11534,"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2.lean":276897,"proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.lean":205929,"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H4.R1.lean":6788,"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.lean":6270,"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.lean":5752,"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean":5232,"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.lean":4706,"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.H4.R1.lean":6274,"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.H4.R1.lean":5744,"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3.R1.lean":5228,"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.lean":4702,"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1.lean":4164,"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.lean":4678,"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.lean":4565,"reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.lean":5780},"shards":{"A":["odd4_delivery42123441"],"B":["odd4_delivery421132442"],"C":[],"D":[]}}''')
allkeys=sum(spec['shards'].values(),[])
assert len(allkeys)==len(set(allkeys))==len(spec['cases'])==2 and set(allkeys)==set(spec['cases'])
allow=spec['shards'][shard]
select=sys.argv[4:] or allow
assert len(select)==len(set(select)) and set(select)<=set(allow)
keys=[k for k in allow if k in select]
for k in keys:
    c=spec['cases'][k]
    assert k in {'odd4_delivery42123441','odd4_delivery421132442'}
    assert c['file']==('reductions/'+c['target']+'.R1.lean' if c['subgoals'] else 'proofs/'+c['target']+'.lean')
    assert c['sha256']==spec['sha256'][c['file']]
    assert c['inputs'][-1]=='reductions/'+c['target'].rsplit('.H',1)[0]+'.lean'
    print('Q7_HF_PLAN',shard,k,c['sha256'],len(c['inputs']),flush=True)
if mode=='--plan':sys.exit(0)
(pkg.parent/'keys').write_text(''.join(k+'\n' for k in keys))
base='https://raw.githubusercontent.com/patriciomvera/snake_box/'+spec['revision']+'/checkpoints/q7-terminal/'
def retrieve(path,blob):
    f=pkg/path; f.parent.mkdir(parents=True,exist_ok=True)
    subprocess.run(['curl','--proto','=https','--max-time','90','--retry','3','--retry-all-errors','-fsSL',base+path,'-o',str(f)],check=True)
    data=f.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()==blob, path
    digest=hashlib.sha256(data).hexdigest()
    if path!='cases.json':
        assert digest==spec['sha256'][path] and len(data)==spec['bytes'][path],path
    return path,digest
files={k:v for k,v in spec['files'].items() if '/' not in k}
for k in keys:
    c=spec['cases'][k]
    for p in [c['file'],*c['inputs']]: files[p]=spec['files'][p]
files['cases.json']=spec['cases_blob']
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
    hashes=dict(ex.map(lambda p:retrieve(*p),files.items()))
cases=json.loads((pkg/'cases.json').read_text())
for k in keys:
    c=spec['cases'][k]
    assert cases[k]==c and hashes[c['file']]==c['sha256'],k
    for i,p in enumerate(c['inputs']):
        content=(pkg/p).read_text()
        if i:assert 'import OMAReductions.R_'+pathlib.Path(c['inputs'][i-1]).stem.replace('.','_')+'\n' in content
    print('HF_PIN',k,c['sha256'],c['target'])
(pkg/'SHA256SUMS').write_text(''.join(f'{h}  {p}\n' for p,h in sorted(hashes.items())))
PY
if [[ "$mode" != --run ]]; then exit 0; fi
mapfile -t groups < "$work/keys"
set -- "${groups[@]}"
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

lean --version
run="$work/run"
bash "$pkg/check-leaves.sh" probe "$run"
bash "$pkg/check-leaves.sh" warm "$run"
clean_generated() {
  python3 -I - "$run" "$pkg" "$1" <<'PY'
import hashlib,json,pathlib,re,subprocess,sys,tempfile,shutil
run,pkg=map(pathlib.Path,sys.argv[1:3]);key=sys.argv[3];fc=run/'FC'
def git(*args):return subprocess.check_output(['git','-C',str(fc),*args])
assert git('rev-parse','HEAD').strip()==b'9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert not git('diff','--cached','--name-only')
status=git('status','--porcelain','-uall').decode().splitlines()
assert all(line==' M lakefile.toml' or re.fullmatch(r'\?\? OMAReductions/R_[A-Za-z0-9_]+\.lean',line) for line in status),status[:3]
lake=fc/'lakefile.toml'
assert lake.is_file() and not lake.is_symlink()
base=git('show','HEAD:lakefile.toml')
assert hashlib.sha256(base).hexdigest()=='738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c'
expected=[base]
for lib in ['OMAReductions','OMAStatements']:
    suffix=f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\nleanOptions = {{ autoImplicit = true, relaxedAutoImplicit = true }}\n'
    expected.append(expected[-1]+suffix.encode())
assert lake.read_bytes() in expected,'Unexpected FC lakefile content'
def module(path):return 'R_'+re.sub('[^A-Za-z0-9]','_',pathlib.Path(path).stem)+'.lean'
allowed={}
for row in (pkg/'oma-objects.txt').read_text().splitlines():
    _,h,p=row.split()
    if p.startswith('reductions/'):allowed[module(p)]=h
pins={p:h for h,p in (l.split() for l in (pkg/'SHA256SUMS').read_text().splitlines())}
for p in json.loads((pkg/'cases.json').read_bytes())[key]['inputs']:allowed[module(p)]=pins[p]
dirs=[]
for name in ['OMAReductions','OMAStatements']:
    d=fc/name
    assert not d.is_symlink()
    if not d.exists():continue
    assert d.is_dir() and not git('ls-files','--',name)
    for f in d.iterdir():
        assert name=='OMAReductions' and f.is_file() and not f.is_symlink() and f.name in allowed,f
        assert hashlib.sha256(f.read_bytes()).hexdigest()==allowed[f.name],f
    dirs.append(d)
save=pathlib.Path(tempfile.mkdtemp(prefix='generated.',dir=run))
if lake.read_bytes()!=base:
    shutil.copyfile(lake,save/'lakefile.toml')
    git('restore','--source=HEAD','--worktree','--','lakefile.toml')
for d in dirs:d.rename(save/d.name)
assert not git('status','--porcelain')
PY
}
result=0
for key in "$@"; do
  echo "Q7_HF_BEGIN $key $(date -u)"
  start=$SECONDS
  log="$work/$key.log"
  if GROUP="$key" bash "$pkg/check-leaves.sh" check "$run" >"$log" 2>&1; then
    receipt="$(find "$run" -type f -path "*/$key/checked.sha256" -print -quit)"
    test -n "$receipt"
    dest="$(dirname "$receipt")"
    (cd "$dest" && sha256sum --quiet -c checked.sha256)
    python3 -I - "$key" "$dest" "$pkg" <<'PY'
import base64,gzip,json,pathlib,sys,hashlib,re
key,p,pkg=sys.argv[1],pathlib.Path(sys.argv[2]),pathlib.Path(sys.argv[3])
sha=lambda b:hashlib.sha256(b).hexdigest()
c=json.loads((pkg/'cases.json').read_bytes())[key]
v=json.loads((p/'verdict.json').read_bytes())
assert v['file']==c['file'] and v['ok'] and v['verdict']=='accepted'
assert sha((p/'oma'/c['file']).read_bytes())==c['sha256']
assert 'OMA guard: ok' in v['log']
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
assert m and set(re.split(r',\s*',m[1].strip()))<={'propext','Classical.choice','Quot.sound'}
print('Q7_HF_HASH',key,c['sha256'],sha((p/'verdict.json').read_bytes()),sha((p/'checked.sha256').read_bytes()),flush=True)
files=['checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']
for f in files:
    raw=(p/f).read_bytes()
    data=base64.b64encode(gzip.compress(raw,mtime=0)).decode()
    chunks=[data[i:i+2400] for i in range(0,len(data),2400)]
    print('Q7_HF_FILE',key,f,len(raw),sha(raw),len(chunks),flush=True)
    for i,c in enumerate(chunks,1):print('Q7_HF_RECEIPT',key,f,i,len(chunks),c,flush=True)
PY
    echo "Q7_HF_ACCEPTED $key"
  else
    echo "Q7_HF_UNVERIFIED $key"; result=1
    tail -n 15 "$log" | cut -c1-480
  fi
  echo "Q7_HF_SECONDS $key $((SECONDS-start))"
  if [[ "$key" != "${groups[-1]}" ]]; then clean_generated "$key"; fi
done
exit "$result"
}
Q7_CLEAN_ENV
