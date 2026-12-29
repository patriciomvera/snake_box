#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";key="${2:?g9v6_p98_n2|g9v6_p99_n0|g9v6_p99_n2|g9v6_p100_n2|g9v6_p101_n0|g9v6_p101_n2|g9v6_mid41|g9v6_p102_n0|g9v6_p102_n2|g9v6_p103_n0|g9v6_p103_n2|g9v6_mid43|g9v6_mid44|g9v6_p104_n0|g9v6_p104_n2|g9v6_p105_n0|g9v6_p105_n2|g9v6_mid45|g9v6_p106_n0|g9v6_p106_n2|g9v6_p107_n0|g9v6_p107_n2|g9v6_mid46|g9v6_mid47|g9v6_p108_n0|g9v6_p108_n2|g9v6_p109_n0|g9v6_p109_n2|g9v6_mid48|g9v6_p110_n0|g9v6_p110_n2|g9v6_p111_n0|g9v6_p111_n6|g9v6_mid50|g9v6_mid57}"
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
case "$key" in g9v6_p98_n2|g9v6_p99_n0|g9v6_p99_n2|g9v6_p100_n2|g9v6_p101_n0|g9v6_p101_n2|g9v6_mid41|g9v6_p102_n0|g9v6_p102_n2|g9v6_p103_n0|g9v6_p103_n2|g9v6_mid43|g9v6_mid44|g9v6_p104_n0|g9v6_p104_n2|g9v6_p105_n0|g9v6_p105_n2|g9v6_mid45|g9v6_p106_n0|g9v6_p106_n2|g9v6_p107_n0|g9v6_p107_n2|g9v6_mid46|g9v6_mid47|g9v6_p108_n0|g9v6_p108_n2|g9v6_p109_n0|g9v6_p109_n2|g9v6_mid48|g9v6_p110_n0|g9v6_p110_n2|g9v6_p111_n0|g9v6_p111_n6|g9v6_mid50|g9v6_mid57) ;; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "$key" <<'PYPLAN'
import pathlib,json,sys,hashlib
p=pathlib.Path(sys.argv[1]);key=sys.argv[2]
c=json.loads((p/'cases.json').read_bytes())[key]
sha=lambda b:hashlib.sha256(b).hexdigest()
assert c['sha256']=={'g9v6_p98_n2': '74d62c4de3ca94e1ad966cf16587eec8e6d4ec8120bfb78cb09bc2ec3ad9936c', 'g9v6_p99_n0': 'c8cc91c8ab5fb122aecba9180ef90ccaaf99c45bf5457faa90ffb32caa3a7340', 'g9v6_p99_n2': '8d5b01083c5d225ccd0ed44edd67a1313643d01685f1fb86058c0efdddc27c42', 'g9v6_p100_n2': 'cce9761a349b7a33599e1274630091ee9f512d1bf8744d7daa38e184e4b72d2b', 'g9v6_p101_n0': '9fdae6491fd0f0edc7c5a9b238b88c16992d1e534014fee2739239ab1de17816', 'g9v6_p101_n2': 'be4b9b79f86bdd7ab015ff9ceb4950990a6d28364be6eb5d70b9a5a50c75704e', 'g9v6_mid41': 'c35f2f755dd2b10245d2ee1490d4f29d192206459449ebf45247c8269a6295e2', 'g9v6_p102_n0': '1b69dce3f24e05206f4849ca0c2dc460607ad50a6ac46ac90c10f8679e48af13', 'g9v6_p102_n2': 'd0a6dfb3fc2cea94ec54457c2ee81f5798482ec55b6f654716d9e4c8e2f3f434', 'g9v6_p103_n0': '68758377e4ff2ad933b864ffdfddd0c66172ec0739a0c610e97303621985e81d', 'g9v6_p103_n2': 'cfe4e47caeeef30dd6d4be87c47e8258a39ac62b053498816e955d77ff7f84a6', 'g9v6_mid43': 'cde2f58492fd92a60ef11f4a120ab31cbf276d960a99fdb6e1184a4c72d61e11', 'g9v6_mid44': '42812f296d24447bc8d0aa12bb2595d3f76e90995188762e3d58688070044e61', 'g9v6_p104_n0': '3300869d1b54355c0f4f4655a496fffa5635fdeb9c87f413c33b15cc1c9e3edd', 'g9v6_p104_n2': '9ac0d2c4bb60e0e44b80f00fe6aefad8976814fdec11957872ff4b1e5d1d2b38', 'g9v6_p105_n0': 'd22359bff7d633717ae9a6126bd34014bd9b602ea47a9786fb2235aa12842a25', 'g9v6_p105_n2': '4a021a5411a08e2d3eb4ec17c33c4a30bfe6a8b405951f1549da2af66def96b3', 'g9v6_mid45': '208f04cd1f2781fdd5a2e0455e3a543a446afd5626e62a1a2548e890a5cacaa2', 'g9v6_p106_n0': '264efd03fd268b2ca207cc9b126e97853765639751d93c3faf999a3cf14ab7c3', 'g9v6_p106_n2': '0bf0cb8e861a941e9767d206f7b36c7da2523144b7b7bd01d7c321be4d08be4d', 'g9v6_p107_n0': '082a7802d182d6db8c869691ef2357fc1977392848da3eb21771764b0b4f35f4', 'g9v6_p107_n2': '16b67bc6f4a36c26120e3b34b0584909825780e984c2e18ec8d0462f731f5850', 'g9v6_mid46': '7eee1db899fbb1f869090f480abb78aa7e0f8a444a176eb1b5c756306cdf903e', 'g9v6_mid47': 'ae7af78b9b4201fb596c66be68b1f16efc54b6fcdcdd69fac05c47bfe40b0caa', 'g9v6_p108_n0': '1e6c258ebbd9166a474e9701d039837906c2c6ff3cf43ea94ecf14a6ace3b0e1', 'g9v6_p108_n2': '84fb5a2531418f5d7c2196136855b92194e639f18cb4c962e985a0b484b11c08', 'g9v6_p109_n0': '6ba5b1ad4cad3bc88b0dc3fcb7a7f4876c2affc8cdb3c7bf1a0b9bffb1b058e0', 'g9v6_p109_n2': 'eae42a9e9d4af5224e584faa2a53b753e653e31963ed6b0545571c6d15be30bd', 'g9v6_mid48': '6ecbe3f83561679f586b8b5765db3fb33885b625e3fe09b123df54f4a0144e39', 'g9v6_p110_n0': '5b40f8ac30bee3c0a7b79ed926930c929ab1757250e0f646054d3b577940b779', 'g9v6_p110_n2': 'c4b4cc0132103fd08f316ab7c25de68fd6c98319688bc4394734aa1f2b8b4ede', 'g9v6_p111_n0': 'abc97c5dbbe65233cf62ab97435f9c69b8ad750f23477b0a658eec67b3e54e59', 'g9v6_p111_n6': '92967fe156efc55a07f87977a662cefda42a955339def80cb1f8e0ab868aa427', 'g9v6_mid50': '545fb948b42e74e49624641f0f800c0761b141bf094064cc64bfb56c3601fe3b', 'g9v6_mid57': 'b6dc69768b834934838c93964853a0612dc5785976e524dc6bdf57ac88e0e920'}[key]
assert sha((p/c['file']).read_bytes())==c['sha256']
assert c['subgoals'] in (0,2,4) and (p/c['file']).stat().st_size<=524288
parents=[a for a in json.loads((p/'PARENTS.json').read_text()) if a['path'] in c['inputs']];assert c['inputs']==[a['path'] for a in parents] and len(parents)=={'g9v6_p98_n2': 12, 'g9v6_p99_n0': 11, 'g9v6_p99_n2': 12, 'g9v6_p100_n2': 12, 'g9v6_p101_n0': 11, 'g9v6_p101_n2': 12, 'g9v6_mid41': 10, 'g9v6_p102_n0': 11, 'g9v6_p102_n2': 12, 'g9v6_p103_n0': 11, 'g9v6_p103_n2': 12, 'g9v6_mid43': 9, 'g9v6_mid44': 10, 'g9v6_p104_n0': 11, 'g9v6_p104_n2': 12, 'g9v6_p105_n0': 11, 'g9v6_p105_n2': 12, 'g9v6_mid45': 10, 'g9v6_p106_n0': 11, 'g9v6_p106_n2': 12, 'g9v6_p107_n0': 11, 'g9v6_p107_n2': 12, 'g9v6_mid46': 9, 'g9v6_mid47': 10, 'g9v6_p108_n0': 11, 'g9v6_p108_n2': 12, 'g9v6_p109_n0': 11, 'g9v6_p109_n2': 12, 'g9v6_mid48': 10, 'g9v6_p110_n0': 11, 'g9v6_p110_n2': 12, 'g9v6_p111_n0': 11, 'g9v6_p111_n6': 12, 'g9v6_mid50': 8, 'g9v6_mid57': 8}[key]
for i,a in enumerate(parents):
 b=(p/a['path']).read_bytes();assert sha(b)==a['sha256']
 if i:assert ('import OMAReductions.R_'+pathlib.Path(parents[i-1]['path']).stem.replace('.','_')+'\n').encode() in b
b=(p/c['file']).read_bytes();assert ('import OMAReductions.R_'+pathlib.Path(parents[-1]['path']).stem.replace('.','_')+'\n').encode() in b
l=json.loads((p/(key+'-lint-only.json')).read_bytes());assert l['ok'] and len(l.get('hypotheses',[]))==c['subgoals'] and l['file']==c['file']
print('Q7_C6_PLAN',key,c['sha256'],c['target'],*(x['sha256']for x in parents),flush=True)
PYPLAN
if [[ "$mode" == --plan ]];then exit 0;fi
# A source-only plan is intentionally not a dispatch entitlement.
if [[ "$mode" == --run ]]; then
  python3 -I "$pkg/verify-actual.py" "$pkg"
fi

# no credentials, no shared checkout, dedicated public CPU worker
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
work="$(mktemp -d /tmp/q7-c6-half.XXXXXXXX)";echo "Q7_C6_WORK $work"
export HOME="$work/home";mkdir -p "$HOME" "$work/run"
export PATH="$HOME/.elan/bin:$PATH"
# Exact proven C4 transport reconstruction: 15 pinned public blobs +184 immutable metadata objects.
# Fetch only pinned files from the user's public checkpoint; no upstream Git transport at runtime.
offline="$work/pinned-oma"; vendor="$work/oma-vendor"; metadata="$work/oma-metadata"; mkdir -p "$vendor" "$metadata"
python3 -I - "$pkg" "$work" <<'PYVENDOR'
import concurrent.futures,subprocess,hashlib,sys,pathlib
pkg,work=map(pathlib.Path,sys.argv[1:]);base='https://raw.githubusercontent.com/patriciomvera/snake_box/618dd9f339fd497b0e42d5f1ad7c861c523f9081/checkpoints/q7-c4-42222-recovery/'
sha=lambda b:hashlib.sha256(b).hexdigest()
def retrieve(item):
 rel,h=item;dest=work/rel;dest.parent.mkdir(parents=True,exist_ok=True);subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',base+rel,'-o',str(dest)],check=True);b=dest.read_bytes();assert sha(b)==h,rel;return rel,len(b)
fixed=[('prepare-oma-offline.sh','bd4e11b172398ea7ae52620d2c4db2ad4fd448ea21c506d76672a63f142738fc'),('oma-metadata/chunks.sha256','8d9d40bfe5be2f79b1a38b85051e335c79ede407bebd649cfe031cfb67122ae2'),('oma-metadata/objects.txt','fe10f468ccf19643e1994bfac0e8c1a1ab2bda593e879521337fd12f6f189aa5')]
with concurrent.futures.ThreadPoolExecutor(4) as e:initial=list(e.map(retrieve,fixed))
rows=[line.split() for line in (pkg/'oma-objects.txt').read_text().splitlines()];assert len(rows)==15
items=[('oma-vendor/'+name,digest)for blob,digest,name in rows]
chunks=[line.split()for line in (work/'oma-metadata/chunks.sha256').read_text().splitlines()];assert len(chunks)==9 and all(name==f'part-{i:02d}.b64'for i,(_,name)in enumerate(chunks));items.extend(('oma-metadata/'+name,digest)for digest,name in chunks)
with concurrent.futures.ThreadPoolExecutor(6) as e:done=list(e.map(retrieve,items))
print('Q7_HF_OFFLINE_VENDOR_VERIFIED',len(initial)+len(done),sum(n for _,n in initial+done),flush=True)
PYVENDOR
bash "$work/prepare-oma-offline.sh" "$vendor" "$pkg/oma-objects.txt" "$offline" "$metadata"
export GIT_NO_LAZY_FETCH=1
test "$(git -C "$offline" rev-parse HEAD)" = 26b4f6bc54ca49aa93a9f51111849daac01d9519

export OMA_PINNED_LOCAL="$offline"
run="$work/run"
if [[ "$mode" == --verify-only ]]; then
  mkdir "$work/static"
  cp -a "$offline" "$work/static/oma"
  python3 -I - "$pkg" "$key" "$work/static/oma" <<'PYSTATIC'
import pathlib,sys,json,shutil
p=pathlib.Path(sys.argv[1]);key=sys.argv[2];oma=pathlib.Path(sys.argv[3]);c=json.loads((p/'cases.json').read_text())[key]
for f in c['inputs']:
 d=oma/'reductions'/pathlib.Path(f).name;assert not d.exists();shutil.copyfile(p/f,d)
d=oma/c['file'];d.parent.mkdir(exist_ok=True);assert not d.exists();shutil.copyfile(p/c['file'],d)
print(c['file'])
PYSTATIC
  f="$(python3 -I -c 'import json,sys;print(json.load(open(sys.argv[1]))[sys.argv[2]]["file"])' "$pkg/cases.json" "$key")"
  (cd "$work/static/oma";OMA_LINT_BASE=26b4f6bc54ca49aa93a9f51111849daac01d9519 OMA_LINT_MERGED=1 bash tools/check.sh "$f" "$work/static/lint.json" --batch-lint-only)
  echo Q7_C6_OFFLINE_LINT_OK
  exit 0
fi
for c in git curl python3 tar gzip; do command -v "$c" >/dev/null || exit 69; done
if ! command -v gh >/dev/null; then
  if [[ $(id -u) == 0 ]]; then apt-get update -qq && apt-get install -y -qq gh;else sudo -n apt-get update -qq && sudo -n apt-get install -y -qq gh;fi
fi
if ! command -v elan >/dev/null;then
  curl --proto '=https' -fsSL --retry 3 https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$work/elan.tar.gz"
  tar -xzf "$work/elan.tar.gz" -C "$work" elan-init
  "$work/elan-init" -y --no-modify-path --default-toolchain none
fi
elan toolchain install "$ELAN_TOOLCHAIN"
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
# cold worker cache restored solely with official pinned commands; no duplicated prior proof roots.
bash "$pkg/check-leaves-local-transport.sh" probe "$run"
bash "$pkg/check-leaves-local-transport.sh" warm "$run"
echo "Q7_C6_BEGIN $key $(date -u)"
rc=0
export GROUP="$key" RUN="$run" PKG="$pkg"
test -x /usr/bin/time
sudo -n --preserve-env=GROUP,RUN,PKG,ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,OMA_PINNED_LOCAL,GIT_NO_LAZY_FETCH,GIT_TERMINAL_PROMPT systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" /usr/bin/time -v -o "$work/metrics.txt" bash "$pkg/check-leaves-local-transport.sh" check "$run" >"$work/check.log" 2>&1 || rc=$?
cat "$work/metrics.txt"
cat "$work/check.log"
python3 -I - "$run" "$key" "$rc" <<'PYRECEIPT'
import pathlib,sys,gzip,base64,hashlib,json
run=pathlib.Path(sys.argv[1]);key=sys.argv[2]
dirs=list(run.glob('result.*/'+key))
if dirs:
 assert len(dirs)==1
 p=dirs[0]
 for f in ['verdict.json','check.log','lint.log','checked.sha256','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']:
  x=p/f
  if not x.is_file():continue
  b=x.read_bytes();s=base64.b64encode(gzip.compress(b,mtime=0)).decode();chunks=[s[i:i+1800]for i in range(0,len(s),1800)]
  print('Q7_C6_RAW_FILE',key,f,len(b),hashlib.sha256(b).hexdigest(),len(chunks),flush=True)
  for i,c in enumerate(chunks,1):print('Q7_C6_RAW_CHUNK',key,f,i,len(chunks),c,flush=True)
print('Q7_C6_END',key,sys.argv[3],flush=True)
PYRECEIPT
exit "$rc"
