#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";key="${2:?g9v6_p96_n0|g9v6_p96_n1|g9v6_p96_n2|g9v6_p96_n3|g9v6_p96_n4|g9v6_p96_n5|g9v6_p96_n6|g9v6_mid38|g9v6_p98_n0|g9v6_p98_n1|g9v6_p98_n2|g9v6_p99_n0|g9v6_p99_n1|g9v6_p99_n2|g9v6_mid39|g9v6_mid40|g9v6_p100_n0|g9v6_p100_n1|g9v6_p100_n2|g9v6_p101_n0|g9v6_p101_n1|g9v6_p101_n2|g9v6_mid41|g9v6_p102_n0|g9v6_p102_n1|g9v6_p102_n2|g9v6_p103_n0|g9v6_p103_n1|g9v6_p103_n2|g9v6_mid42|g9v6_mid49}"
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
case "$key" in g9v6_p96_n0|g9v6_p96_n1|g9v6_p96_n2|g9v6_p96_n3|g9v6_p96_n4|g9v6_p96_n5|g9v6_p96_n6|g9v6_mid38|g9v6_p98_n0|g9v6_p98_n1|g9v6_p98_n2|g9v6_p99_n0|g9v6_p99_n1|g9v6_p99_n2|g9v6_mid39|g9v6_mid40|g9v6_p100_n0|g9v6_p100_n1|g9v6_p100_n2|g9v6_p101_n0|g9v6_p101_n1|g9v6_p101_n2|g9v6_mid41|g9v6_p102_n0|g9v6_p102_n1|g9v6_p102_n2|g9v6_p103_n0|g9v6_p103_n1|g9v6_p103_n2|g9v6_mid42|g9v6_mid49) ;; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "$key" <<'PYPLAN'
import pathlib,json,sys,hashlib
p=pathlib.Path(sys.argv[1]);key=sys.argv[2]
c=json.loads((p/'cases.json').read_bytes())[key]
sha=lambda b:hashlib.sha256(b).hexdigest()
assert c['sha256']=={'g9v6_p96_n0': 'f4a5e8fbfdcf895a6d9459f532d068c2806afc12cd46a6a28daede0b7625a2e8', 'g9v6_p96_n1': '0a30902118efbf1111318e798d25515c9b1da14323a72293aa11aef02ee78ccd', 'g9v6_p96_n2': '6665e6ffd33bb5b739252e774f02b8c6e5aa94b09e5ec525207b55ad478ca4ce', 'g9v6_p96_n3': '22ac02424cc0771b857a98821a4bbfdaab6289f9ca172e096ced183a55549da7', 'g9v6_p96_n4': '4456e5c3e0bcace742a52b65973a5e74d405352f2dc64ab49b4656052a7b4c7e', 'g9v6_p96_n5': 'b6e47d17a60030f2cb93aaf79fc003d81cd3488acebe3af0c24e26de7c1efb2f', 'g9v6_p96_n6': 'b85be3f13ce51267c5fa07dc08f192b461d06fee2940dc0ff69463157b6a7efa', 'g9v6_mid38': '23c09313bddd95c1a7bfc9e046fbc32207ab9d8fba7de047753ea76a4de37dd4', 'g9v6_p98_n0': '601b4d695fdd63b6a80a5f00918923febeb296c9ed2c5f376f8fa7f378a99d31', 'g9v6_p98_n1': '3157a6c9816eec7f0e2e8dcac268ffa5d137e8412e6b88a2509770885b1eeb88', 'g9v6_p98_n2': '74d62c4de3ca94e1ad966cf16587eec8e6d4ec8120bfb78cb09bc2ec3ad9936c', 'g9v6_p99_n0': 'c8cc91c8ab5fb122aecba9180ef90ccaaf99c45bf5457faa90ffb32caa3a7340', 'g9v6_p99_n1': '96fc23767d48bda89bfe910d36aed767281ed797bf442c9b670fe14c4d4c25d9', 'g9v6_p99_n2': '8d5b01083c5d225ccd0ed44edd67a1313643d01685f1fb86058c0efdddc27c42', 'g9v6_mid39': '1b24d28c86344e04fcfc69261deaf7019cb778bcafcc91ea7ed3e30699b7997d', 'g9v6_mid40': '3f356e1e250ca3dd8545425a8bcdda73fc2b67ced1fadcb6f7fd6f48c1b6b9a6', 'g9v6_p100_n0': '4e400ed6bde54f027629b0fbdd2ccbb3f2aa5d3ea61a3981134b885d55dc95a9', 'g9v6_p100_n1': 'afa70d7e16b5c4360565c10c74fb9ddd3292b460b22acdba64f3384f01593b73', 'g9v6_p100_n2': 'cce9761a349b7a33599e1274630091ee9f512d1bf8744d7daa38e184e4b72d2b', 'g9v6_p101_n0': '9fdae6491fd0f0edc7c5a9b238b88c16992d1e534014fee2739239ab1de17816', 'g9v6_p101_n1': 'a1cefd7911c4d3857be16df5400829058280f2c97972d3d949c0bf8c8cec35e3', 'g9v6_p101_n2': 'be4b9b79f86bdd7ab015ff9ceb4950990a6d28364be6eb5d70b9a5a50c75704e', 'g9v6_mid41': 'c35f2f755dd2b10245d2ee1490d4f29d192206459449ebf45247c8269a6295e2', 'g9v6_p102_n0': '1b69dce3f24e05206f4849ca0c2dc460607ad50a6ac46ac90c10f8679e48af13', 'g9v6_p102_n1': 'f2bd740e4840ca62dda799d0f7f677bf5eef95df07997f4e65121fd03b241fa5', 'g9v6_p102_n2': 'd0a6dfb3fc2cea94ec54457c2ee81f5798482ec55b6f654716d9e4c8e2f3f434', 'g9v6_p103_n0': '68758377e4ff2ad933b864ffdfddd0c66172ec0739a0c610e97303621985e81d', 'g9v6_p103_n1': '42d88d70fdfcda5101db3a2bdce99d667eebac7f422c64bf0aad9156fd2cdf7d', 'g9v6_p103_n2': 'cfe4e47caeeef30dd6d4be87c47e8258a39ac62b053498816e955d77ff7f84a6', 'g9v6_mid42': '0760881dc55e81d1776069106275cbbccbd30274f71ac6e7101af4c3f60eded8', 'g9v6_mid49': '862dd2d1e6d94db2f95258bb2c23fcadf1afcbedb038b4a3373a7e16e37c9ca0'}[key]
assert sha((p/c['file']).read_bytes())==c['sha256']
assert c['subgoals'] in (0,2,4) and (p/c['file']).stat().st_size<=524288
parents=[a for a in json.loads((p/'PARENTS.json').read_text()) if a['path'] in c['inputs']];assert c['inputs']==[a['path'] for a in parents] and len(parents)=={'g9v6_p96_n0': 11, 'g9v6_p96_n1': 12, 'g9v6_p96_n2': 13, 'g9v6_p96_n3': 13, 'g9v6_p96_n4': 13, 'g9v6_p96_n5': 13, 'g9v6_p96_n6': 12, 'g9v6_mid38': 10, 'g9v6_p98_n0': 11, 'g9v6_p98_n1': 12, 'g9v6_p98_n2': 12, 'g9v6_p99_n0': 11, 'g9v6_p99_n1': 12, 'g9v6_p99_n2': 12, 'g9v6_mid39': 9, 'g9v6_mid40': 10, 'g9v6_p100_n0': 11, 'g9v6_p100_n1': 12, 'g9v6_p100_n2': 12, 'g9v6_p101_n0': 11, 'g9v6_p101_n1': 12, 'g9v6_p101_n2': 12, 'g9v6_mid41': 10, 'g9v6_p102_n0': 11, 'g9v6_p102_n1': 12, 'g9v6_p102_n2': 12, 'g9v6_p103_n0': 11, 'g9v6_p103_n1': 12, 'g9v6_p103_n2': 12, 'g9v6_mid42': 8, 'g9v6_mid49': 7}[key]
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
