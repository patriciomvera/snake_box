#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";key="${2:?g33v6_01|g33v6_02|g33v6_03|g33v6_04|g33v6_05|g33v6_06|g33v6_07|g33v6_08|g33v6_09|g33v6_10|g33v6_11|g33v6_12|g33v6_13|g33v6_14|g33v6_15|g33v6_16|g33v6_17|g33v6_18|g33v6_19|g33v6_20|g33v6_21|g33v6_22|g33v6_23|g33v6_24|g33v6_25|g33v6_26|g33v6_27|g33v6_28|g33v6_29|g33v6_30|g33v6_31|g33v6_32}"
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
case "$key" in g33v6_01|g33v6_02|g33v6_03|g33v6_04|g33v6_05|g33v6_06|g33v6_07|g33v6_08|g33v6_09|g33v6_10|g33v6_11|g33v6_12|g33v6_13|g33v6_14|g33v6_15|g33v6_16|g33v6_17|g33v6_18|g33v6_19|g33v6_20|g33v6_21|g33v6_22|g33v6_23|g33v6_24|g33v6_25|g33v6_26|g33v6_27|g33v6_28|g33v6_29|g33v6_30|g33v6_31|g33v6_32) ;; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "$key" <<'PYPLAN'
import pathlib,json,sys,hashlib
p=pathlib.Path(sys.argv[1]);key=sys.argv[2]
c=json.loads((p/'cases.json').read_bytes())[key]
sha=lambda b:hashlib.sha256(b).hexdigest()
assert c['sha256']=={'g33v6_01': '0073949551e0d36e78d0a1f7186a54fcc17b19c7c2207d21bfd02a92e6387d4f', 'g33v6_02': '3ed27384bf265ebc2ac3c2e02093d8ba483c9ae9f91cc62bf764898359488a07', 'g33v6_03': 'bda487f75d7ff3df66c71d70eeead407b04cdadb13cdc3dd53b261f096f6e43d', 'g33v6_04': '25b884a9b577d3fe449f412e95d48e89fb0238966466488718b8756f3a2fa3bb', 'g33v6_05': 'a0f21fe1714165fd66c6a2ad98be5696b05499be81e380e651ccc989cd664a74', 'g33v6_06': 'eadb17abac0893499ea0fd32c7fafc28d701d89543c7811a982b480b53c3a6cd', 'g33v6_07': 'f60d59b0172bcf06399113f3dd5c18aa6fe9f350978c668db849b5891f11ab6a', 'g33v6_08': '79cae2ae9b3217b0d7000da36bc30a0761f5557bfb43650b66535bf2eea920cb', 'g33v6_09': 'ed2af3e431a8da9fe2903b2c61e5aa8dd140e2145daa09e04c7288208d24dcdd', 'g33v6_10': '551cdf1887cda6b0be3c731d1adfebb818461961c8b26164882ceff5f48dc4c4', 'g33v6_11': 'aa222a074f7dd7fa6a40fbebefc2c59f020640a61e0180cf960214daf5ba75a5', 'g33v6_12': 'a281a2ba768fc199b6438a2add45bc3f6ff27258dd0b345dcd15ea13c2dde096', 'g33v6_13': 'dcf88e43405d771246915d4f83453a03be5405581cfbdf4afd912117af737f1a', 'g33v6_14': '6e3da4efe7e86a30ce6c575616a10c28cd4cf947276291cda5fd1bdb68363017', 'g33v6_15': '4dba2c8901dddf3231ee8cf049165a6d5a1d1c86c78a21633f3ae3bc31e80e3a', 'g33v6_16': 'cb4b4a3a90437cd1ecd3a74c57b5a9735f267db7737a5521eb775c2b5d8b5b00', 'g33v6_17': 'ee96e3c5570fdf87fd31ff919f1a9f0abc8bd2495bf81fbb1e8af914bc7f9698', 'g33v6_18': '39d0c374b25b08c36b3f0874dda25b36d8f7eac47be37020414b4a6ad5cbbcf2', 'g33v6_19': '1faca8f048e2f4c0a30e64e25acf44321064e99fff26440095c15de2f507d52d', 'g33v6_20': '940d28772b9d9664fc36169cb893c779d07fe3607c30d10cea0f088ae4dbe6eb', 'g33v6_21': '06d50aebc9523e2b0ad45a5548e40b3903c00fcea3c74f7c9a05c9a8157bf308', 'g33v6_22': 'cee18b57d612a730b604974568664db7a13c44736082c0188925699a31f303fd', 'g33v6_23': '2d435b527c144fe57f707337aff2b3d0a114ea402fa3dbce5df0af01cf0d7660', 'g33v6_24': '2265f206408c9d4574075ea45de56d83243bf0fc919435fca5d14a22c54c9fd1', 'g33v6_25': 'dccacc7f5af1534f51aebe8ce6fc03f752e914526beb535fa938e7cb4172cd82', 'g33v6_26': '6178d5f4ec275fdc209b21ee17efb9aa0fe3c7cdd875b7fed211ae9e84c3694f', 'g33v6_27': '3e60f2ed3e9e36244c0c1aac62ef3e27b5bfb07f685efce5e4b90becaa955b82', 'g33v6_28': '01890b1356caaf4a9c1bf491ef29f088664c99be497820e38e191ad8448f0f88', 'g33v6_29': '6bb373027e423fdd428ab79d98362853652c7b3405c2a6e2ef33a46739bf6833', 'g33v6_30': '028c2e5525eef76a274b01d1288a8d0d8eb7e4a305cbf112811fe1f039f09532', 'g33v6_31': '7f1933f4c3f22fbc612085df076145e9af1b6278e3bf0b196aebf2a69ffbfcda', 'g33v6_32': 'd5602146269ed4211b785bbb58b5c66df708e7abe481d5d2cf744d7ef2f3d89e'}[key]
assert sha((p/c['file']).read_bytes())==c['sha256']
assert c['subgoals'] in (0,2,4) and (p/c['file']).stat().st_size<=524288
parents=[a for a in json.loads((p/'PARENTS.json').read_text()) if a['path'] in c['inputs']];assert c['inputs']==[a['path'] for a in parents] and len(parents)=={'g33v6_01': 8, 'g33v6_02': 8, 'g33v6_03': 9, 'g33v6_04': 9, 'g33v6_05': 9, 'g33v6_06': 9, 'g33v6_07': 10, 'g33v6_08': 10, 'g33v6_09': 10, 'g33v6_10': 10, 'g33v6_11': 10, 'g33v6_12': 10, 'g33v6_13': 10, 'g33v6_14': 10, 'g33v6_15': 11, 'g33v6_16': 11, 'g33v6_17': 11, 'g33v6_18': 11, 'g33v6_19': 11, 'g33v6_20': 11, 'g33v6_21': 11, 'g33v6_22': 11, 'g33v6_23': 11, 'g33v6_24': 11, 'g33v6_25': 11, 'g33v6_26': 11, 'g33v6_27': 11, 'g33v6_28': 11, 'g33v6_29': 12, 'g33v6_30': 12, 'g33v6_31': 12, 'g33v6_32': 12}[key]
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
