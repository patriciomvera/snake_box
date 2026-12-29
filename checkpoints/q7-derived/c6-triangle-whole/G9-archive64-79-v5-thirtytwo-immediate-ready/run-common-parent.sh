#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";key="${2:?g9_v5_p64_inherited_range_root|g9_v5_p64_new|g9_v5_p65_inherited_range_root|g9_v5_p65_new|g9_v5_p66_inherited_range_root|g9_v5_p66_new|g9_v5_p67_inherited_range_root|g9_v5_p67_new|g9_v5_p68_inherited_range_root|g9_v5_p68_new|g9_v5_p69_inherited_range_root|g9_v5_p69_new|g9_v5_p70_inherited_range_root|g9_v5_p70_new|g9_v5_p71_inherited_range_root|g9_v5_p71_new|g9_v5_p72_inherited_range_root|g9_v5_p72_new|g9_v5_p73_inherited_range_root|g9_v5_p73_new|g9_v5_p74_inherited_range_root|g9_v5_p74_new|g9_v5_p75_inherited_range_root|g9_v5_p75_new|g9_v5_p76_inherited_range_root|g9_v5_p76_new|g9_v5_p77_inherited_range_root|g9_v5_p77_new|g9_v5_p78_inherited_range_root|g9_v5_p78_new|g9_v5_p79_inherited_range_root|g9_v5_p79_new}"
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
case "$key" in g9_v5_p64_inherited_range_root|g9_v5_p64_new|g9_v5_p65_inherited_range_root|g9_v5_p65_new|g9_v5_p66_inherited_range_root|g9_v5_p66_new|g9_v5_p67_inherited_range_root|g9_v5_p67_new|g9_v5_p68_inherited_range_root|g9_v5_p68_new|g9_v5_p69_inherited_range_root|g9_v5_p69_new|g9_v5_p70_inherited_range_root|g9_v5_p70_new|g9_v5_p71_inherited_range_root|g9_v5_p71_new|g9_v5_p72_inherited_range_root|g9_v5_p72_new|g9_v5_p73_inherited_range_root|g9_v5_p73_new|g9_v5_p74_inherited_range_root|g9_v5_p74_new|g9_v5_p75_inherited_range_root|g9_v5_p75_new|g9_v5_p76_inherited_range_root|g9_v5_p76_new|g9_v5_p77_inherited_range_root|g9_v5_p77_new|g9_v5_p78_inherited_range_root|g9_v5_p78_new|g9_v5_p79_inherited_range_root|g9_v5_p79_new) ;; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "$key" <<'PYPLAN'
import pathlib,json,sys,hashlib
p=pathlib.Path(sys.argv[1]);key=sys.argv[2]
c=json.loads((p/'cases.json').read_bytes())[key]
sha=lambda b:hashlib.sha256(b).hexdigest()
assert c['sha256']=={'g9_v5_p64_inherited_range_root': '3347c6382c320d4a382dc96f9e0fa6637a8617189a406ff5f143ff53f78cf869', 'g9_v5_p64_new': 'e0dcc70c7d4e27cd2853758730faf3dab847ba7ec4c8ee3e152cdb98e986067f', 'g9_v5_p65_inherited_range_root': '2435a4125312669d8d70b4656aedc7482b426e2436a6cdcf456c10e7d7982ecc', 'g9_v5_p65_new': '1aaafe9dc9a508b67a6a0eafd65c347e57312faaffe41c23993e6534406d2009', 'g9_v5_p66_inherited_range_root': 'cdd1fd24ad22859642149ba570ed2956f2e17f267e39ec13295c9cef4c9c33ae', 'g9_v5_p66_new': '17399e1ae56aa671be2572f0d819a6de33db7bd4109813bbd4e02958277be817', 'g9_v5_p67_inherited_range_root': '361a88b0bbea9062d72f174b88a2406e3652a7e06bc88965ee0476da362475c0', 'g9_v5_p67_new': '3a70eef9df1084334b4d1877c69ec3f5c233ae1ce0df1edce8402429ca8e43fd', 'g9_v5_p68_inherited_range_root': '17aebd2466eae352f6c8c1478e2dca8fb06e9edf3d195a892a8f71ad7e5d02c0', 'g9_v5_p68_new': 'b73812bf185f81c055d72289326099f349e739f2b400ffee0e38dc11bbc12704', 'g9_v5_p69_inherited_range_root': '6ea8cdd50bc88ed41dec4b847f86ffa5ba5e59e2e35415c9d5bc5fbf79df9b9c', 'g9_v5_p69_new': 'fadb6b1931e3be74697401f4df531486e5a1206a584674379688634d446abcbb', 'g9_v5_p70_inherited_range_root': '27c3723967c77037913d123ea56cd105d8e5879f284a0c2f4372625c356ec78d', 'g9_v5_p70_new': 'e99f97813908e8f0cbe10760547a29fe51060115e0dd77eac51205fdbe1345a1', 'g9_v5_p71_inherited_range_root': '918ee7db4d0c387d5bc0f41b2163fcdca3acdb312c809426b167cc169c0e8631', 'g9_v5_p71_new': '4fa3f5976a34e51f1de32b8cb0c8aa01be10582b3e96ac5872d951c6f9fce1be', 'g9_v5_p72_inherited_range_root': '08a3a210de5592c013790b3cef10cc7464c98e5b3802f7ce94657192feca8dfc', 'g9_v5_p72_new': 'd1587ceea00265b1f06fc667b8361d8eac545596a4fb6f8f7f4ed438e10e7ee8', 'g9_v5_p73_inherited_range_root': '5318239baf39b531f14500d6c9a3e8c5bac67f2db29d2ee61d98cff4fdc32a6d', 'g9_v5_p73_new': 'ba4cb14face95cba06e88866db49b4ef86865aac6acf0b60d34e61af7022b7c7', 'g9_v5_p74_inherited_range_root': '0c22c14962d09def63a04d8318ac3144ec9736f4b37b7ced7a30b5390f332103', 'g9_v5_p74_new': '56c646a7f7c5c0f684b3d13c17080bfea0ccc574797045264f4378cfa3b6aef1', 'g9_v5_p75_inherited_range_root': '5615408ba1ba6ad712f306bc4d0eda9d8f9c7e0b300c5319135a560d0eadeecb', 'g9_v5_p75_new': '4b9f73188575e2bf0c14a4d3565c65c2a80badbbead3cd124353b506aa1a7c79', 'g9_v5_p76_inherited_range_root': 'c8d84bd2b3ee5dd953d09343d307727387605e26a531c7d341895337955f9dea', 'g9_v5_p76_new': 'cb42d566263c48244e19b05661d932b365fbccb524aa4ac5861ba42b0ad01885', 'g9_v5_p77_inherited_range_root': '6045b4f391513aefba8625daa2eedc4f95261d65fbef98e471cb710792c70488', 'g9_v5_p77_new': '8fc7a02c31961bf7ebc8f35aa6d00d4ea4701e356fabcf2ee3f3cc8eda44bcee', 'g9_v5_p78_inherited_range_root': 'c38a57271a869c9b8d0d33e6530b1d905d1e4a6f2ca24fc71082aba9c437563e', 'g9_v5_p78_new': '80dbf0ae7a78993877a1e9b6534bfa57b42235ac49b78df589312f7528e66d83', 'g9_v5_p79_inherited_range_root': '855f2696bc7051136935f8eae63e3e2f2a13dda1b383ef5856ab82a43ff3d6d6', 'g9_v5_p79_new': '615e8727183dd84321b16296050ca5ba31edcb549a458d90fe31985c821ed734'}[key]
assert sha((p/c['file']).read_bytes())==c['sha256']
assert c['subgoals'] in (0,4) and (p/c['file']).stat().st_size<=524288
parents=[a for a in json.loads((p/'PARENTS.json').read_text()) if a['path'] in c['inputs']];assert c['inputs']==[a['path'] for a in parents] and len(parents)==12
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
