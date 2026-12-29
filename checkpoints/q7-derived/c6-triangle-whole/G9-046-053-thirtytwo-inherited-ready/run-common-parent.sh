#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";key="${2:?g9_046_range_h1|g9_046_range_h2|g9_046_range_h3|g9_046_range_h4|g9_047_range_h1|g9_047_range_h2|g9_047_range_h3|g9_047_range_h4|g9_048_range_h1|g9_048_range_h2|g9_048_range_h3|g9_048_range_h4|g9_049_range_h1|g9_049_range_h2|g9_049_range_h3|g9_049_range_h4|g9_050_range_h1|g9_050_range_h2|g9_050_range_h3|g9_050_range_h4|g9_051_range_h1|g9_051_range_h2|g9_051_range_h3|g9_051_range_h4|g9_052_range_h1|g9_052_range_h2|g9_052_range_h3|g9_052_range_h4|g9_053_range_h1|g9_053_range_h2|g9_053_range_h3|g9_053_range_h4}"
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
case "$key" in g9_046_range_h1|g9_046_range_h2|g9_046_range_h3|g9_046_range_h4|g9_047_range_h1|g9_047_range_h2|g9_047_range_h3|g9_047_range_h4|g9_048_range_h1|g9_048_range_h2|g9_048_range_h3|g9_048_range_h4|g9_049_range_h1|g9_049_range_h2|g9_049_range_h3|g9_049_range_h4|g9_050_range_h1|g9_050_range_h2|g9_050_range_h3|g9_050_range_h4|g9_051_range_h1|g9_051_range_h2|g9_051_range_h3|g9_051_range_h4|g9_052_range_h1|g9_052_range_h2|g9_052_range_h3|g9_052_range_h4|g9_053_range_h1|g9_053_range_h2|g9_053_range_h3|g9_053_range_h4) ;; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "$key" <<'PYPLAN'
import pathlib,json,sys,hashlib
p=pathlib.Path(sys.argv[1]);key=sys.argv[2]
c=json.loads((p/'cases.json').read_bytes())[key]
sha=lambda b:hashlib.sha256(b).hexdigest()
assert c['sha256']=={'g9_046_range_h1': 'a97bca33307b762c4a253699196e73c74a37e9356020f3f0338ea53444cd1e9e', 'g9_046_range_h2': '5ae095a28133ecdf6324e7acc9998562e53351cc2e1e18ad0afc44fca910a758', 'g9_046_range_h3': '84817e109756ae90e5a88cd336b77b497e4f7e90189d8271ac8348a564b0d0c4', 'g9_046_range_h4': '5d6eb48edf5b05d0710c48a82e2bdf8c23a7d4a6e2e23302d04e3ef2e1278f68', 'g9_047_range_h1': 'e09e8e8d85a2f4cbb22ccf81286fba860514afca16bb399f3ac22ec0a9733bba', 'g9_047_range_h2': '5c669829a6efd85c86e1bc1769af3a3d7a399f3cddf0b071d89c5f120771b5ff', 'g9_047_range_h3': '2229b60e15660b39c0d4912211e3e07b8bd5a96ae2bebe76011fac8622d2d5d7', 'g9_047_range_h4': '33fa0f161828b7daaebb511480dbf508664c3ec2c8a40a512fe91dde0c884c80', 'g9_048_range_h1': '3f892ea50e9265ec8829c12b7876fbfded48f88a9f7950b5925544850e3b0771', 'g9_048_range_h2': '777945b4890bde290e70177ea94b2f4d8fec0254c5a03fbe89abfe2202aeaceb', 'g9_048_range_h3': '8147680bfa769d2cabdb318b33eb93152649633fb18ec08947890b8045efe88f', 'g9_048_range_h4': '3928640a438a58bd10f6eb562023b6850daaa516cac6832dc1c6256227ac492a', 'g9_049_range_h1': '0ac20e228397f12bfbcfc5e0668405931a2471bd66a4f84ed9b9c48faee5a6a1', 'g9_049_range_h2': '57e7efa02a7c0df3dfb7f94c1e0515285ac8b0583bc0cf622e20fc26b579fb8b', 'g9_049_range_h3': 'ab4978e28f274e56a8bc6d98550b342255f3ba8ca24e1a399d0bf84c98424432', 'g9_049_range_h4': '5a41c03e13354fa29d8dbf582e7a4b812590913c6cfec99b6a97eb1dcc044e6f', 'g9_050_range_h1': '028a85a91ff68c267cfe3ec823b238d74f7cd879dddeaadb92f641cc80d120b1', 'g9_050_range_h2': 'eae6871a36b2c6364fa23725ae6deab8e59b37f9b5b6afaec5d131cf7e597edc', 'g9_050_range_h3': 'dece9e3ed14f57a19ca34b4828af4e397ebb929fc4177c5eeefcac51d2c187de', 'g9_050_range_h4': '690b8ae7861909ab1380fd983fde51ea338f148dd89aefa03761c04d06273ff4', 'g9_051_range_h1': '397876b45fe46729b1c089cfe1f7d5cbc3524320af2421823b7354013f6b05c8', 'g9_051_range_h2': 'f6a1692ce43c2e9a9cb6c27f83e1221990e771d74f1046eb31af49cfcb447685', 'g9_051_range_h3': '9721c7d864f9e4ea943aa820a27cb649d45fe819998e8b97fe3e1c34a65fec20', 'g9_051_range_h4': '3e9f4a19023d2b65cd80741379dfc97e5211162fa0d98eca9b581398d64528c9', 'g9_052_range_h1': 'bc5a720084c5dadda1b504d4e9085dff2a127d269e1d43b4a2d5f7e7bd1bec32', 'g9_052_range_h2': '19b2bc688da10fc60ccf3f24d0c454335c8efdd47b06b9113153f6785d7bb00f', 'g9_052_range_h3': '7fabccf2628228383138e004252b8718adaf93ab4fb115533e8b5eb301380547', 'g9_052_range_h4': 'fa42e641cd8a47eba6325fe468fa8ae3d8d648dfef9717e4851630b066cd7d15', 'g9_053_range_h1': '2fcd922e01a1c9bf8b477c72b5464f40e56814e226acb384c347c25d086a568f', 'g9_053_range_h2': 'cbd60826cd028b83655c14d724bdd0c2233876793ef60bf7386e8e77c5ea9102', 'g9_053_range_h3': '8e7d4fce472498338f3c339e68fb13953f1fb928f94f58634c7e58b04de2f4f4', 'g9_053_range_h4': 'd437f5d1931251fbd84d630a7f29f630eb22b96de579fc090f3f2e2f03872b22'}[key]
assert sha((p/c['file']).read_bytes())==c['sha256']
assert c['subgoals']==0 and (p/c['file']).stat().st_size<=524288
parents=[a for a in json.loads((p/'PARENTS.json').read_text()) if a['path'] in c['inputs']];assert c['inputs']==[a['path'] for a in parents] and len(parents)==13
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
