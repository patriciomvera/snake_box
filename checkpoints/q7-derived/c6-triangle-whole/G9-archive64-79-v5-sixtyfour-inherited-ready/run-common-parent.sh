#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";key="${2:?g9_v5_p64_range1|g9_v5_p64_range2|g9_v5_p64_range3|g9_v5_p64_range4|g9_v5_p65_range1|g9_v5_p65_range2|g9_v5_p65_range3|g9_v5_p65_range4|g9_v5_p66_range1|g9_v5_p66_range2|g9_v5_p66_range3|g9_v5_p66_range4|g9_v5_p67_range1|g9_v5_p67_range2|g9_v5_p67_range3|g9_v5_p67_range4|g9_v5_p68_range1|g9_v5_p68_range2|g9_v5_p68_range3|g9_v5_p68_range4|g9_v5_p69_range1|g9_v5_p69_range2|g9_v5_p69_range3|g9_v5_p69_range4|g9_v5_p70_range1|g9_v5_p70_range2|g9_v5_p70_range3|g9_v5_p70_range4|g9_v5_p71_range1|g9_v5_p71_range2|g9_v5_p71_range3|g9_v5_p71_range4|g9_v5_p72_range1|g9_v5_p72_range2|g9_v5_p72_range3|g9_v5_p72_range4|g9_v5_p73_range1|g9_v5_p73_range2|g9_v5_p73_range3|g9_v5_p73_range4|g9_v5_p74_range1|g9_v5_p74_range2|g9_v5_p74_range3|g9_v5_p74_range4|g9_v5_p75_range1|g9_v5_p75_range2|g9_v5_p75_range3|g9_v5_p75_range4|g9_v5_p76_range1|g9_v5_p76_range2|g9_v5_p76_range3|g9_v5_p76_range4|g9_v5_p77_range1|g9_v5_p77_range2|g9_v5_p77_range3|g9_v5_p77_range4|g9_v5_p78_range1|g9_v5_p78_range2|g9_v5_p78_range3|g9_v5_p78_range4|g9_v5_p79_range1|g9_v5_p79_range2|g9_v5_p79_range3|g9_v5_p79_range4}"
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
case "$key" in g9_v5_p64_range1|g9_v5_p64_range2|g9_v5_p64_range3|g9_v5_p64_range4|g9_v5_p65_range1|g9_v5_p65_range2|g9_v5_p65_range3|g9_v5_p65_range4|g9_v5_p66_range1|g9_v5_p66_range2|g9_v5_p66_range3|g9_v5_p66_range4|g9_v5_p67_range1|g9_v5_p67_range2|g9_v5_p67_range3|g9_v5_p67_range4|g9_v5_p68_range1|g9_v5_p68_range2|g9_v5_p68_range3|g9_v5_p68_range4|g9_v5_p69_range1|g9_v5_p69_range2|g9_v5_p69_range3|g9_v5_p69_range4|g9_v5_p70_range1|g9_v5_p70_range2|g9_v5_p70_range3|g9_v5_p70_range4|g9_v5_p71_range1|g9_v5_p71_range2|g9_v5_p71_range3|g9_v5_p71_range4|g9_v5_p72_range1|g9_v5_p72_range2|g9_v5_p72_range3|g9_v5_p72_range4|g9_v5_p73_range1|g9_v5_p73_range2|g9_v5_p73_range3|g9_v5_p73_range4|g9_v5_p74_range1|g9_v5_p74_range2|g9_v5_p74_range3|g9_v5_p74_range4|g9_v5_p75_range1|g9_v5_p75_range2|g9_v5_p75_range3|g9_v5_p75_range4|g9_v5_p76_range1|g9_v5_p76_range2|g9_v5_p76_range3|g9_v5_p76_range4|g9_v5_p77_range1|g9_v5_p77_range2|g9_v5_p77_range3|g9_v5_p77_range4|g9_v5_p78_range1|g9_v5_p78_range2|g9_v5_p78_range3|g9_v5_p78_range4|g9_v5_p79_range1|g9_v5_p79_range2|g9_v5_p79_range3|g9_v5_p79_range4) ;; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "$key" <<'PYPLAN'
import pathlib,json,sys,hashlib
p=pathlib.Path(sys.argv[1]);key=sys.argv[2]
c=json.loads((p/'cases.json').read_bytes())[key]
sha=lambda b:hashlib.sha256(b).hexdigest()
assert c['sha256']=={'g9_v5_p64_range1': '84fda2ccce86a31d5c26720d3760dd74dc71fad93a2bd13f2a565d7a43ac609e', 'g9_v5_p64_range2': 'cb9cb2ad202dd2a07d53dff2c4a1bff1c3724ab144ebe4dd11fd66a9a2553f05', 'g9_v5_p64_range3': 'e7ef1283e8b00d087e64fb6a72dc8856aee9c42d8e8716ee2374d79eb42f9b07', 'g9_v5_p64_range4': '58980c7e7f1c806f02e3ffc80a0a9eec270e13d5eec505361c8b05785cfd9a3f', 'g9_v5_p65_range1': '87e2afbf56327cd8cdcf17c4515e5a49a2f358934545d17fa0094274dbd02957', 'g9_v5_p65_range2': '82c4446f3d329a20103605541a6667f09e67bc28ae65e54fcc47959cc704e52b', 'g9_v5_p65_range3': '74f9e0449e95f7d8c2b1d6c22a7ae10d91099a2ec73aacf9a3b1c575b4ce1643', 'g9_v5_p65_range4': '8131c79c00812571104ebcc9483027dbe33e8c14bde813ccb46c6f64660e2cd6', 'g9_v5_p66_range1': '8ee4f1a3a85f736b0b9c3b36527e21a9cd561c9722d68a27f85f9b6263247ba1', 'g9_v5_p66_range2': '03fa5fad1fb50f349a998f269527de5fcc3f8f54cb54e977540e5c122637f8a3', 'g9_v5_p66_range3': 'cc3d2247a23b0712f6253faf82c7954d7dab63de2e56108c06a6585aef40851b', 'g9_v5_p66_range4': '26504ce9a49008e58f04a120f53c96b0d735324f30c7f636e8068c8dc2761140', 'g9_v5_p67_range1': '928537335a719ddbdbb379f74c7f193c48a7490b6a2b08774a65ef053536d696', 'g9_v5_p67_range2': '61a3a356934ed454c1df1c45dbca0162b7351db5ded9116ebcce886a8439e658', 'g9_v5_p67_range3': '9e9a9e65421279ea4bd03cf2e4500ca0cd9eff2b5a3e9b495f46ddbd6bfd0075', 'g9_v5_p67_range4': 'ab09f369f5b43d7f97f3aaeefb6582bb08a74af2b4252d55dc46ca057c59e5d4', 'g9_v5_p68_range1': 'ca37d172e693c35733c1af3bb1298d9752c98c42925a333a766572271a2f2100', 'g9_v5_p68_range2': 'd5934cbe39011bb4adc9183632654330b0e48630c7d6f018a572a743868c6e44', 'g9_v5_p68_range3': '6e4a19cbd633c84e2fe30ac9af524b941ec00f2ba1094fc99fae596a52028af0', 'g9_v5_p68_range4': '08d48b7cded0cfe7b06e67a14a7a48a93a5d16bcc8079c7d12929bda9dc41744', 'g9_v5_p69_range1': '0434c492053858f41d79a0a5c90fe35f1f3084abaa5791d65d9515af39c9e661', 'g9_v5_p69_range2': 'fef73a3e82e18d664710f34beadcb943b52f3535316a4e65ef9ee5c3beea6cb9', 'g9_v5_p69_range3': '47ec2a0a8e5f8e394df3a2085bb0ad8a7acc6f5edc3c601f21d58666b869a08b', 'g9_v5_p69_range4': 'e02f093697db7939d526ec70bde426669fe39c46dea1f18fa610a47166b05b7c', 'g9_v5_p70_range1': '09c16011616d2f1af41b4cc0279145e3f8d31b0b87d1228ba4b2f7843e45c966', 'g9_v5_p70_range2': '0eb82644b8316b8adeb80bede41f30630d02584aed2c1f43b3866e332c1ba06d', 'g9_v5_p70_range3': 'e0fbed3b39afd65af0554e96f8e30932c6746f585f09dc4b43e56e14316dac16', 'g9_v5_p70_range4': '8e0a6d61cbb4d214454c5bd16bb00f6d58a008709299c253914bce81c0649122', 'g9_v5_p71_range1': 'f78fd352340308726d76b8c0953538f244c65a108eda593b5f93b1a9f8ba0337', 'g9_v5_p71_range2': '2236176cbdb97a13cc51a6f79663d232c96971355cfd8ec15c09bbf25f233051', 'g9_v5_p71_range3': '7eed68a5b5223ea64131f96d50d1175705eca42ab7a82baa3b610c9fe0e617f0', 'g9_v5_p71_range4': '1805938dc6dd848ec1bbd4087f1aef8bb3c5672a5ccec7d8bbb075cbe76ea578', 'g9_v5_p72_range1': 'bc20ee98bace02df457f6132cef9da534d33de9165a65986557b45dfdd332aed', 'g9_v5_p72_range2': '2621678db767b825f15ae5a323c0a2ddaa8d3b51498d31cc554143ab62423c75', 'g9_v5_p72_range3': '7c51d21b01cac47348c0b68b6737aa66462f359a2f7c98f28257b25e5996d696', 'g9_v5_p72_range4': 'd488c64719227e439a6c6bfc347e2a7bfee903017965bfc778d9044de05f0358', 'g9_v5_p73_range1': '58bbb07a4ea67e1eb257dd580d73b1ac4ba242e61788fbb4e06db1f54142d2f7', 'g9_v5_p73_range2': '18f61f05875fb8719783bed9eff8270b168c90a31c9bfc14ae8c1de13f0f1306', 'g9_v5_p73_range3': 'd3faf92f7e6eda6022f6a43135f24e24c07cbea2b0f322bd448faa1024e6cca8', 'g9_v5_p73_range4': 'd9e1d498ebb2f76efde3c6cbf6fbc55dd352a272c81f6092eec240bdb0a28970', 'g9_v5_p74_range1': '1947bf29f5a5b967901d843707cd9f332b8ea6de53b9e2e61a9d0485d722e12a', 'g9_v5_p74_range2': '08df9af8af01a5f12ee5533e62e72b19562477ec3581283a25f6de111b15d20a', 'g9_v5_p74_range3': 'df023ff07ec188ac84a0772fcadfef618c87746da07f8edb50d3d4622d2dadf6', 'g9_v5_p74_range4': '00db98a62e950146fd1f7542b6a08fac571be03a76c864292a10fd04e30de043', 'g9_v5_p75_range1': '317b851873bf52fd1ab69b50198e219e9387c212e966265a82dc5f377415f48d', 'g9_v5_p75_range2': '76651e44ea7d9288246de44a02f975eb14b17ae8f13ff635ac00c76baaa95ca1', 'g9_v5_p75_range3': 'efa56ce74eef6a70ba16197db14a2775607cd2b0ff712f4b54592ba42f028d8c', 'g9_v5_p75_range4': 'c59230a6c130a53dc268d7975cb90ae2f4c08d3460dd7c51291b2f7f718a1c91', 'g9_v5_p76_range1': '61cdb554c85bee5ac279127a477c9d106009aa287b863f244ab973f23a33015b', 'g9_v5_p76_range2': '79de5c06c896d3e1bcbd4d0c32e032d1fd133f5da2e123758c330df8395124f1', 'g9_v5_p76_range3': '12548c72eb4748db236690494f0e7809f642c2b84f7869ae2eca561c2ad13866', 'g9_v5_p76_range4': '1368ce6ceca438728c3b0e6fa6c47ce6b363284dc1a97a61e060f07505162e99', 'g9_v5_p77_range1': 'ff1510e8e055f2286e2a0d6f9858f66c9e5e12d2a56b9d4e045761d47279e308', 'g9_v5_p77_range2': 'e686bd5bfeb9d9a0bebd621a821b0ef00c3de4b4c661dac3922209b89a334b2f', 'g9_v5_p77_range3': '08a76c35691ddeac26ea2ef40728c5053743d108960d8ad5ac273aca9bd18a9f', 'g9_v5_p77_range4': '291627016a793e7cca09eacee70065a4b62bbb41161c36c53e2bf583e8dd88f2', 'g9_v5_p78_range1': 'd7a20048b17a1cf8e33f415c740f1d22f3582e217117f1d7a9332de78feeeb5f', 'g9_v5_p78_range2': '583a6922cb90577c3aa7fda49d61823783fe4308091e84a7bde1276977885ef9', 'g9_v5_p78_range3': '6d75be74640ef63969fd27820adaf7a00f4492adf1dab531625f9d7dc494647d', 'g9_v5_p78_range4': '26270fc92ac8fa935efd2bb367388b4230b3ca2ba11aa5d4af27bc5f0b3fa02d', 'g9_v5_p79_range1': '7a2ddfef6d4939fac559b4903c39b378d5355ed51bbbcb55d9ba99853b1823fa', 'g9_v5_p79_range2': '082947e2febc5b5a4347e4289ed0baf49e7bff9cf48520be2fa96fc38cb81be0', 'g9_v5_p79_range3': 'b5a128521a12612cd1a90d674f1c362b0cad6da75f3269efe6c6db3fa460e95f', 'g9_v5_p79_range4': '043597f17c1e2df57b80f3f91e902723be0ce678495080fd04bccdceedeca14a'}[key]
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
