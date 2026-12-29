#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";key="${2:?g9v6_p99_inherited_indent_v2|g9v6_p101_inherited_indent_v2|g9v6_p102_inherited_indent_v2|g9v6_p103_inherited_indent_v2|g9v6_p104_inherited_indent_v2|g9v6_p105_inherited_indent_v2|g9v6_p106_inherited_indent_v2|g9v6_p107_inherited_indent_v2|g9v6_p108_inherited_indent_v2|g9v6_p109_inherited_indent_v2|g9v6_p110_inherited_indent_v2|g9v6_p111_n1|g9v6_p111_n2|g9v6_p111_n3|g9v6_p111_n4|g9v6_p111_n5}"
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
case "$key" in g9v6_p99_inherited_indent_v2|g9v6_p101_inherited_indent_v2|g9v6_p102_inherited_indent_v2|g9v6_p103_inherited_indent_v2|g9v6_p104_inherited_indent_v2|g9v6_p105_inherited_indent_v2|g9v6_p106_inherited_indent_v2|g9v6_p107_inherited_indent_v2|g9v6_p108_inherited_indent_v2|g9v6_p109_inherited_indent_v2|g9v6_p110_inherited_indent_v2|g9v6_p111_n1|g9v6_p111_n2|g9v6_p111_n3|g9v6_p111_n4|g9v6_p111_n5) ;; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "$key" <<'PYPLAN'
import pathlib,json,sys,hashlib
p=pathlib.Path(sys.argv[1]);key=sys.argv[2]
c=json.loads((p/'cases.json').read_bytes())[key]
sha=lambda b:hashlib.sha256(b).hexdigest()
assert c['sha256']=={'g9v6_p99_inherited_indent_v2': '8bef2ff5f555ca4736db39a64f945eaf445b46163e139bc0b059839b14c39348', 'g9v6_p101_inherited_indent_v2': 'b8bf4e83a9d19cdaced9c7c3c8fdde85a7cd4076dc381d0485cf077b758dd8bb', 'g9v6_p102_inherited_indent_v2': '8b6d5a8c1bc5cedfe231c9ea98c5983d8ce08f5e463bfae83733152c1c0d3903', 'g9v6_p103_inherited_indent_v2': 'affe8f91275cbf596b768ccdb6edfd1448b9ab5d0f62e8be196861b6dc41f7b8', 'g9v6_p104_inherited_indent_v2': '1179ecd5e6514e647ca64d24391917f0dc10efcb231c8de4e65ef0efac13b745', 'g9v6_p105_inherited_indent_v2': '7e31d837ce911a1007ac6eb6db8429fefea3dde4b5a26ba12ed7dc924c4ba136', 'g9v6_p106_inherited_indent_v2': '132a858ac305b4b10cf7ca27362c58d142b991a1c33c00c4dd6f16a6ea4d37ae', 'g9v6_p107_inherited_indent_v2': 'db590004921f501a7065ea848dd4640fadc98f444c48dfc1da529cb287af7a75', 'g9v6_p108_inherited_indent_v2': 'bcaa96921d7de5bb45f3d15d01d719395c261327938c1a69a8c851624afee826', 'g9v6_p109_inherited_indent_v2': '36dde99b50fa2a364fb7aec3650b16edcde0bb90b98fea387dcc0c24e6049706', 'g9v6_p110_inherited_indent_v2': '02590b6923f2d32da8864435e646b5c54d5cc99ec3a6e4507f6f78aa05da3419', 'g9v6_p111_n1': '1e076b2b6284aab126a5027498ca5d2ac0f874f7d31c3fdd739d756c9960664c', 'g9v6_p111_n2': 'cc0ff04292e41133b424a7f7b9ca277df888adf0fd6b4fd0bb984cb1b0efca9c', 'g9v6_p111_n3': 'ee73ee751327d9a7941aa01569b591b5dc6ad35f833f07c86cdcabcc8d57087d', 'g9v6_p111_n4': '5ea403e2a541ea36ef2ecadc5d8a29ccc8929d7acd306554549d0c8e5bcc6e0d', 'g9v6_p111_n5': '12120c99ce99e7fdc64c533f91669e8c18ad8744b4898025a7b64a757e2c393c'}[key]
assert sha((p/c['file']).read_bytes())==c['sha256']
assert c['subgoals'] in (0,2,4) and (p/c['file']).stat().st_size<=524288
parents=[a for a in json.loads((p/'PARENTS.json').read_text()) if a['path'] in c['inputs']];assert c['inputs']==[a['path'] for a in parents] and len(parents)=={'g9v6_p99_inherited_indent_v2': 12, 'g9v6_p101_inherited_indent_v2': 12, 'g9v6_p102_inherited_indent_v2': 12, 'g9v6_p103_inherited_indent_v2': 12, 'g9v6_p104_inherited_indent_v2': 12, 'g9v6_p105_inherited_indent_v2': 12, 'g9v6_p106_inherited_indent_v2': 12, 'g9v6_p107_inherited_indent_v2': 12, 'g9v6_p108_inherited_indent_v2': 12, 'g9v6_p109_inherited_indent_v2': 12, 'g9v6_p110_inherited_indent_v2': 12, 'g9v6_p111_n1': 12, 'g9v6_p111_n2': 13, 'g9v6_p111_n3': 13, 'g9v6_p111_n4': 13, 'g9v6_p111_n5': 13}[key]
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
