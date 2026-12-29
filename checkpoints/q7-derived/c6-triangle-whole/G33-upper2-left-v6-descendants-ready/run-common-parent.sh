#!/usr/bin/env bash
# Exact 2 independent alternative reductions. No checkout or proof modification.
set -euo pipefail
umask 077
pkg="$(cd "$(dirname "$0")" && pwd)"
mode="${1:?--plan|--verify-only|--run}";key="${2:?g33v6_left_01|g33v6_left_02|g33v6_left_03|g33v6_left_04|g33v6_left_05|g33v6_left_06|g33v6_left_07|g33v6_left_08|g33v6_left_09|g33v6_left_10|g33v6_left_11|g33v6_left_12|g33v6_left_13|g33v6_left_14|g33v6_left_15|g33v6_left_16|g33v6_left_17|g33v6_left_18|g33v6_left_19|g33v6_left_20|g33v6_left_21|g33v6_left_22|g33v6_left_23|g33v6_left_24|g33v6_left_25|g33v6_left_26|g33v6_left_27|g33v6_left_28|g33v6_left_29|g33v6_left_30|g33v6_left_31|g33v6_left_32|g33v6_left_33|g33v6_left_34|g33v6_left_35|g33v6_left_36|g33v6_left_37|g33v6_left_38}"
test "$#" = 2
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
case "$key" in g33v6_left_01|g33v6_left_02|g33v6_left_03|g33v6_left_04|g33v6_left_05|g33v6_left_06|g33v6_left_07|g33v6_left_08|g33v6_left_09|g33v6_left_10|g33v6_left_11|g33v6_left_12|g33v6_left_13|g33v6_left_14|g33v6_left_15|g33v6_left_16|g33v6_left_17|g33v6_left_18|g33v6_left_19|g33v6_left_20|g33v6_left_21|g33v6_left_22|g33v6_left_23|g33v6_left_24|g33v6_left_25|g33v6_left_26|g33v6_left_27|g33v6_left_28|g33v6_left_29|g33v6_left_30|g33v6_left_31|g33v6_left_32|g33v6_left_33|g33v6_left_34|g33v6_left_35|g33v6_left_36|g33v6_left_37|g33v6_left_38) ;; *) exit 64;; esac
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
python3 -I - "$pkg" "$key" <<'PYPLAN'
import pathlib,json,sys,hashlib
p=pathlib.Path(sys.argv[1]);key=sys.argv[2]
c=json.loads((p/'cases.json').read_bytes())[key]
sha=lambda b:hashlib.sha256(b).hexdigest()
assert c['sha256']=={'g33v6_left_01': '18bc34fbd2a4011e86d203f320b85a2dbcda92052e238dd527ce0de00b45b61d', 'g33v6_left_02': '495f2dee9a5a083ff39799f0891c49cd3e984ff564b8cd9cba370710540a704f', 'g33v6_left_03': '7975be85448d641b9febb3fbce329b5c97a0bc81fec771a312a561296ff61370', 'g33v6_left_04': 'c09ddb0aa4078b4a9d1110d55decee556f4ec472c45d09d78f52052ec62e91fd', 'g33v6_left_05': 'e62d1eee8988d0e0e2e92efc865d51720e278b2f01d432e6a30675e3766b41a5', 'g33v6_left_06': '976689be4b17f67e356675994593a4634799997100d11be763b674f16c82a818', 'g33v6_left_07': '4ee6648693a90aff0e97e56b76292b52ae6682a95874845f08674ba274c36502', 'g33v6_left_08': 'aafbf0150a45c12cb03cab65a8469e72d6767c819bf74e9558bb18a04d82ed5e', 'g33v6_left_09': '72cfff44ea6117d0723feb939eb6386b9f1a5d71a0c6837aa7871a506585282b', 'g33v6_left_10': '4077245a2bdb43cfaad670d0cd81b8d7c2a4c73ccbb2568841e51d4acaccd196', 'g33v6_left_11': '32920a7c67c488acf6cb50505a5bacaec2042e1a6f591a601af23b07f389782a', 'g33v6_left_12': '4057d5a430360a01f7037cde360ff79b06a5a6b5a9ad338e8a4c6feedd10fa10', 'g33v6_left_13': 'c77183635ca719b2f339a3edf4b6fe0a64b6c09e0b28b962ce23eb82788f901c', 'g33v6_left_14': '0523db59d5542c21e25c8910731bbd403a7a92d7b34be18e71e4133ddfb76fd6', 'g33v6_left_15': '9eff4d1467ef17f3812471c5398c82286a1e80c77c915c6141dd7b16463b6bbf', 'g33v6_left_16': 'e6e43f25cd9d2146754dafdbe2010485504bae77caa415b1dcaf5a1e6b88b1d1', 'g33v6_left_17': 'f0c22717d6b5fdeb9aacd0339a8feb9343e0234784f79823da962c015c89cfdd', 'g33v6_left_18': '798c0f8dbb5aa630bd7e53eb06a7440e19e72137b6f9824288457f8cd000f29d', 'g33v6_left_19': 'e018d3dd11f60657723f2aa3a0a2b5631d1bb086c88f318b6a60f76231744848', 'g33v6_left_20': '49f2b4f19f08a497e156dbba0e011670e38f01ebaf224dc57878fad76dd738aa', 'g33v6_left_21': 'f32281cab1e8c2b6ef0e62e56ddeef725b423a7be0d0151a740e88cf01052dc1', 'g33v6_left_22': 'bfba9e8419ebbfa4d32e3a6354d4729fc892ac3466895081436e67379d2f20d2', 'g33v6_left_23': '9ff996e5c333981f26792c9839cded7f36fc2350d73cb6864836824d3b6597d1', 'g33v6_left_24': 'f14e17693fc19945e6d0997b95579da09cc0de5c6b9e4c589a49cd9575e874ae', 'g33v6_left_25': 'c2e9ec83c056a550be677a326836fc21c07272bafa859fe87c02640ea35b4771', 'g33v6_left_26': 'ee4b4872bcda7aae38a8f43fb5f459ceb11dc72f28004e54b13c29e0e6973a3f', 'g33v6_left_27': '787f57b4c0c8b3ea52eb6b5e3fcbff0f6924a406ce25b503ab612ead4bec00d8', 'g33v6_left_28': 'f680b130018af209bf5220f6a09806de312f8c9ccf40ce42d57453590ecb8ef0', 'g33v6_left_29': 'ef750d29c0523e9c654c2c739fc15d696c061c935a47f42c0203158c591132da', 'g33v6_left_30': '1f3138c35ff073849160ccecf7704cebe2c3707eb327103a6262881ae7aa5dcf', 'g33v6_left_31': '3c524f2057ffe7a7e916178c21accac90b37902f22a94afca9bd7b9ca8e8e907', 'g33v6_left_32': '904367a9b64c8c847f11c2e6f5e8574afe91d5f291f15b0027d6e214b9de7364', 'g33v6_left_33': '934ead37ed05c7bde5b8a17ae6b69cc98188526b2a941d2d656461dcc795849c', 'g33v6_left_34': 'c6405daade6ab895563d56cd6786939f89b82fff2bef82ddae1c1d59290fbc6b', 'g33v6_left_35': '0c0754924fd436744627e76664aa3e6e1001a5f55e3f60d7b519fc11936c45e3', 'g33v6_left_36': '7709246968d9142dc23e6f3ac34e91dd0d1396c8273e90cbec13a6b2d0ca1af5', 'g33v6_left_37': '99d170d971d11936e180310e5b46300022128f7ce3d8ba795c2333da3aec43d4', 'g33v6_left_38': 'ed8f43bdcab1ca2f01c37a2b42caa416579a6849a6b6843f13dae0d3028e7144'}[key]
assert sha((p/c['file']).read_bytes())==c['sha256']
assert c['subgoals'] in (0,2,4) and (p/c['file']).stat().st_size<=524288
parents=[a for a in json.loads((p/'PARENTS.json').read_text()) if a['path'] in c['inputs']];assert c['inputs']==[a['path'] for a in parents] and len(parents)=={'g33v6_left_01': 8, 'g33v6_left_02': 8, 'g33v6_left_03': 9, 'g33v6_left_04': 9, 'g33v6_left_05': 9, 'g33v6_left_06': 9, 'g33v6_left_07': 10, 'g33v6_left_08': 10, 'g33v6_left_09': 10, 'g33v6_left_10': 10, 'g33v6_left_11': 10, 'g33v6_left_12': 10, 'g33v6_left_13': 10, 'g33v6_left_14': 10, 'g33v6_left_15': 11, 'g33v6_left_16': 11, 'g33v6_left_17': 11, 'g33v6_left_18': 11, 'g33v6_left_19': 11, 'g33v6_left_20': 11, 'g33v6_left_21': 11, 'g33v6_left_22': 11, 'g33v6_left_23': 11, 'g33v6_left_24': 11, 'g33v6_left_25': 11, 'g33v6_left_26': 11, 'g33v6_left_27': 11, 'g33v6_left_28': 11, 'g33v6_left_29': 11, 'g33v6_left_30': 11, 'g33v6_left_31': 12, 'g33v6_left_32': 12, 'g33v6_left_33': 12, 'g33v6_left_34': 12, 'g33v6_left_35': 12, 'g33v6_left_36': 12, 'g33v6_left_37': 12, 'g33v6_left_38': 12}[key]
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
