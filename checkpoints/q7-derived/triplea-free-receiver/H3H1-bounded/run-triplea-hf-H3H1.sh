#!/usr/bin/env bash
# TripleA exact public receiver. No SAT, upstream submission, credentials or paid resources.
set -euo pipefail
umask 077
exec /usr/bin/env -i PATH=/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin LANG=C.UTF-8 LC_ALL=C.UTF-8 HOME=/tmp /bin/bash -s -- "$@" <<'Q7_HF_CLEAN_ENV'
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:$PATH"
[[ $# = 4 ]] || { echo 'usage: --plan|--verify-only|--run PLAN_FILE SHA256 SHARD'; exit 64; }
mode="$1"; plan="$(realpath "$2")"; plan_sha="$3"; shard="$4"
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
[[ "$plan_sha" =~ ^[0-9a-f]{64}$ ]] && test -f "$plan"
printf '%s  %s\n' "$plan_sha" "$plan" | sha256sum -c -
work=''; pkg=''; run=''
if [[ "$mode" != --plan ]]; then
  work=$(mktemp -d /tmp/q7-tripa-hf32.XXXXXXXX)
  export HOME="$work/home"; mkdir -p "$HOME"; export PATH="$HOME/.elan/bin:$PATH"
  pkg="$work/pkg";run="$work/run";mkdir -p "$pkg" "$run"
  echo "Q7_A_WORK $work"
fi
python3 -I - "$plan" "$plan_sha" "$mode" "$shard" "$pkg" <<'PY'
import hashlib,json,pathlib,sys,subprocess,re,concurrent.futures
plan=pathlib.Path(sys.argv[1]);expected=sys.argv[2];mode=sys.argv[3];shard=sys.argv[4];pkg=pathlib.Path(sys.argv[5]) if sys.argv[5] else None
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
data=plan.read_bytes();assert sha(data)==expected=='1ec6f677321849aa82aa13bb6805cb410c05040bff44fdb059ee64bed3648f0a'
p=json.loads(data);assert p['schema']=='q7-triplea-H3H1-bounded-hf15-v1' and p['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert p['lean']=='leanprover/lean4:v4.33.1' and p['fc']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert p['source_ref']=='407ba737bc10b478d1bd1271ab196539ac1f037d' and p['manifest_ref']=='407ba737bc10b478d1bd1271ab196539ac1f037d'
C=p['cases'];G=p['shards'];P=p['pins'];flat=sum(G.values(),[]);assert G=={'packed_00': ['repair_0131_00_00', 'repair_0131_01_00', 'repair_0131_02_00', 'repair_0131_03_00'], 'packed_01': ['repair_0131_04_00', 'repair_0131_05_00', 'repair_0131_06_00', 'repair_0133_00_00'], 'packed_02': ['repair_0133_01_00', 'repair_0133_02_00', 'repair_0133_03_00', 'repair_0133_04_00'], 'packed_03': ['repair_0133_05_00', 'repair_0133_06_00', 'repair_0140_00_00', 'repair_0140_01_00'], 'packed_04': ['repair_0140_02_00', 'repair_0140_03_00', 'repair_0140_04_00', 'repair_0140_05_00'], 'packed_05': ['repair_0140_06_00', 'repair_0140_07_00', 'repair_0140_08_00', 'repair_0141_00_00'], 'packed_06': ['repair_0141_01_00', 'repair_0141_02_00', 'repair_0141_03_00', 'repair_0141_04_00'], 'packed_07': ['repair_0141_05_00', 'repair_0141_06_00', 'repair_0145_00_00', 'repair_0145_01_00'], 'packed_08': ['repair_0145_02_00', 'repair_0145_03_00', 'repair_0145_04_00', 'repair_0145_05_00'], 'packed_09': ['repair_0145_06_00', 'repair_0145_07_00', 'repair_0145_08_00', 'repair_0156_00_00'], 'packed_10': ['repair_0156_01_00', 'repair_0156_02_00', 'repair_0156_03_00', 'repair_0156_04_00'], 'packed_11': ['repair_0156_05_00', 'repair_0156_06_00', 'repair_0156_07_00', 'repair_0156_08_00'], 'packed_12': ['repair_0156_09_00', 'repair_0156_10_00', 'repair_0156_11_00', 'repair_0156_12_00'], 'packed_13': ['repair_0156_13_00', 'repair_0156_14_00', 'repair_0156_15_00', 'repair_0156_16_00'], 'packed_14': ['repair_0150_00_00', 'repair_0150_01_00', 'repair_0150_02_00', 'repair_0150_03_00']} and shard in G and len(flat)==len(set(flat))==len(C)==60 and set(flat)==set(C)
assert set(p['original_groups'])=={'tripa_0131','tripa_0133','tripa_0140','tripa_0141','tripa_0145','tripa_0150','tripa_0156'}
assert sum(c['subgoals']>0 for c in C.values())==26 and sum(c['subgoals']==0 for c in C.values())==34
assert len({c['target']for c in C.values()})==60
byfile={c['file']:c for c in C.values()}
for key,c in C.items():
 assert re.fullmatch(r'repair_\d{4}_\d{2}_\d{2}',key) and c['group'] in p['original_groups'] and key in p['original_groups'][c['group']]
 t=c['target'];assert t.startswith(p['root']+'.R1.H3.R1.H1') and c['subgoals'] in [0,2,3]
 f=c['file']; assert f==('reductions/'+t+'.R1.lean' if c['subgoals'] else 'proofs/'+t+'.lean')
 assert c['sha256']==P[f]['sha256'] and P[f]['bytes']<=524288
 assert P[f]['ref']==(p['offer_ref'] if c['group']=='tripa_0150' else p['source_ref']) and P[f]['path']==('checkpoints/juanito-c5-c7/c7/tripleA/collective_cert_0150/'+f if c['group']=='tripa_0150' else 'checkpoints/q7-derived/triplea-free-receiver/H3H1-bounded/sole'+c['group'].split('_')[1]+'-bounded/'+f)
 assert c['subgoals']>0 or 0<c['live_steps']<=23562
 assert c['inputs'] and len(c['inputs'])==len(set(c['inputs'])) and pathlib.Path(c['inputs'][-1]).stem==t.rsplit('.H',1)[0]
 for f0 in c['inputs']:
  assert f0 in P and f0.startswith('reductions/')
  if f0 in byfile:assert byfile[f0]['subgoals']>0 and byfile[f0]['group']==c['group']
 for i,f0 in enumerate(c['inputs'][1:]):
  assert pathlib.Path(f0).stem.removesuffix('.R1').rsplit('.H',1)[0]==pathlib.Path(c['inputs'][i]).stem
for f,x in P.items():
 assert not pathlib.PurePosixPath(f).is_absolute() and '..' not in pathlib.PurePosixPath(f).parts
 assert re.fullmatch('[0-9a-f]{40}',x['ref']) and re.fullmatch('[0-9a-f]{64}',x['sha256']) and x['bytes']>0
 assert not pathlib.PurePosixPath(x['path']).is_absolute() and '..' not in pathlib.PurePosixPath(x['path']).parts
 if f in byfile:assert x['ref'] in [p['source_ref'],p['offer_ref']] and re.fullmatch('[0-9a-f]{40}',x['git_blob'])
 elif '/' in f:
  assert (x['ref']=='88c9901f4f13422d8c7757fcabe3c54d4f8aae8e' and x['path']=='checkpoints/juanito-c5-c7/c7/tripleA/pending_unverified_v1/'+f) or (x['ref']=='ce3ff5203e434a367434d454fb5754b40052d649' and x['path'].startswith('checkpoints/q7-derived/triplea-free-receiver/h4-heavy/source/') and x['path'].endswith('/'+f) and re.fullmatch('[0-9a-f]{40}',x['git_blob']))
 else:assert x['ref']=='1bad48cf51f521b85ebc401a9e80a0de29611089' and x['path']=='checkpoints/q7-terminal/'+f
keys=G[shard]
for g,ks in p['original_groups'].items():
 assert set(ks)=={k for k in flat if C[k]['group']==g}
assert sorted(map(len,G.values()))==[4]*15
for i,key in enumerate(keys):
 for f0 in C[key]['inputs']:
  if f0 in byfile:
   ancestor=next(k for k,v in C.items()if v['file']==f0);assert ancestor in flat and flat.index(ancestor)<flat.index(key)
   if ancestor in keys:assert ancestor in keys[:i]
if mode=='--plan':
 for key in keys:print('Q7_A_PLAN',shard,key,C[key]['sha256'],len(C[key]['inputs']),C[key]['target'])
 print('Q7_A_PLAN_TOTAL',len(C),len(G),len(keys));sys.exit(0)
def fetch(f):
 x=P[f];dest=pkg/f;dest.parent.mkdir(parents=True,exist_ok=True)
 url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+x['ref']+'/'+x['path']
 subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',url,'-o',str(dest)],check=True)
 b=dest.read_bytes();assert sha(b)==x['sha256'] and len(b)==x['bytes'],f
 if 'git_blob' in x:assert blob(b)==x['git_blob'],f
 return f,b
claims_url='https://raw.githubusercontent.com/patriciomvera/snake_box/'+p['claims_ref']+'/'+p['claims_path']
claims_file=pkg/'source-claims.json';subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',claims_url,'-o',str(claims_file)],check=True)
cb=claims_file.read_bytes();assert sha(cb)==p['claims_sha256'];claims=json.loads(cb)
reserved={x['target'] if isinstance(x,dict) else x for x in claims['local_active_or_reserved']};assert reserved==set(p['excluded_reserved']) and set(claims['accepted'])==set(p['excluded_accepted'])
assert not {p['cases'][p['original_groups'][g][0]]['target'] for g in p['original_groups']} &(reserved|set(claims['accepted']))
mf=pkg/'release-manifest.json';subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL','https://raw.githubusercontent.com/patriciomvera/snake_box/'+p['offer_ref']+'/'+p['release_manifest_path'],'-o',str(mf)],check=True);assert sha(mf.read_bytes())==p['release_manifest_sha256'];m=json.loads(mf.read_bytes());assert m['status']=='AVAILABLE_FOR_KAI' and m['checker_pin']==p['checker']
x=next(z for z in m['packages']if z['leaf_id']=='tripa_0150');ks=p['original_groups']['tripa_0150'];assert C[ks[0]]['target']==x['parent_target'];assert [(P[C[k]['file']]['path'],C[k]['sha256'])for k in ks]==[(z['path'],z['sha256'])for z in [x['reduction'],*x['proofs']]]
tools={'check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt'}
assert tools<=set(P)
needed=tools|{f for key in keys for f in [C[key]['file'],*C[key]['inputs']]}
with concurrent.futures.ThreadPoolExecutor(4) as pool:items=dict(pool.map(fetch,sorted(needed)))
for key in keys:
 c=C[key];t=c['target'];parent,h=t.rsplit('.H',1);body=items[c['file']]
 assert (f'import OMAReductions.R_{parent.replace(".","_")}\n').encode() in body
 target=f'OMA.R_{parent.replace(".","_")}.H{h}'.encode()
 if c['subgoals']:
  assert re.search((r'theorem\s+main\s*:\s*'+''.join(r'H'+str(i)+r'\s*→\s*' for i in range(1,c['subgoals']+1))).encode()+re.escape(target)+rb'\s*:=',body)
  assert len(re.findall(rb'^def H[1-4] : Prop :=',body,re.M))==c['subgoals']
 else:assert re.search(rb'theorem\s+OMA\.solution\s*:\s*'+re.escape(target)+rb'\s*:=',body)
 for i,f in enumerate(c['inputs']):
  if i:assert ('import OMAReductions.R_'+pathlib.Path(c['inputs'][i-1]).stem.replace('.','_')+'\n').encode() in items[f],(key,f)
 print('Q7_A_LINEAGE',key,c['sha256'],*(P[f]['sha256']for f in c['inputs']),flush=True)
(pkg/'cases.json').write_text(json.dumps({k:C[k]for k in keys},indent=2)+'\n')
hashes={f:P[f]['sha256']for f in needed};hashes['cases.json']=sha((pkg/'cases.json').read_bytes());hashes['source-claims.json']=p['claims_sha256'];hashes['release-manifest.json']=p['release_manifest_sha256']
(pkg/'SHA256SUMS').write_text(''.join(h+'  '+f+'\n'for f,h in sorted(hashes.items())))
(pkg.parent/'keys').write_text(''.join(k+'\n'for k in keys))
print('Q7_A_EXACT_STAGE',shard,len(keys),len(needed),'pinned files',flush=True)
PY
if [[ "$mode" == --plan ]]; then exit 0; fi
mapfile -t keys < "$work/keys"
[[ "${#keys[@]}" -gt 0 ]]
if [[ "$mode" == --verify-only ]]; then export VERIFY_ONLY=1; else export VERIFY_ONLY=0; fi
(cd "$pkg" && sha256sum --quiet -c SHA256SUMS)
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
if [[ ${VERIFY_ONLY:-0} == 1 ]]; then echo Q7_HF_OFFLINE_DRY_OK; exit 0; fi
# Actual isolated HF CPU-upgrade container memory and local filesystem gate. No paid dispatch here.
cgroup=$(awk -F: '$1=="0"{print $3}' /proc/self/cgroup)
cgdir="/sys/fs/cgroup${cgroup%/}"
[[ -r "$cgdir/memory.max" && -r "$cgdir/memory.current" ]] || { echo 'Q7_HF_GATE_FAIL missing cgroup-v2 memory controls'; exit 69; }
cap=$(cat "$cgdir/memory.max"); current=$(cat "$cgdir/memory.current")
[[ "$cap" =~ ^[0-9]+$ && "$cap" -ge 30064771072 && "$cap" -le 38654705664 && "$current" -lt 4294967296 ]] || { echo "Q7_HF_GATE_FAIL memory cap/current $cap/$current"; exit 69; }
export Q7_CGROUP_DIR="$cgdir" Q7_MEMORY_GUARD=27917287424
read -r dev fstype < <(findmnt -n -T "$work" -o SOURCE,FSTYPE)
[[ "$fstype" =~ ^(ext4|xfs|btrfs|overlay)$ ]] || { echo "Q7_HF_GATE_FAIL nonlocal FUSE/tmpfs/network filesystem $dev $fstype";exit 69; }
if [[ "$fstype" != overlay && "$dev" != /dev/* ]];then echo "Q7_HF_GATE_FAIL unexpected backing source $dev";exit 69;fi
avail=$(df -B1 --output=avail "$work"|tail -n1|tr -d ' ')
[[ "$avail" -ge 21474836480 ]] || { echo "Q7_HF_GATE_FAIL free native container space $avail";exit 69; }
echo "Q7_HF_NATIVE_HOST host=$(hostname) fs=$dev:$fstype cap=$cap current=$current guard=$Q7_MEMORY_GUARD disk_free=$avail"
findmnt -n -T "$work" -o SOURCE,FSTYPE,TARGET
for c in git curl python3 tar gzip; do command -v "$c" >/dev/null || { echo "Missing required $c"; exit 69; }; done
if ! command -v gh >/dev/null; then
  if [[ $(id -u) == 0 ]]; then apt-get update -qq && apt-get install -y -qq gh;
  else sudo -n apt-get update -qq && sudo -n apt-get install -y -qq gh; fi
fi
if ! command -v elan >/dev/null; then
  curl -q --proto '=https' -fsSL --retry 3 https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$work/elan.tar.gz"
  tar -xzf "$work/elan.tar.gz" -C "$work" elan-init
  "$work/elan-init" -y --no-modify-path --default-toolchain none
fi
elan toolchain install "$ELAN_TOOLCHAIN"

lean --version

bash "$pkg/check-leaves.sh" probe "$run" >"$work/probe.log" 2>&1 || { tail -n 20 "$work/probe.log";exit 68; }
echo Q7_HF_PROBE_OK
bash "$pkg/check-leaves.sh" warm "$run" >"$work/warm.log" 2>&1 || { tail -n 30 "$work/warm.log";exit 68; }
echo Q7_HF_WARM_OK

# Verify pinned warm source checkout and native Mathlib cache before exact unchanged checker.
[[ "$(git -C "$run/FC" rev-parse HEAD)" == 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]] || exit 69
read -r fcdev fcfs < <(findmnt -n -T "$run/FC" -o SOURCE,FSTYPE)
[[ "$fcdev" == "$dev" && "$fcfs" == "$fstype" ]] || { echo 'Q7_NATIVE_GATE_FAIL FC cache mount mismatch';exit 69; }
current=$(cat "$cgdir/memory.current")
[[ "$current" -lt 25769803776 ]] || { echo "Q7_HF_GATE_FAIL post-warm memory.current $current";exit 69; }
timeout 45s python3 -I - "$run/FC" <<'PYHEALTH'
import os,subprocess,sys,pathlib,json,hashlib,time
fc=pathlib.Path(sys.argv[1]);manifest=json.loads((fc/'lake-manifest.json').read_text());rev=next(p['rev'] for p in manifest['packages'] if p['name']=='mathlib');ml=fc/'.lake/packages/mathlib';actual=subprocess.check_output(['git','-C',str(ml),'rev-parse','HEAD'],text=True).strip();assert actual==rev,(actual,rev);cache=ml/'.lake/build/lib/lean';assert (cache/'Mathlib.olean').is_file();paths=sorted(cache.rglob('*.olean'),key=lambda p:(-p.stat().st_size,str(p)));started=time.monotonic();h=hashlib.sha256();total=0;count=0
for p in paths:
 with p.open('rb') as f:
  os.posix_fadvise(f.fileno(),0,0,os.POSIX_FADV_DONTNEED)
  while True:
   b=f.read(1024*1024)
   if not b:break
   h.update(b);total+=len(b)
 count+=1
 if total>=64*1024*1024:break
elapsed=time.monotonic()-started;assert total>=64*1024*1024 and elapsed<30 and (total/1024**2)/elapsed>=8,(total,elapsed);print('Q7_NATIVE_CACHE_HEALTH',json.dumps({'mathlib_rev':actual,'bytes':total,'files':count,'elapsed_sec':elapsed,'mib_per_sec':total/1024**2/elapsed,'sample_sha256':h.hexdigest()}),flush=True)
PYHEALTH

# Runtime-only documented Lean CLI thread control; no checker or candidate changes.
stock="$(realpath "$(lean --print-prefix)")"; test "$("$stock/bin/lean" --githash)" = 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
printf '%s  %s\n' e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550 "$stock/bin/lean" | sha256sum -c -
printf '%s  %s\n' 60330ab6f07dce20f3fa9ebb08e8b984ea9549eac172afeb15d9d2227060e2b3 "$stock/bin/lake" | sha256sum -c -
overlay="$work/stock-j1-toolchain";mkdir "$overlay" "$overlay/bin"
for x in "$stock"/*;do [ "${x##*/}" = bin ] || ln -s "$x" "$overlay/";done
for x in "$stock"/bin/*;do case "${x##*/}" in lean) ;;lake) cp -p "$x" "$overlay/bin/lake";;*) ln -s "$x" "$overlay/bin/";;esac;done
cmp "$stock/bin/lake" "$overlay/bin/lake"
export Q7_REAL_LEAN="$stock/bin/lean" Q7_THREAD_LOG="$work/thread-invocations.log"
cat > "$overlay/bin/lean" <<'Q7THREAD'
#!/usr/bin/env bash
set -euo pipefail
for a in "$@";do case "$a" in -j|--threads|-j*|--threads=*) echo "unexpected competing lean thread setting: $a" >&2;exit 64;;esac;done
printf 'Q7_STOCK_LEAN -j1' >> "$Q7_THREAD_LOG"
printf ' %q' "$@" >> "$Q7_THREAD_LOG";printf '\n' >> "$Q7_THREAD_LOG"
exec "$Q7_REAL_LEAN" -j1 "$@"
Q7THREAD
chmod755() { chmod 755 "$1"; }
chmod755 "$overlay/bin/lean"
export LAKE_OVERRIDE_LEAN=true LEAN_SYSROOT="$overlay" LEAN_NUM_THREADS=1 PATH="$overlay/bin:$PATH"
test "$(lean --githash)" = 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
mkdir "$work/thread-dry"
(
 cd "$work/thread-dry"
 printf 'name = "ThreadDry"\ndefaultTargets = ["ThreadDry"]\n[[lean_lib]]\nname = "ThreadDry"\n' > lakefile.toml
 printf 'theorem exactUnit : True := by trivial\n' > ThreadDry.lean
 printf 'leanprover/lean4:v4.33.1\n' > lean-toolchain
 lake build ThreadDry
 test "$(lake env sh -c 'command -v lean')" = "$overlay/bin/lean"
 lake env lean ThreadDry.lean
 grep -q 'Q7_STOCK_LEAN -j1 .*ThreadDry.lean .*\.olean' "$Q7_THREAD_LOG"
 grep -q '^Q7_STOCK_LEAN -j1 ThreadDry.lean$' "$Q7_THREAD_LOG"
 printf '#eval IO.sleep 4000\n' > SleepOnly.lean
 for variant in env-only fixed;do
  if [[ $variant = env-only ]];then "$stock/bin/lean" SleepOnly.lean >/dev/null 2>&1 & else lean SleepOnly.lean >/dev/null 2>&1 & fi
  pid=$!;sleep 1;threads=$(awk '/^Threads:/ {print $2}' "/proc/$pid/status");affinity=$(awk '/^Cpus_allowed_list:/ {print $2}' "/proc/$pid/status")
  echo "Q7_THREAD_MEASURE $variant threads=$threads affinity=$affinity"
  if [[ $variant = fixed ]];then test "$threads" -le 5;fi
  wait "$pid"
 done
)
echo Q7_THREAD_DRY_PASS
(cd "$run/FC" && test "$(lake env sh -c 'command -v lean')" = "$overlay/bin/lean")
echo "Q7_THREAD_FC_PATH_VERIFIED $overlay/bin/lean exact stock -j1"
# The disposable toy is not a proof submission; original unchanged checker below still performs all required checks.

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

out="$work/results"; mkdir "$out";oma="$out/oma";mode=check
export OMA_FC="$run/FC" OMA_LINT_BASE="$(cat "$pkg/oma-main.txt")" GIT_TERMINAL_PROMPT=0
unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY
unset MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM

# Use the exact already-reconstructed offline sparse Git checkout and transport only.
test -d "$offline/.git" && test -z "$(git -C "$offline" status --porcelain)"
test "$(git -C "$offline" rev-parse HEAD)" = "$OMA_LINT_BASE"
cp -a "$offline" "$oma"
while read -r blob digest path; do
 test "$(git -C "$oma" rev-parse "$OMA_LINT_BASE:$path")" = "$blob"
 printf '%s  %s\n' "$digest" "$oma/$path" | sha256sum --quiet -c -
done < "$pkg/oma-objects.txt"
echo 'Q7_HF_OFFLINE_OMA_OBJECTS 15 and184 metadata verified, no upstream network transport'
source_tree=$oma
cd "$out"

one() {
  set -euo pipefail
  dest="$out/$1"
  mkdir "$dest"
  cp -a "$source_tree" "$dest/oma"
  cd "$dest/oma"
  python3 -B "$pkg/validate.py" "$PWD" "$dest/tests" "$1" 2>&1 | tee "$dest/lint.log"
  if [[ $mode == lint ]]; then exit 0; fi
  candidate=$(cat "$dest/tests/candidate")
  id=$(cat "$dest/tests/identifier")
  cmp "$candidate" "$pkg/$candidate"
  if [[ -e .oma/verdict.json ]];then echo 'Unexpected stale verdict';exit 6;fi
  rc=0
  # Watch the dedicated container's actual cgroup usage at26GiB. No per-process address-space limit.
  # If the guard trips, terminate only this exact check process subtree and still emit raw evidence.
  python3 -I - "$dest" "$id" <<'PYGUARD' 2>&1 | tee "$dest/check.log" || rc=$?
import os,pathlib,resource,signal,subprocess,sys,time,json
p=pathlib.Path(sys.argv[1]);target=sys.argv[2];cg=pathlib.Path(os.environ['Q7_CGROUP_DIR']);mem=cg/'memory.current';cap=int(os.environ['Q7_MEMORY_GUARD']);initial=int(mem.read_text());assert initial<cap;peak=initial;start=time.monotonic();tripped=False
# Actual inherited resource limits are logged, not tightened. Container cap remains independent safety backstop.
def cgread(name):
 q=cg/name
 return q.read_text().strip() if q.exists() else None
def limits():
 out={}
 for label in ('RLIMIT_AS','RLIMIT_NPROC','RLIMIT_STACK','RLIMIT_NOFILE','RLIMIT_MEMLOCK'):
  k=getattr(resource,label,None)
  if k is not None:out[label]=resource.getrlimit(k)
 return out
baseline={'limits':limits(),'pids_max':cgread('pids.max'),'pids_current':cgread('pids.current'),'pids_events':cgread('pids.events'),'memory_events':cgread('memory.events'),'cpu_max':cgread('cpu.max'),'memory_max':cgread('memory.max'),'memory_current':initial}
print('Q7_HF_RESOURCE_BASELINE',json.dumps(baseline),flush=True)
proc=subprocess.Popen(['/usr/bin/time','-v','-o',str(p/'metrics.txt'),'bash','tools/oma.sh','check',target],start_new_session=True)
def proc_tree():
 rows={}
 for d in pathlib.Path('/proc').iterdir():
  if not d.name.isdigit():continue
  try:
   status=(d/'status').read_text().splitlines();vals={a.split(':',1)[0]:a.split(':',1)[1].strip()for a in status if ':' in a};pid=int(d.name);ppid=int(vals['PPid']);rows[pid]={'pid':pid,'ppid':ppid,'name':vals.get('Name',''),'threads':int(vals.get('Threads','0')),'rss_kib':int(vals.get('VmRSS','0').split()[0]),'vmsize_kib':int(vals.get('VmSize','0').split()[0])}
  except (FileNotFoundError,ProcessLookupError,PermissionError,KeyError,ValueError):continue
 keep={proc.pid};changed=True
 while changed:
  new={pid for pid,x in rows.items()if x['ppid']in keep};changed=bool(new-keep);keep.update(new)
 return [rows[i]for i in keep if i in rows]
def terminate_tree(sig):
 for x in reversed(proc_tree()):
  if x['pid']!=proc.pid:
   try:os.kill(x['pid'],sig)
   except ProcessLookupError:pass
 try:os.killpg(proc.pid,sig)
 except ProcessLookupError:pass
snapshots=[];next_sample=0
while proc.poll() is None:
 used=int(mem.read_text());peak=max(peak,used);elapsed=time.monotonic()-start
 if elapsed>=next_sample:
  rows=proc_tree();snap={'elapsed_sec':round(elapsed,3),'memory_current':used,'pids_current':cgread('pids.current'),'pids_events':cgread('pids.events'),'processes':sorted(rows,key=lambda x:max(x['rss_kib'],x['vmsize_kib']),reverse=True)[:5]};snapshots.append(snap);print('Q7_HF_TELEMETRY',json.dumps(snap),flush=True);next_sample+=30
 if used>=cap:
  tripped=True;terminate_tree(signal.SIGTERM)
  try:proc.wait(timeout=10)
  except subprocess.TimeoutExpired:terminate_tree(signal.SIGKILL);proc.wait()
  break
 time.sleep(.5)
rc=proc.wait();final={'pids_current':cgread('pids.current'),'pids_events':cgread('pids.events'),'memory_events':cgread('memory.events'),'memory_current':cgread('memory.current')};report={'initial_bytes':initial,'peak_cgroup_bytes':peak,'guard_bytes':cap,'guard_tripped':tripped,'wall_sec':time.monotonic()-start,'process_exit':rc,'baseline':baseline,'final':final,'telemetry_samples':len(snapshots)};(p/'memory-guard.json').write_text(json.dumps(report)+'\n');(p/'resource-telemetry.json').write_text(json.dumps(snapshots)+'\n');print('Q7_HF_MEMORY_REPORT',json.dumps(report),flush=True);sys.exit(137 if tripped else (rc if rc>=0 else 128-rc))
PYGUARD
  echo "Client exit $rc" | tee -a "$dest/check.log"
  if [[ -f .oma/verdict.json ]];then mv .oma/verdict.json "$dest/verdict.json";else return "$rc";fi
  cmp "$candidate" "$pkg/$candidate"
  echo "Q7_A_VERDICT_JSON $1 $(sha256sum "$dest/verdict.json" | cut -d " " -f1)"
  test "$rc" = 0
  python3 -I - "$dest/verdict.json" "$dest/tests/lint.json" <<'PYTHON'
import sys,json,re
v,t=[json.load(open(f)) for f in sys.argv[1:]]
print(v.get('verdict'),v.get('reason'),v.get('log','')[-500:])
if v.get('verdict')!='accepted' or not v['ok'] or any(v.get(k)!=t.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']):
    raise SystemExit(1)
report=v['log']
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',report)
if not m or 'OMA guard: ok' not in report or set(re.split(r',\s*',m[1].strip()))-{'propext','Classical.choice','Quot.sound'}:
    raise SystemExit('Unexpected audit')
PYTHON
  cd "$dest"
  sha256sum check.log lint.log verdict.json metrics.txt tests/{identifier,ancestors.json,lint.json,lineage.json} > checked.sha256
  echo "Verified $id"
}

result=0
for key in "${keys[@]}"; do
  clean_generated || exit 3
  echo "Q7_A_BEGIN $key $(date -u)"
  set +e
  (one "$key") >"$out/$key.txt" 2>&1
  rc=$?
  set -e
  dest="$out/$key"
  if [[ -d "$dest" ]];then cp "$Q7_THREAD_LOG" "$dest/thread-invocations.log";fi
  python3 -I - "$key" "$dest" <<'PY'
import pathlib,sys,hashlib,base64,gzip
k,d=sys.argv[1],pathlib.Path(sys.argv[2])
for f in ['checked.sha256','verdict.json','check.log','lint.log','metrics.txt','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json','memory-guard.json','resource-telemetry.json','thread-invocations.log']:
 p=d/f
 if not p.exists():continue
 b=p.read_bytes();s=base64.b64encode(gzip.compress(b,mtime=0)).decode()
 print('Q7_A_HASH',k,f,len(b),hashlib.sha256(b).hexdigest(),flush=True)
 for i in range(0,len(s),3000):print('Q7_A_RECEIPT',k,f,1+i//3000,(len(s)+2999)//3000,s[i:i+3000],flush=True)
PY
  if [[ $rc == 0 ]] && (cd "$dest" && sha256sum --quiet -c checked.sha256); then
    echo "Q7_A_ACCEPTED $key"
  else
    echo "Q7_A_UNVERIFIED $key exit=$rc";tail -c 800 "$out/$key.txt";echo;result=1
  fi
done
exit "$result"

Q7_HF_CLEAN_ENV
