#!/usr/bin/env bash
# Exact exclusive H4.H4 child3 source-only provider partition. Never submit to upstream.
set -euo pipefail
umask 077
exec /usr/bin/env -i PATH=/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin LANG=C.UTF-8 LC_ALL=C.UTF-8 HOME=/tmp /bin/bash -s -- "$@" <<'Q7_HF_CLEAN_ENV'
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1 GIT_HTTP_LOW_SPEED_LIMIT=1024 GIT_HTTP_LOW_SPEED_TIME=90
export PATH="$HOME/.elan/bin:$PATH"
[[ $# = 5 ]] || { echo 'usage: --plan|--verify-only|--run SOURCE_REF_OR_LOCAL_PKG CLAIMS_FILE CLAIMS_SHA SHARD'; exit 64; }
mode="$1"; src="$2"; claim="$(realpath "$3")"; expected="$4"; shard="$5"
case "$mode" in --plan|--verify-only|--run) ;; *) exit 64;; esac
[[ "$expected" == '37922c843df02a120bf1bc615b62a9923ffb7c2330bf99076d3354b3f1163110' ]] || exit 64
printf '%s  %s\n' "$expected" "$claim" | sha256sum -c -
work=$(mktemp -d /tmp/q7-tripb-h4h4-hf.XXXXXXXX)
export HOME="$work/home";mkdir -p "$HOME";export PATH="$HOME/.elan/bin:$PATH"
pkg="$work/pkg";run="$work/run";mkdir -p "$pkg" "$run"
echo "Q7_B_WORK $work"
python3 -I - "$mode" "$src" "$claim" "$shard" "$pkg" <<'PYTHON'
import json,pathlib,hashlib,sys,re,subprocess,concurrent.futures
mode,src,claim,shard,pkg=sys.argv[1:];p=pathlib.Path(pkg);c=json.loads(pathlib.Path(claim).read_text());sha=lambda b:hashlib.sha256(b).hexdigest()
assert c['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519' and c['lean']=='4.33.1'
assert c['provider_counts']=={'already_hf_exact':264,'hf_exact':138,'github_exact':160,'deferred':1} and len(c['hf_groups'])==35 and shard == 'hf_b_h4h4h3_02'
hf=sum(c['hf_groups'].values(),[]);gh=sum(c['github_groups'].values(),[]);final=c['final_deferred'];prev=sum(c['previous_hf_groups'].values(),[])
assert len(prev)==264 and len(hf)==138 and len(gh)==160 and len(final)==1 and len(set(prev+hf+gh+final))==563
keys=c['hf_groups'][shard];assert 1<=len(keys)<=4 and set(keys)<=set(hf)
if mode=='--run':
 assert re.fullmatch('[0-9a-f]{40}',src)
 base='https://raw.githubusercontent.com/patriciomvera/snake_box/'+src+'/checkpoints/q7-tripleb-delivery/whole-h4h4/refined20k-offline/pkg/'
def fetch(rel,h):
 f=p/rel;f.parent.mkdir(parents=True,exist_ok=True)
 if mode=='--run':subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',base+rel,'-o',str(f)],check=True)
 else:f.write_bytes((pathlib.Path(src)/rel).read_bytes())
 b=f.read_bytes();assert sha(b)==h,(rel,h,sha(b));return b
sums=fetch('SHA256SUMS.offline',c['package_manifest_sha256'])
pins={f.strip():h for h,f in (l.split(None,1)for l in sums.decode().splitlines())}
assert pins['SOURCE-PROVENANCE.json']==c['source_provenance_sha256'] and pins['cases.json']==c['cases_sha']
pr=json.loads(fetch('SOURCE-PROVENANCE.json',pins['SOURCE-PROVENANCE.json']));cases=json.loads(fetch('cases.json',pins['cases.json']))
assert pr['checker']==c['checker'] and pr['root']==c['root'] and pr['source_route_ref']==c['source_route_ref'] and pr['cases_sha']==c['cases_sha'] and pr['prior']==c['prior'] and len(pr['prior'])==0
assert len(cases)==563 and set(cases)==set(prev+hf+gh+final) and not {x['target']for x in cases.values()}&set(pr['prior'])
assert c['previous_hf_targets']=={k:cases[k]['target']for k in prev}
assert all(any(cases[k]['target']==c['root']+'.R1.H'+str(i) or cases[k]['target'].startswith(c['root']+'.R1.H'+str(i)+'.') for i in (1,2))for k in prev)
assert c['hf_targets']=={k:cases[k]['target']for k in hf} and c['github_targets']=={k:cases[k]['target']for k in gh} and c['deferred_target']==cases[final[0]]['target']
assert all(any(cases[k]['target']==c['root']+'.R1.H'+str(i) or cases[k]['target'].startswith(c['root']+'.R1.H'+str(i)+'.') for i in (3,)) for k in hf)
assert all(any(cases[k]['target']==c['root']+'.R1.H'+str(i) or cases[k]['target'].startswith(c['root']+'.R1.H'+str(i)+'.') for i in (4,)) for k in gh)
assert cases[final[0]]['target']==c['root']
tools={'check-leaves.sh','validate.py','fetch-inputs.py','pins.py','oma-main.txt','oma-objects.txt'}
needed=tools|{f for key in keys for f in [cases[key]['file'],*cases[key]['inputs']]}
for f in needed:assert f in pins and not pathlib.PurePosixPath(f).is_absolute() and '..'not in pathlib.PurePosixPath(f).parts
with concurrent.futures.ThreadPoolExecutor(4)as ex:list(ex.map(lambda f:fetch(f,pins[f]),sorted(needed)))
for key in keys:
 x=cases[key];assert x['sha256']==pins[x['file']]
 assert x['file']==('reductions/'+x['target']+'.R1.lean' if x['subgoals']else 'proofs/'+x['target']+'.lean')
 assert len((p/x['file']).read_bytes())<=524288 and len(x['inputs'])==len(set(x['inputs']))
 line='Q7_LINEAGE '+key+' '+x['sha256']+' '+' '.join(pins[f]for f in x['inputs'])
 assert line in pr['stage_log'];print(line,flush=True)
# Keep full immutable cases map for validate.py; check-leaves.sh verifies selected data + exact full provenance.
files={f:pins[f]for f in needed|{'cases.json','SOURCE-PROVENANCE.json'}}
(p/'SHA256SUMS').write_text(''.join(h+'  '+f+'\n'for f,h in sorted(files.items())))
(p.parent/'keys').write_text(''.join(k+'\n'for k in keys))
print('Q7_EXACT_STAGE',shard,len(keys),'HF exclusive exact ordered source bytes',flush=True)
PYTHON
if [[ "$mode" != --run ]]; then [[ "$work" == /tmp/q7-tripb-h4h4-hf.* ]] || exit 69; rm -rf -- "$work"; exit 0; fi
mapfile -t keys < "$work/keys"; [[ "${#keys[@]}" -gt 0 && "${#keys[@]}" -le 4 ]]
(cd "$pkg" && sha256sum --quiet -c SHA256SUMS)
export VERIFY_ONLY=0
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
# GNU time is needed by the existing resource guard before any expensive warm/check.
if [[ ! -x /usr/bin/time ]]; then
  if [[ $(id -u) == 0 ]]; then apt-get update -qq && apt-get install -y -qq time;
  else sudo -n apt-get update -qq && sudo -n apt-get install -y -qq time; fi
fi
test -x /usr/bin/time
/usr/bin/time --version | head -n 1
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

timeout --kill-after=30s 12m bash "$pkg/check-leaves.sh" probe "$run" >"$work/probe.log" 2>&1 || { tail -n 20 "$work/probe.log";exit 68; }
echo Q7_HF_PROBE_OK
timeout --kill-after=30s 20m bash "$pkg/check-leaves.sh" warm "$run" >"$work/warm.log" 2>&1 || { tail -n 30 "$work/warm.log";exit 68; }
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

test -d "$offline/.git" && test -z "$(git -C "$offline" status --porcelain)"
test "$(git -C "$offline" rev-parse HEAD)" = "$OMA_LINT_BASE"
cp -a "$offline" "$oma"
while read -r blob digest path; do
 test "$(git -C "$oma" rev-parse "$OMA_LINT_BASE:$path")" = "$blob"
 printf '%s  %s\n' "$digest" "$oma/$path" | sha256sum --quiet -c -
done < "$pkg/oma-objects.txt"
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
  echo "PUBLIC_VERDICT $1 $(gzip -n -c "$dest/verdict.json" | base64 -w0)"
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
  echo "Q7_B_BEGIN $key $(date -u)"
  set +e
  (one "$key") >"$out/$key.txt" 2>&1
  rc=$?
  set -e
  dest="$out/$key"
  python3 -I - "$key" "$dest" <<'PY'
import pathlib,sys,hashlib,base64,gzip
k,d=sys.argv[1],pathlib.Path(sys.argv[2])
for f in ['checked.sha256','verdict.json','check.log','lint.log','metrics.txt','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']:
 p=d/f
 if not p.exists():continue
 b=p.read_bytes();s=base64.b64encode(gzip.compress(b,mtime=0)).decode()
 print('Q7_B_HASH',k,f,len(b),hashlib.sha256(b).hexdigest(),flush=True)
 for i in range(0,len(s),3000):print('Q7_B_RECEIPT',k,f,1+i//3000,(len(s)+2999)//3000,s[i:i+3000],flush=True)
PY
  if [[ $rc == 0 ]] && (cd "$dest" && sha256sum --quiet -c checked.sha256); then
    echo "Q7_B_ACCEPTED $key"
  else
    echo "Q7_B_UNVERIFIED $key exit=$rc";tail -c 800 "$out/$key.txt";echo;result=1
  fi
done
exit "$result"

Q7_HF_CLEAN_ENV
