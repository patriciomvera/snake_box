#!/usr/bin/env bash
# Verify distinct light G013/G014 genuine reductions; preserve all prior G033 setup failures.
set -euo pipefail
umask 077
[[ $# == 0 ]] || exit 64
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=65536 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
for x in python3 git sha256sum timeout lean lake taskset; do command -v "$x" >/dev/null || exit 2; done
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
# No touching existing checkout or old FC. Require realistic no-swap and at least 14 GiB available cgroup total.
python3 - <<'PY'
import pathlib
m={x.split(':')[0]:int(x.split()[1])*1024 for x in open('/proc/meminfo') if ':' in x and x.split()[1].isdigit()}
cg=next((x.strip().split(':',2)[2] for x in open('/proc/self/cgroup') if x.startswith('0::')),None)
assert cg is not None,'cgroup v2 required for resource evidence'
p=pathlib.Path('/sys/fs/cgroup')/cg.lstrip('/')
if not (p/'memory.max').is_file():p=pathlib.Path('/sys/fs/cgroup')
mx=(p/'memory.max').read_text().strip();cur=int((p/'memory.current').read_text());sw=(p/'memory.swap.max').read_text().strip()
assert (sw=='0' or m.get('SwapTotal',1)==0),'No guaranteed no-swap envelope; no candidate started'
if mx=='max':
 assert m.get('MemTotal',0)>=14*1024**3 and m.get('MemAvailable',0)>=12*1024**3,'Insufficient actual VM memory; no candidate started'
else:
 assert int(mx)>=14*1024**3 and int(mx)-cur>=12*1024**3,'Insufficient cgroup memory; no candidate started'
print('Q7_NATIVE_RESOURCE_ENVELOPE',str(p),mx,cur,sw,'swap_total',m.get('SwapTotal'),'mem_total',m.get('MemTotal'),'mem_available',m.get('MemAvailable'))
PY


W=/tmp/q7-g033-native.xxV7rm
[[ -d "$W/pkg" && -d "$W/FC/.lake" && -f "$W/runner-g008.log" && -d "$W/checkwork-g008/receipts" && ! -e "$W/checkwork-g013014" && ! -e "$W/runner-g013014.log" && ! -e "$W/native-run-g013014.sh" ]] || { echo 'Missing exact G008 stage or already attempted G013014'; exit 2; }
grep -Fx 'ALL_EXACT_ACTUAL_ACCEPTED 4' "$W/runner-g008.log" >/dev/null
curl --proto '=https' -fLsS --retry 3 --retry-delay 5 --retry-all-errors https://raw.githubusercontent.com/patriciomvera/snake_box/ba6deeddc544a34ac1e565c6436f981006a15b90/harvest-g008-native-receipts.sh -o "$W/harvest-g008-for-g013014.sh"
echo '5ee2bc964952f1004bbe7462e79f3efe974d640fa28e3faf1a7aa73153d2d632  '"$W/harvest-g008-for-g013014.sh" | sha256sum -c -
bash "$W/harvest-g008-for-g013014.sh" > "$W/verified-g008-for-g013014.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 4' "$W/verified-g008-for-g013014.log"
grep '^Q7_NATIVE_HARVEST_ACCEPTED ' "$W/verified-g008-for-g013014.log"
test "$(git -C "$W/pkg" rev-parse HEAD)" = c20c7d426dfc4ed1276e15438bab18a89226ebfb
test "$(git -C "$W/FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$W/FC/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
(cd "$W/pkg"; sha256sum --quiet -c SHA256SUMS)
echo '4fdbf599a96bdd2c0aba846e6e325edf8db86c10f3748c4c37ce1a4253ffa818  '"$W/pkg/verify-dormant-group-warm.sh" | sha256sum -c -
echo 'a8ba59a34702c9b09c66001905f926483532be54b6cb9bcb2223bc6cf0353a7d  '"$W/pkg/native-time.py" | sha256sum -c -
python3 - "$W/pkg" <<'PY'
import pathlib,json,hashlib,sys,shutil
p=pathlib.Path(sys.argv[1]);c=json.loads((p/'cases.json').read_text());groups=json.loads((p/'GROUPS.json').read_text())['groups'];gs=[groups['G013'],groups['G014']];expected={"R122111":"f5f3476a2bbeca1a4b865ffd3ccb42ece46a00c984f50953bd42fa810d451e85","R122112":"91b8b0f33a01a980bc13b3e2a78afca238569d91f60afe6cadac9bdb928fd08a","R122121":"ad7974d9a951471d2db8bd419167b8005cafc1867d39b167ee5e67352e2a54a3","R122122":"a7c3bb8de56fde4d1bf107c0cd430627e886ed4d3c8ab632e580ae75d7143e66","R122211":"1c0fc8bdf99a7493ff4477d1ecad20ac0b23d62cd3fe0d5e0e5bf6e1e5f2784a","R122212":"d34aea73ed49122e84138abdd5dc753545439127401ec55eb3a4ef1ccc54d807","R122221":"e9e730633672d66e269dedffa71fd2dde875a9f0bc69a944aee65fd19e000ce8","R122222":"76c74fbe7d1dcc86e795414bde5096df6666dee3c3fa650452ffd1df7b4b8653"}
assert [z['kind'] for z in gs]==['reduction','reduction'] and [z['rows'] for z in gs]==[600,200] and sum([z['keys'] for z in gs],[])==list(expected)
for k in expected:
 assert c[k]['sha']==expected[k] and c[k]['type']=='reduction' and len(c[k]['ancestors'])==15
 for rel,h in [[c[k]['file'],c[k]['sha']]]+c[k]['ancestors']:assert hashlib.sha256((p/rel).read_bytes()).hexdigest()==h
assert shutil.disk_usage('/tmp').free>=2*1024**3
print('EXACT_G013014_NATIVE',*expected,flush=True)
PY
python3 - "$W" <<'PY'
import os,pathlib,sys
w=os.path.realpath(sys.argv[1]);me={os.getpid(),os.getppid()}
for p in pathlib.Path('/proc').iterdir():
 if not p.name.isdigit() or int(p.name) in me:continue
 try:
  cwd=os.readlink(p/'cwd');cmd=(p/'cmdline').read_bytes().replace(b'\0',b' ').decode(errors='replace')
  assert not (cwd==w or cwd.startswith(w+'/') or w in cmd),f'Prior work still in use by PID {p.name}; stop'
 except (FileNotFoundError,PermissionError,ProcessLookupError):pass
PY
# Preserve exact generated source overlay in the isolated FC, restore only own generated lakefile stanza.
fc="$W/FC";statuses="$(git -C "$fc" status --porcelain)"
if [[ -n "$statuses" ]]; then
 if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$' | grep -q .; then echo 'Unexpected isolated FC changes; fail closed'; exit 2; fi
 mkdir "$W/generated-g008-preserved"
 git -C "$fc" diff -- lakefile.toml > "$W/generated-g008-preserved/lakefile.diff"
 if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]]; then
  python3 - "$fc" <<'PY'
import pathlib,subprocess,sys
p=pathlib.Path(sys.argv[1]);old=subprocess.check_output(['git','show','HEAD:lakefile.toml'],cwd=p)
assert (p/'lakefile.toml').read_bytes()==old+b'\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n'
PY
  cp "$fc/lakefile.toml" "$W/generated-g008-preserved/lakefile.toml";git -C "$fc" restore --source=HEAD -- lakefile.toml
 fi
 for d in OMAReductions OMAStatements; do [[ ! -d "$fc/$d" ]] || mv "$fc/$d" "$W/generated-g008-preserved/$d";done
fi
test -z "$(git -C "$fc" status --porcelain)"
# Exact two time transport substitutions; pinned native timer, unchanged official checker.
python3 - "$W/pkg" <<'PY'
import pathlib,sys
p=pathlib.Path(sys.argv[1]);src=p/'verify-dormant-group-warm.sh';new=p/'verify-dormant-group-warm-native-g013014.sh'
a=b"'/usr/bin/time','-v',";b=b"'python3',str(pkg/'native-time.py'),";orig=src.read_bytes();assert orig.count(a)==2 and b not in orig
patched=orig.replace(a,b);assert patched.replace(b,a)==orig
sel0="group=groups['groups'][shard]; keys=group['keys']; assert 1<=len(keys)<=8".encode();sel1="assert shard=='G013014'; first=groups['groups']['G013']; second=groups['groups']['G014']; assert first['kind']==second['kind']=='reduction'; group={'keys':first['keys']+second['keys'],'sourcePins':first['sourcePins']+second['sourcePins']}; keys=group['keys']; assert len(keys)==8".encode();assert patched.count(sel0)==1 and sel1 not in patched
pat0=b'[[ "$shard" =~ ^G[0-9]{3}$ ]]';pat1=b'[[ "$shard" == G013014 ]]';assert patched.count(pat0)==1
patched=patched.replace(sel0,sel1).replace(pat0,pat1)
assert patched.replace(sel1,sel0).replace(pat1,pat0).replace(b,a)==orig
with new.open('xb') as f:f.write(patched)
print('Q7_NATIVE_TRANSPORT_EXACT',new.name)
PY
cat > "$W/native-run-g013014.sh" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
W="$1"; export LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=65536
(cd "$W/FC"; lake build --no-build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox) > "$W/native-no-build-g013014.log" 2>&1 || { tail -c 12000 "$W/native-no-build-g013014.log"; exit 2; }
echo Q7_G013014_NATIVE_WARM_NO_BUILD_PASSED
bash "$W/pkg/verify-dormant-group-warm-native-g013014.sh" --dry /dev/null "$W/static-dry-g013014" G013014
bash "$W/pkg/verify-dormant-group-warm-native-g013014.sh" --check "$W/FC" "$W/checkwork-g013014" G013014
SH
# Native dedicated process session, conservative actual aggregate RSS/available-memory watchdog.
# Native VM physical memory or hard cgroup envelope is verified above; no-swap is required.
# This is not systemd-run. RSS, VM available and swap are independently monitored.
python3 - "$W" <<'PY'
import pathlib,os,sys,resource,subprocess,time,signal
w=pathlib.Path(sys.argv[1]); limit=0 # no artificial address-space limit; RSS and actual headroom monitored
grp_limit=12*1024**3; cap=3600; start=time.monotonic()
cg=next(x.strip().split(':',2)[2] for x in open('/proc/self/cgroup') if x.startswith('0::'))
cg=pathlib.Path('/sys/fs/cgroup')/cg.lstrip('/')
if not (cg/'memory.max').is_file():cg=pathlib.Path('/sys/fs/cgroup')
mxraw=(cg/'memory.max').read_text().strip();mx=None if mxraw=='max' else int(mxraw)
print('Q7_NATIVE_GROUP_WATCHDOG',limit,grp_limit,cap,flush=True)
def limits():
 resource.setrlimit(resource.RLIMIT_CPU,(3300,3400))
log=open(w/'runner-g013014.log','xb',buffering=0)
cpu=min(os.sched_getaffinity(0));print('Q7_NATIVE_G013014_CPU_AFFINITY',cpu,flush=True)
p=subprocess.Popen(['taskset','-c',str(cpu),'bash',str(w/'native-run-g013014.sh'),str(w)],stdout=log,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits)
def stats():
 rss=sw=0; members=[]
 for q in pathlib.Path('/proc').iterdir():
  if not q.name.isdigit():continue
  try:
   a=(q/'stat').read_text().rsplit(')',1)[1].split()
   if int(a[3])!=p.pid:continue
   members.append(int(q.name))
   d={x.split(':')[0]:x.split()[1] for x in (q/'status').read_text().splitlines() if x.startswith(('VmRSS:','VmSwap:'))}
   rss+=1024*int(d.get('VmRSS',0));sw+=1024*int(d.get('VmSwap',0))
  except (OSError,ValueError,IndexError):pass
 return rss,sw,members
peak=0; reason=''
while p.poll() is None:
 rss,sw,members=stats();peak=max(rss,peak);cur=int((cg/'memory.current').read_text())
 m={x.split(':')[0]:int(x.split()[1])*1024 for x in open('/proc/meminfo') if ':' in x and x.split()[1].isdigit()}
 avail=m.get('MemAvailable',0); swap_used=m.get('SwapTotal',0)-m.get('SwapFree',0)
 if rss>grp_limit or sw or (mx is not None and cur>mx-1024**3) or avail<2*1024**3 or swap_used>0 or time.monotonic()-start>cap:
  reason=f'RSS={rss} swap={sw} cgroup_current={cur} mem_available={avail} swap_used={swap_used} elapsed={time.monotonic()-start:.1f}'
  print('Q7_NATIVE_STOP',reason,flush=True)
  for pid in members:
   try:os.kill(pid,signal.SIGTERM)
   except ProcessLookupError:pass
  deadline=time.monotonic()+10
  while time.monotonic()<deadline:
   _,_,members=stats()
   if not members:break
   time.sleep(.25)
  for pid in stats()[2]:
   try:os.kill(pid,signal.SIGKILL)
   except ProcessLookupError:pass
  break
 time.sleep(.1)
rc=p.wait();log.close()
print('Q7_NATIVE_EXIT',rc,'PEAK_SUM_RSS',peak,'RAW_DIR',w,flush=True)
if reason:sys.exit(2)
sys.exit(rc)
PY


