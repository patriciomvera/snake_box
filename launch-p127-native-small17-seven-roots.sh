#!/usr/bin/env bash
# Verify seven genuine child reductions of exact smallest P127 subtree; preserve completed preceding native scopes.
set -euo pipefail
umask 077
[[ $# == 1 && "$1" == none ]] || exit 64
SID="$1"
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
P="$W/p127-native-small17-roots-pkg"
[[ -d "$W/FC/.lake" && -f "$W/runner-g022.log" && ! -e "$W/checkwork-p127-native-small17-roots" && ! -e "$W/runner-p127-native-small17-roots.log" && ! -e "$P" ]] || { echo 'Missing prior isolated FC or existing new scope; stop'; exit 2; }
grep -F 'ALL_EXACT_ACTUAL_ACCEPTED 6' "$W/runner-p127-native-next-six.log" >/dev/null
H="$W/harvest-p127-prior-six-small17-roots.sh"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/e338c65e54bb7a214e0a1d1f46167daef7a0112f/harvest-p127-native-next-six-receipts.sh' -o "$H"
echo '298aebeba81b1d93d40bc22143a9192c63129df6f554c7ae5dd5b1842fc801f5  '"$H" | sha256sum -c -
bash "$H" > "$W/strict-p127-prior-six-small17-roots.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 6' "$W/strict-p127-prior-six-small17-roots.log"
test "$(git -C "$W/FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$W/FC/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
echo 'a8ba59a34702c9b09c66001905f926483532be54b6cb9bcb2223bc6cf0353a7d  '"$W/pkg/native-time.py" | sha256sum -c -
python3 - <<'PY'
import shutil
assert shutil.disk_usage('/tmp').free>=4*1024**3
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
# New independent public source pack only; existing warm FC and prior receipts stay in place.
git init -q "$P"
git -C "$P" remote add origin https://github.com/patriciomvera/snake_box.git
for wait_s in 0 10 30; do sleep "$wait_s"; git -C "$P" fetch --depth=1 --no-tags origin '6eaaa2bfb5a2f7da4eb7f048874d86794b465fe6' && break; done
git -C "$P" checkout -q --detach '6eaaa2bfb5a2f7da4eb7f048874d86794b465fe6'
test "$(git -C "$P" rev-parse HEAD)" = '6eaaa2bfb5a2f7da4eb7f048874d86794b465fe6'
(cd "$P"; echo '6c5447613cb82687926c106e0606035980b383b9ab7b81ddc0729ec151349928  P127-NATIVE-SMALL17-ROOTS-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-NATIVE-SMALL17-ROOTS-SHA256SUMS; sha256sum --quiet -c SHA256SUMS)
echo 'ad4b1d29880d8ee6a9e0f638ceddf760cd7b6ab523ee10f8383843df5bb35c33  '"$P/verify-p127-native-small17-roots-warm.sh" | sha256sum -c -
cp "$W/pkg/native-time.py" "$P/native-time.py"
python3 - "$P" <<'PY'
import pathlib,sys,json,hashlib
p=pathlib.Path(sys.argv[1]);c=json.loads((p/'cases-p127-native-small17-roots.json').read_text());expected={"p127NativeSmall17R1":"a654b000c851d4331460322c864e6c08b7cc87e95609560fc20734ac26c6373b","p127NativeSmall17R2":"9292e82e749ffaa68fe393d79a0166d60d1b774fc682fe619c7d7315c72369c9","p127NativeSmall17R3":"cccaba82353cf4e623c8742a7a69234c7f45065cddd488d7125892ce10102974","p127NativeSmall17R4":"9a6d78b834b0922d04770f6c6f3e6c629867db75793a401f4a40eb8e99c97d09","p127NativeSmall17R5":"8859aac8c376a60283d76087d65c6042946bee2b60e83ab80b0e5007bacea6ae","p127NativeSmall17R6":"35c1afa748c9aa688c9b96f3c73b10f0ef3147ce58e4b23c1db451dfae540648","p127NativeSmall17R7":"92ce5ae169a1e3f71a4d2d8110f39e19af1345de6d8b9d4d6669f57c2c3d60b7"}
assert list(c)==list(expected) and [len(c[k]['ancestors']) for k in c]==[14,15,15,14,15,15,16]
for k in c:
 assert c[k]['type']=='reduction' and c[k]['sha']==expected[k]
 for rel,h in [[c[k]['file'],c[k]['sha']]]+c[k]['ancestors']:assert hashlib.sha256((p/rel).read_bytes()).hexdigest()==h
src=p/'verify-p127-native-small17-roots-warm.sh';new=p/'verify-p127-native-small17-roots-warm-native.sh'
a=b"'/usr/bin/time','-v',";b=b"'python3',str(pkg/'native-time.py'),";orig=src.read_bytes();assert orig.count(a)==2 and b not in orig;patched=orig.replace(a,b);assert patched.replace(b,a)==orig
with new.open('xb') as f:f.write(patched)
print('EXACT_P127_NATIVE_SMALL17_ROOTS',*expected,flush=True)
PY
# Only observed explicit generated submission number, verified exact pinned isolated FC.
fc="$W/FC";statuses="$(git -C "$fc" status --porcelain)"
if [[ -n "$statuses" ]]; then
 python3 - "$fc" "$SID" <<'PY'
import pathlib,sys,subprocess
p=pathlib.Path(sys.argv[1]);sid=sys.argv[2];allowed={' M lakefile.toml','?? OMAReductions/','?? OMAStatements/'}
if sid!='none':allowed|={f'?? OMASubmission_{sid}.lean',f'?? OMASubmission_{sid}.stderr'}
obs=set(subprocess.check_output(['git','status','--porcelain'],cwd=p,text=True).splitlines())
assert obs<=allowed,(obs-allowed)
if sid!='none':
 assert {f'?? OMASubmission_{sid}.lean',f'?? OMASubmission_{sid}.stderr'}<=obs
 for f in [f'OMASubmission_{sid}.lean',f'OMASubmission_{sid}.stderr']:assert (p/f).is_file() and not (p/f).is_symlink()
old=subprocess.check_output(['git','show','HEAD:lakefile.toml'],cwd=p)
if ' M lakefile.toml' in obs:
 assert (p/'lakefile.toml').read_bytes()==old+b'\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n'
PY
 mkdir "$W/generated-pre-p127-native-small17-roots-preserved"
 git -C "$fc" diff -- lakefile.toml > "$W/generated-pre-p127-native-small17-roots-preserved/lakefile.diff"
 if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]]; then
  cp "$fc/lakefile.toml" "$W/generated-pre-p127-native-small17-roots-preserved/lakefile.toml"; git -C "$fc" restore --source=HEAD -- lakefile.toml
 fi
 for d in OMAReductions OMAStatements; do [[ ! -d "$fc/$d" ]] || mv "$fc/$d" "$W/generated-pre-p127-native-small17-roots-preserved/$d"; done
 if [[ "$SID" != none ]]; then
   (cd "$fc"; sha256sum "OMASubmission_$SID.lean" "OMASubmission_$SID.stderr") > "$W/generated-pre-p127-native-small17-roots-preserved/submission.sha256"
   for f in "OMASubmission_$SID.lean" "OMASubmission_$SID.stderr"; do mv "$fc/$f" "$W/generated-pre-p127-native-small17-roots-preserved/$f";done
   (cd "$W/generated-pre-p127-native-small17-roots-preserved"; sha256sum -c submission.sha256)
 fi
fi
test -z "$(git -C "$fc" status --porcelain)"
cat > "$W/native-run-p127-native-small17-roots.sh" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
W="$1";P="$W/p127-native-small17-roots-pkg";export LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=65536
(cd "$W/FC"; lake build --no-build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox) > "$W/native-no-build-p127-native-small17-roots.log" 2>&1 || { tail -c 12000 "$W/native-no-build-p127-native-small17-roots.log"; exit 2; }
echo Q7_P127_NATIVE_SMALL17_ROOTS_WARM_NO_BUILD_PASSED
bash "$P/verify-p127-native-small17-roots-warm-native.sh" --dry /dev/null "$W/static-dry-p127-native-small17-roots" p127NativeSmall17Roots
bash "$P/verify-p127-native-small17-roots-warm-native.sh" --check "$W/FC" "$W/checkwork-p127-native-small17-roots" p127NativeSmall17Roots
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
log=open(w/'runner-p127-native-small17-roots.log','xb',buffering=0)
cpu=min(os.sched_getaffinity(0));print('Q7_NATIVE_P127_INDEPENDENT_CPU_AFFINITY',cpu,flush=True)
p=subprocess.Popen(['taskset','-c',str(cpu),'bash',str(w/'native-run-p127-native-small17-roots.sh'),str(w)],stdout=log,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits)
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


