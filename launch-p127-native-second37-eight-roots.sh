#!/usr/bin/env bash
# Verify eight genuine child reductions of exact next-smallest P127 sibling subtree; preserve completed preceding native scopes.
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
P="$W/p127-native-second37-roots-pkg"
[[ -d "$W/FC/.lake" && -f "$W/runner-g022.log" && ! -e "$W/checkwork-p127-native-second37-roots" && ! -e "$W/runner-p127-native-second37-roots.log" && ! -e "$P" ]] || { echo 'Missing prior isolated FC or existing new scope; stop'; exit 2; }
grep -F 'ALL_EXACT_ACTUAL_ACCEPTED 8' "$W/runner-p127-native-small19-roots.log" >/dev/null
grep -F 'ALL_EXACT_ACTUAL_ACCEPTED 7' "$W/runner-p127-native-small17-roots.log" >/dev/null
H="$W/harvest-p127-prior-six-second37-roots.sh"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/e338c65e54bb7a214e0a1d1f46167daef7a0112f/harvest-p127-native-next-six-receipts.sh' -o "$H"
echo '298aebeba81b1d93d40bc22143a9192c63129df6f554c7ae5dd5b1842fc801f5  '"$H" | sha256sum -c -
bash "$H" > "$W/strict-p127-prior-six-second37-roots.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 6' "$W/strict-p127-prior-six-second37-roots.log"
H="$W/harvest-p127-prior-seven-second37-roots.sh"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/18a4e328ae68aa86f372977397b6bf232cd7e40c/harvest-p127-native-small17-roots-receipts.sh' -o "$H"
echo '850bf4ad9d6c01502449a66575f6c02bf9988b82dda8cb445a4234b418f8bb1d  '"$H" | sha256sum -c -
bash "$H" > "$W/strict-p127-prior-seven-second37-roots.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 7' "$W/strict-p127-prior-seven-second37-roots.log"
grep -F 'ALL_EXACT_ACTUAL_ACCEPTED 8' "$W/runner-p127-native-mid37-roots.log" >/dev/null
H="$W/harvest-p127-prior-eight-second37-roots.sh"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/d5868bc19317a94012110f282984fb52435c2f6f/harvest-p127-native-mid37-roots-receipts.sh' -o "$H"
echo '9165ac111b0bc7ad194216bad216800fcc472b36d82390eca00890413a9bbcce  '"$H" | sha256sum -c -
bash "$H" > "$W/strict-p127-prior-eight-second37-roots.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 8' "$W/strict-p127-prior-eight-second37-roots.log"
grep -F 'ALL_EXACT_ACTUAL_ACCEPTED 9' "$W/runner-p127-native-mid37-right-roots.log" >/dev/null
H="$W/harvest-p127-prior-nine-second37-roots.sh"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/b23b6da069dcfb1a84e4db6cb2731f68e886788b/harvest-p127-native-mid37-right-roots-receipts.sh' -o "$H"
echo '247c33bbd12af2267b814d2a3b5885aa6fb1c2ec9ac6527abf15d936e37e9a91  '"$H" | sha256sum -c -
bash "$H" > "$W/strict-p127-prior-nine-second37-roots.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 9' "$W/strict-p127-prior-nine-second37-roots.log"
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
for wait_s in 0 10 30; do sleep "$wait_s"; git -C "$P" fetch --depth=1 --no-tags origin '6e4d3281a2ae163361a8be0068f7c92d423c220c' && break; done
git -C "$P" checkout -q --detach '6e4d3281a2ae163361a8be0068f7c92d423c220c'
test "$(git -C "$P" rev-parse HEAD)" = '6e4d3281a2ae163361a8be0068f7c92d423c220c'
(cd "$P"; echo '90c655e283f7c4e1d052526d76940da6e061f328b16589b92359f508404da2c6  P127-NATIVE-SECOND37-ROOTS-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-NATIVE-SECOND37-ROOTS-SHA256SUMS; sha256sum --quiet -c SHA256SUMS)
echo '6e52a24e64158600a1e76d4ea583d9acd85cade2a11c7c5c199595bb6b4e940e  '"$P/verify-p127-native-second37-roots-warm.sh" | sha256sum -c -
cp "$W/pkg/native-time.py" "$P/native-time.py"
python3 - "$P" <<'PY'
import pathlib,sys,json,hashlib
p=pathlib.Path(sys.argv[1]);c=json.loads((p/'cases-p127-native-second37-roots.json').read_text());expected={"p127NativeSecond37R1":"aea370132223c75f6039128115ae2ce67ad0bcab9b9df27694bcfc5e0b9ac184","p127NativeSecond37R2":"c39c4b9c8681f8e4ecc8c83fba847b3447fabdd3aaab7642cb47eb201497551e","p127NativeSecond37R3":"2dbcf9860277f1ed6d263323b8a41110d91ef11e11a44592e4d44b759b283e40","p127NativeSecond37R4":"f553d4caf5ae11a8a176113e9631b53aee8128f62ee2dd7c26c8f265151c8470","p127NativeSecond37R5":"a00a06c0a1cd14da7908e7fe7535d189397dba0fb9fd23a8a1be88a0b01a1fba","p127NativeSecond37R6":"6785975d2e07114190de0117656da39ec4a1c28145f2de8913ebe9066eefbf58","p127NativeSecond37R7":"cc269e9b8aa1be23697e2668e088a3a19bfd5e976141e7711f19585621a5f1d5","p127NativeSecond37R8":"16fbfa23d9ac9eda989bd256ac37daa51c82b4650cccf487a1a231253a423f44"}
assert list(c)==list(expected) and [len(c[k]['ancestors']) for k in c]==[13,14,15,15,14,15,15,16]
for k in c:
 assert c[k]['type']=='reduction' and c[k]['sha']==expected[k]
 for rel,h in [[c[k]['file'],c[k]['sha']]]+c[k]['ancestors']:assert hashlib.sha256((p/rel).read_bytes()).hexdigest()==h
src=p/'verify-p127-native-second37-roots-warm.sh';new=p/'verify-p127-native-second37-roots-warm-native.sh'
a=b"'/usr/bin/time','-v',";b=b"'python3',str(pkg/'native-time.py'),";orig=src.read_bytes();assert orig.count(a)==2 and b not in orig;patched=orig.replace(a,b);assert patched.replace(b,a)==orig
with new.open('xb') as f:f.write(patched)
print('EXACT_P127_NATIVE_SECOND37_ROOTS',*expected,flush=True)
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
 mkdir "$W/generated-pre-p127-native-second37-roots-preserved"
 git -C "$fc" diff -- lakefile.toml > "$W/generated-pre-p127-native-second37-roots-preserved/lakefile.diff"
 if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]]; then
  cp "$fc/lakefile.toml" "$W/generated-pre-p127-native-second37-roots-preserved/lakefile.toml"; git -C "$fc" restore --source=HEAD -- lakefile.toml
 fi
 for d in OMAReductions OMAStatements; do [[ ! -d "$fc/$d" ]] || mv "$fc/$d" "$W/generated-pre-p127-native-second37-roots-preserved/$d"; done
 if [[ "$SID" != none ]]; then
   (cd "$fc"; sha256sum "OMASubmission_$SID.lean" "OMASubmission_$SID.stderr") > "$W/generated-pre-p127-native-second37-roots-preserved/submission.sha256"
   for f in "OMASubmission_$SID.lean" "OMASubmission_$SID.stderr"; do mv "$fc/$f" "$W/generated-pre-p127-native-second37-roots-preserved/$f";done
   (cd "$W/generated-pre-p127-native-second37-roots-preserved"; sha256sum -c submission.sha256)
 fi
fi
test -z "$(git -C "$fc" status --porcelain)"
cat > "$W/native-run-p127-native-second37-roots.sh" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
W="$1";P="$W/p127-native-second37-roots-pkg";export LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=65536
(cd "$W/FC"; lake build --no-build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox) > "$W/native-no-build-p127-native-second37-roots.log" 2>&1 || { tail -c 12000 "$W/native-no-build-p127-native-second37-roots.log"; exit 2; }
echo Q7_P127_NATIVE_SECOND37_ROOTS_WARM_NO_BUILD_PASSED
bash "$P/verify-p127-native-second37-roots-warm-native.sh" --dry /dev/null "$W/static-dry-p127-native-second37-roots" p127NativeSecond37Roots
bash "$P/verify-p127-native-second37-roots-warm-native.sh" --check "$W/FC" "$W/checkwork-p127-native-second37-roots" p127NativeSecond37Roots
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
log=open(w/'runner-p127-native-second37-roots.log','xb',buffering=0)
cpu=min(os.sched_getaffinity(0));print('Q7_NATIVE_P127_INDEPENDENT_CPU_AFFINITY',cpu,flush=True)
p=subprocess.Popen(['taskset','-c',str(cpu),'bash',str(w/'native-run-p127-native-second37-roots.sh'),str(w)],stdout=log,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits)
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


