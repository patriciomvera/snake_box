#!/usr/bin/env bash
# Exactly two G022 complementary children; prior root and G021 successful fresh-only representative strict actual. No uploads.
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
P="$W/complementary-native-pkg"
[[ -d "$W/FC/.lake" && -f "$W/runner-g022.log" && ! -e "$W/checkwork-complementary-g022-finish" && ! -e "$W/runner-complementary-g022-finish.log" && -d "$P" ]] || { echo 'Missing prior isolated FC or existing new scope; stop'; exit 2; }
grep -F 'ALL_EXACT_ACTUAL_ACCEPTED 1' "$W/runner-complementary-new-only.log" >/dev/null
# All eight exact local prerequisites must be independently audited, with no publication.
H="$W/harvest-g013014-complementary-g022-finish-prereq.sh"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/47c0f80c50049255d7d4d60928a92c71dfa75d7a/harvest-g013014-native-receipts.sh' -o "$H"
test "$(sha256sum "$H" | cut -d' ' -f1)" = '158366a0ba279f075234a39ca940fb6eb2bdaeb5a616e58aa400b89b215f2301'
bash "$H" > "$W/strict-g013014-complementary-g022-finish-prereq.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 8' "$W/strict-g013014-complementary-g022-finish-prereq.log"
H="$W/harvest-complementary-accepted-root-g022-finish.sh"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/ca3d48acfb30a6e14dcba0ca50d1b4986a254c0b/harvest-complementary-native-root-receipt.sh' -o "$H"
echo 'd35fb6ccbcad188cf2ced26a4de6bf8339090a9077583d6e02f3b3b89c58e41d  '"$H" | sha256sum -c -
bash "$H" > "$W/strict-complementary-accepted-root-g022-finish.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 1' "$W/strict-complementary-accepted-root-g022-finish.log"
H="$W/harvest-complementary-accepted-next-g022-finish.sh"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/59128cbc814713fd6de62da0c96153b6c2a79f92/harvest-complementary-native-next-receipts-v3.sh' -o "$H"
echo 'ad63253470cf5dcf177607155e0b446a634a42edfbbb00b6f8d61c066a975b85  '"$H" | sha256sum -c -
bash "$H" > "$W/strict-complementary-accepted-next-g022-finish.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 2' "$W/strict-complementary-accepted-next-g022-finish.log"
H="$W/harvest-complementary-accepted-new-only-g022-finish.sh"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/172922622a121121fc5b02226d0f9b82c866083c/harvest-complementary-native-new-only-receipt.sh' -o "$H"
echo '6efaf459b3ba7f80d6aafabbb4191bd70b1f66f79f6f9b0b248167dc2ef3695a  '"$H" | sha256sum -c -
bash "$H" > "$W/strict-complementary-accepted-new-only-g022-finish.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 1' "$W/strict-complementary-accepted-new-only-g022-finish.log"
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
# Reuse exact already downloaded isolated source package; no new checkout or source copy.
test "$(git -C "$P" rev-parse HEAD)" = '73e8c1272de98d8bebad1d5714d75314348a316d'
(cd "$P"; echo '608b87e56075010873e8d9228dc54291284a19fd89f2b2c51db27b77c9d70532  COMPLEMENTARY-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c COMPLEMENTARY-SHA256SUMS; sha256sum --quiet -c SHA256SUMS)
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/265def576960367e5a2c26bf03a9ec42a6f5abe7/verify-complementary-native-g022-finish-warm.sh' -o "$P/verify-complementary-native-g022-finish-warm.sh"
echo 'e56e1b3f5e57827d39fd4171afab81e7a62d97658d8f4c306638e56a99e840a7  '"$P/verify-complementary-native-g022-finish-warm.sh" | sha256sum -c -
echo 'a8ba59a34702c9b09c66001905f926483532be54b6cb9bcb2223bc6cf0353a7d  '"$P/native-time.py" | sha256sum -c -
python3 - "$P" <<'PY'
import pathlib,sys,json,hashlib
p=pathlib.Path(sys.argv[1]);c=json.loads((p/'cases-complementary-pilots.json').read_text());expected={"R1221121_root":"1ad699679483ccb91201868e32b19313a8cb41677f455c0343e8ea1971b67293","R1221121_inherited":"3edcb4c41311d6dc04c3dbab16ac1afdc165f19ac83754862bdeae98d08e305c","R1221121_new":"88be837e64b34cdf6a029e499a587738921f07318e37c9be1f2ae05c4bdb072d","R1222111_root":"0460cdccd331daf3702693bbdcf24de21a13bb1df378fe2601f63b8e5883cc82","R1222111_inherited":"cc6e51538e684ca44aa490271ebfa33eb0766401269b8ae9ca0b9e81d4c16989","R1222111_new":"36a9cec5f110062e897554fcb1d60761cb280378fe8fcd25cfa08bb934763b15"}
assert list(c)==list(expected)
for k in c:
 assert c[k]['sha']==expected[k]
 for rel,h in [[c[k]['file'],c[k]['sha']]]+c[k]['ancestors']:assert hashlib.sha256((p/rel).read_bytes()).hexdigest()==h
src=p/'verify-complementary-native-g022-finish-warm.sh';new=p/'verify-complementary-native-g022-finish-warm-native.sh'
a=b"'/usr/bin/time','-v',";b=b"'python3',str(pkg/'native-time.py'),";orig=src.read_bytes();assert orig.count(a)==2 and b not in orig;patched=orig.replace(a,b);assert patched.replace(b,a)==orig
with new.open('xb') as f:f.write(patched)
print('EXACT_COMPLEMENTARY_NATIVE_G022_FINISH',*expected,flush=True)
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
 mkdir "$W/generated-pre-complementary-g022-finish-preserved"
 git -C "$fc" diff -- lakefile.toml > "$W/generated-pre-complementary-g022-finish-preserved/lakefile.diff"
 if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]]; then
  cp "$fc/lakefile.toml" "$W/generated-pre-complementary-g022-finish-preserved/lakefile.toml"; git -C "$fc" restore --source=HEAD -- lakefile.toml
 fi
 for d in OMAReductions OMAStatements; do [[ ! -d "$fc/$d" ]] || mv "$fc/$d" "$W/generated-pre-complementary-g022-finish-preserved/$d"; done
 if [[ "$SID" != none ]]; then
   (cd "$fc"; sha256sum "OMASubmission_$SID.lean" "OMASubmission_$SID.stderr") > "$W/generated-pre-complementary-g022-finish-preserved/submission.sha256"
   for f in "OMASubmission_$SID.lean" "OMASubmission_$SID.stderr"; do mv "$fc/$f" "$W/generated-pre-complementary-g022-finish-preserved/$f";done
   (cd "$W/generated-pre-complementary-g022-finish-preserved"; sha256sum -c submission.sha256)
 fi
fi
test -z "$(git -C "$fc" status --porcelain)"
cat > "$W/native-run-complementary-g022-finish.sh" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
W="$1";P="$W/complementary-native-pkg";export LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=65536
(cd "$W/FC"; lake build --no-build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox) > "$W/native-no-build-complementary-g022-finish.log" 2>&1 || { tail -c 12000 "$W/native-no-build-complementary-g022-finish.log"; exit 2; }
echo Q7_COMPLEMENTARY_NATIVE_G022_FINISH_WARM_NO_BUILD_PASSED
bash "$P/verify-complementary-native-g022-finish-warm-native.sh" --dry /dev/null "$W/static-dry-complementary-g022-finish" C5ComplementaryDry
bash "$P/verify-complementary-native-g022-finish-warm-native.sh" --check "$W/FC" "$W/checkwork-complementary-g022-finish" C5ComplementaryG022Finish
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
log=open(w/'runner-complementary-g022-finish.log','xb',buffering=0)
cpu=min(os.sched_getaffinity(0));print('Q7_NATIVE_P127_INDEPENDENT_CPU_AFFINITY',cpu,flush=True)
p=subprocess.Popen(['taskset','-c',str(cpu),'bash',str(w/'native-run-complementary-g022-finish.sh'),str(w)],stdout=log,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits)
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


