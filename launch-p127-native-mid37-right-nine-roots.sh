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
P="$W/p127-native-mid37-right-roots-pkg"
[[ -d "$W/FC/.lake" && -f "$W/runner-g022.log" && ! -e "$W/checkwork-p127-native-mid37-right-roots" && ! -e "$W/runner-p127-native-mid37-right-roots.log" && ! -e "$P" ]] || { echo 'Missing prior isolated FC or existing new scope; stop'; exit 2; }
grep -F 'ALL_EXACT_ACTUAL_ACCEPTED 8' "$W/runner-p127-native-small19-roots.log" >/dev/null
grep -F 'ALL_EXACT_ACTUAL_ACCEPTED 7' "$W/runner-p127-native-small17-roots.log" >/dev/null
H="$W/harvest-p127-prior-six-mid37-right-roots.sh"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/e338c65e54bb7a214e0a1d1f46167daef7a0112f/harvest-p127-native-next-six-receipts.sh' -o "$H"
echo '298aebeba81b1d93d40bc22143a9192c63129df6f554c7ae5dd5b1842fc801f5  '"$H" | sha256sum -c -
bash "$H" > "$W/strict-p127-prior-six-mid37-right-roots.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 6' "$W/strict-p127-prior-six-mid37-right-roots.log"
H="$W/harvest-p127-prior-seven-mid37-right-roots.sh"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/18a4e328ae68aa86f372977397b6bf232cd7e40c/harvest-p127-native-small17-roots-receipts.sh' -o "$H"
echo '850bf4ad9d6c01502449a66575f6c02bf9988b82dda8cb445a4234b418f8bb1d  '"$H" | sha256sum -c -
bash "$H" > "$W/strict-p127-prior-seven-mid37-right-roots.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 7' "$W/strict-p127-prior-seven-mid37-right-roots.log"
grep -F 'ALL_EXACT_ACTUAL_ACCEPTED 8' "$W/runner-p127-native-mid37-roots.log" >/dev/null
H="$W/harvest-p127-prior-eight-mid37-right-roots.sh"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/d5868bc19317a94012110f282984fb52435c2f6f/harvest-p127-native-mid37-roots-receipts.sh' -o "$H"
echo '9165ac111b0bc7ad194216bad216800fcc472b36d82390eca00890413a9bbcce  '"$H" | sha256sum -c -
bash "$H" > "$W/strict-p127-prior-eight-mid37-right-roots.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 8' "$W/strict-p127-prior-eight-mid37-right-roots.log"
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
for wait_s in 0 10 30; do sleep "$wait_s"; git -C "$P" fetch --depth=1 --no-tags origin '896cb7ff1c0688094a730f4fb2965aad39ea6106' && break; done
git -C "$P" checkout -q --detach '896cb7ff1c0688094a730f4fb2965aad39ea6106'
test "$(git -C "$P" rev-parse HEAD)" = '896cb7ff1c0688094a730f4fb2965aad39ea6106'
(cd "$P"; echo '0b6dee89f9c47888d695560370ad34a868c32db902409162e0cf7ca284c18ebd  P127-NATIVE-MID37-RIGHT-ROOTS-SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c P127-NATIVE-MID37-RIGHT-ROOTS-SHA256SUMS; sha256sum --quiet -c SHA256SUMS)
echo '79dd4abfe1abe08a4dc2d6aa8a483fd8ee3a935c9419604f2ed858a67b1c0725  '"$P/verify-p127-native-mid37-right-roots-warm.sh" | sha256sum -c -
cp "$W/pkg/native-time.py" "$P/native-time.py"
python3 - "$P" <<'PY'
import pathlib,sys,json,hashlib
p=pathlib.Path(sys.argv[1]);c=json.loads((p/'cases-p127-native-mid37-right-roots.json').read_text());expected={"p127NativeMid37RightR1":"ce343e44b1b3b4a2b677246eee3144b50fd2b6003d68db117b8558f2e01d677e","p127NativeMid37RightR2":"19cf6f77388e48203cda4ee19881c0e99f0164730c561ceff96428996b87c9c2","p127NativeMid37RightR3":"27cd97a2d116214d32fedf4b85db6bac08613df77740bb498d60548ff40d3bb8","p127NativeMid37RightR4":"28a50efcd082bb5664fae0a44ed28d0337078461edca21a7db9a63f7abcba7fb","p127NativeMid37RightR5":"c5d71a509761cf7b744533250f8b1c54441d9ae42bc42af115b80d9e20c65fda","p127NativeMid37RightR6":"1095462d350f4f5754af8bdebe3d82588c85e724d83267b3c233c9c85162dcb6","p127NativeMid37RightR7":"303177f11031a3473af23b0a746f3b32b3ce43275573ec935989edd321cccc52","p127NativeMid37RightR8":"da904e741d3804c48742734cc22b8f79fa0359907517d4721443a4c6a89b724b","p127NativeMid37RightR9":"fd968bd9591054e8850ba829f5aba62fea979c596470e9253806b9abb24a1f7c"}
assert list(c)==list(expected) and [len(c[k]['ancestors']) for k in c]==[13,14,15,15,16,14,15,15,16]
for k in c:
 assert c[k]['type']=='reduction' and c[k]['sha']==expected[k]
 for rel,h in [[c[k]['file'],c[k]['sha']]]+c[k]['ancestors']:assert hashlib.sha256((p/rel).read_bytes()).hexdigest()==h
src=p/'verify-p127-native-mid37-right-roots-warm.sh';new=p/'verify-p127-native-mid37-right-roots-warm-native.sh'
a=b"'/usr/bin/time','-v',";b=b"'python3',str(pkg/'native-time.py'),";orig=src.read_bytes();assert orig.count(a)==2 and b not in orig;patched=orig.replace(a,b);assert patched.replace(b,a)==orig
with new.open('xb') as f:f.write(patched)
print('EXACT_P127_NATIVE_MID37-RIGHT_ROOTS',*expected,flush=True)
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
 mkdir "$W/generated-pre-p127-native-mid37-right-roots-preserved"
 git -C "$fc" diff -- lakefile.toml > "$W/generated-pre-p127-native-mid37-right-roots-preserved/lakefile.diff"
 if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]]; then
  cp "$fc/lakefile.toml" "$W/generated-pre-p127-native-mid37-right-roots-preserved/lakefile.toml"; git -C "$fc" restore --source=HEAD -- lakefile.toml
 fi
 for d in OMAReductions OMAStatements; do [[ ! -d "$fc/$d" ]] || mv "$fc/$d" "$W/generated-pre-p127-native-mid37-right-roots-preserved/$d"; done
 if [[ "$SID" != none ]]; then
   (cd "$fc"; sha256sum "OMASubmission_$SID.lean" "OMASubmission_$SID.stderr") > "$W/generated-pre-p127-native-mid37-right-roots-preserved/submission.sha256"
   for f in "OMASubmission_$SID.lean" "OMASubmission_$SID.stderr"; do mv "$fc/$f" "$W/generated-pre-p127-native-mid37-right-roots-preserved/$f";done
   (cd "$W/generated-pre-p127-native-mid37-right-roots-preserved"; sha256sum -c submission.sha256)
 fi
fi
test -z "$(git -C "$fc" status --porcelain)"
cat > "$W/native-run-p127-native-mid37-right-roots.sh" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
W="$1";P="$W/p127-native-mid37-right-roots-pkg";export LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=65536
(cd "$W/FC"; lake build --no-build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox) > "$W/native-no-build-p127-native-mid37-right-roots.log" 2>&1 || { tail -c 12000 "$W/native-no-build-p127-native-mid37-right-roots.log"; exit 2; }
echo Q7_P127_NATIVE_MID37-RIGHT_ROOTS_WARM_NO_BUILD_PASSED
bash "$P/verify-p127-native-mid37-right-roots-warm-native.sh" --dry /dev/null "$W/static-dry-p127-native-mid37-right-roots" p127NativeMid37RightRoots
bash "$P/verify-p127-native-mid37-right-roots-warm-native.sh" --check "$W/FC" "$W/checkwork-p127-native-mid37-right-roots" p127NativeMid37RightRoots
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
log=open(w/'runner-p127-native-mid37-right-roots.log','xb',buffering=0)
cpu=min(os.sched_getaffinity(0));print('Q7_NATIVE_P127_INDEPENDENT_CPU_AFFINITY',cpu,flush=True)
p=subprocess.Popen(['taskset','-c',str(cpu),'bash',str(w/'native-run-p127-native-mid37-right-roots.sh'),str(w)],stdout=log,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits)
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


