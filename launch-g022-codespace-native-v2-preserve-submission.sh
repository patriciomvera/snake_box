#!/usr/bin/env bash
# Verify distinct exact G022 eight terminal proofs genuine reductions; preserve all prior G033 setup failures.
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
[[ -d "$W/pkg" && -d "$W/FC/.lake" && -f "$W/runner-g013014.log" && -d "$W/checkwork-g013014/receipts" && ! -e "$W/checkwork-g022" && ! -e "$W/runner-g022.log" && ! -e "$W/native-run-g022.sh" ]] || { echo 'Missing exact G013014 stage or already attempted G022'; exit 2; }
grep -Fx 'ALL_EXACT_ACTUAL_ACCEPTED 8' "$W/runner-g013014.log" >/dev/null
if [[ -f "$W/verified-g013014-for-g022.log" ]]; then cp --no-clobber "$W/verified-g013014-for-g022.log" "$W/verified-g013014-for-g022-v1.log"; fi
curl --proto '=https' -fLsS --retry 3 --retry-delay 5 --retry-all-errors https://raw.githubusercontent.com/patriciomvera/snake_box/47c0f80c50049255d7d4d60928a92c71dfa75d7a/harvest-g013014-native-receipts.sh -o "$W/harvest-g013014-for-g022.sh"
echo '158366a0ba279f075234a39ca940fb6eb2bdaeb5a616e58aa400b89b215f2301  '"$W/harvest-g013014-for-g022.sh" | sha256sum -c -
bash "$W/harvest-g013014-for-g022.sh" > "$W/verified-g013014-for-g022.log"
grep -Fx 'Q7_NATIVE_HARVEST_COUNT 8' "$W/verified-g013014-for-g022.log"
grep '^Q7_NATIVE_HARVEST_ACCEPTED ' "$W/verified-g013014-for-g022.log"
test "$(git -C "$W/pkg" rev-parse HEAD)" = c20c7d426dfc4ed1276e15438bab18a89226ebfb
test "$(git -C "$W/FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$W/FC/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
(cd "$W/pkg"; sha256sum --quiet -c SHA256SUMS)
echo 'c7fd57c740f7319e64cbfc15885d6579dd7bf9a49c4b6fc0fe8c524cc7b7dc21  '"$W/pkg/materialize-terminal-repair.py" | sha256sum -c -
echo 'a08e23c03382d8b02f249e9d3ae41eefc36c9baa5d54fe2eb12935f1cbaaa0d1  '"$W/pkg/terminal-repair-manifest-v2.json" | sha256sum -c -
echo '8efd4d21826816ecc04cab1606aa985beb6f38aa2b577d173e6ad065f24e0b4a  '"$W/pkg/verify-terminal-group-generic-warm-native.sh" | sha256sum -c -
echo 'a8ba59a34702c9b09c66001905f926483532be54b6cb9bcb2223bc6cf0353a7d  '"$W/pkg/native-time.py" | sha256sum -c -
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
 if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/|\?\? OMASubmission_94991\.(lean|stderr))$' | grep -q .; then echo 'Unexpected isolated FC changes; fail closed'; exit 2; fi
 mkdir "$W/generated-pre-g022-preserved"
 # Actual G021 watchdog left this exact generated submission pair. Preserve, never delete.
 for f in OMASubmission_94991.lean OMASubmission_94991.stderr; do
  [[ -f "$fc/$f" && ! -L "$fc/$f" ]] || { echo "Expected generated submission pair absent/unsafe"; exit 2; }
  ! git -C "$fc" ls-files --error-unmatch -- "$f" >/dev/null 2>&1 || { echo "Unexpected tracked submission"; exit 2; }
 done
 (cd "$fc"; sha256sum OMASubmission_94991.lean OMASubmission_94991.stderr) > "$W/generated-pre-g022-preserved/G021-generated-submission.sha256"
 git -C "$fc" diff -- lakefile.toml > "$W/generated-pre-g022-preserved/lakefile.diff"
 if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]]; then
  python3 - "$fc" <<'PY'
import pathlib,subprocess,sys
p=pathlib.Path(sys.argv[1]);old=subprocess.check_output(['git','show','HEAD:lakefile.toml'],cwd=p)
assert (p/'lakefile.toml').read_bytes()==old+b'\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n'
PY
  cp "$fc/lakefile.toml" "$W/generated-pre-g022-preserved/lakefile.toml";git -C "$fc" restore --source=HEAD -- lakefile.toml
 fi
 for d in OMAReductions OMAStatements; do [[ ! -d "$fc/$d" ]] || mv "$fc/$d" "$W/generated-pre-g022-preserved/$d";done
 for f in OMASubmission_94991.lean OMASubmission_94991.stderr; do mv "$fc/$f" "$W/generated-pre-g022-preserved/$f";done
 (cd "$W/generated-pre-g022-preserved"; sha256sum -c G021-generated-submission.sha256)
fi
test -z "$(git -C "$fc" status --porcelain)"
# Preserve existing terminal selector/hash manifest, then apply exactly the eight approved corrected proofs in isolated pack.
mkdir "$W/pre-g022-terminal-metadata"
cp "$W/pkg/SHA256SUMS" "$W/pkg/cases-terminal.json" "$W/pre-g022-terminal-metadata/"
python3 "$W/pkg/materialize-terminal-repair.py" "$W/pkg" "$W/pkg/terminal-repair-manifest-v2.json" G022 R1222111 R1222112 R1222121 R1222122 R1222211 R1222212 R1222221 R1222222
(cd "$W/pkg"; sha256sum --quiet -c SHA256SUMS)
python3 - "$W/pkg" <<'PY'
import pathlib,json,hashlib,sys,shutil
p=pathlib.Path(sys.argv[1]);c=json.loads((p/'cases-terminal.json').read_text());expected={"R1222111":"76613dd8b2c80e1baf6a90b959dc4922d79a82977cc853ab7e7fe0d607720776","R1222112":"9a22e9b2ff8170d89858c3fed52146d3f84d949cc0a17c86b364136d733cc91e","R1222121":"41efe34201198c6c36b0aed986f577fbc5008bf6de98896bb73e2a6faef0d0cb","R1222122":"f493d1a47219b3029a2deb8f837954c184cbf1a960990404803254970a7213d4","R1222211":"48e30fab81567deb0970e0b56df73c49af90e74e48c18f995520b7d5eb76869b","R1222212":"d892b2091894675f99d08e54a7ed53ceeccf3a2d7af81022b31d85a627123a9a","R1222221":"ac457434d49ea6645007aaa2cf58e213f639f2982876ff9cb8e055ec64ffb05c","R1222222":"7c26dd3f2f499d8ecbcb309807457654834ef2bdb6dd82de66cd699ef1823646"}
assert list(c)==list(expected) and len(c)==8 and shutil.disk_usage('/tmp').free>=2*1024**3
for k in c:
 assert c[k]['sha']==expected[k] and c[k]['type']=='step' and len(c[k]['ancestors'])==16
 for rel,h in [[c[k]['file'],c[k]['sha']]]+c[k]['ancestors']:assert hashlib.sha256((p/rel).read_bytes()).hexdigest()==h
print('EXACT_G022_NATIVE',*expected,flush=True)
PY
cat > "$W/native-run-g022.sh" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
W="$1"; export LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=65536
(cd "$W/FC"; lake build --no-build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox) > "$W/native-no-build-g022.log" 2>&1 || { tail -c 12000 "$W/native-no-build-g022.log"; exit 2; }
echo Q7_G022_NATIVE_WARM_NO_BUILD_PASSED
bash "$W/pkg/verify-terminal-group-generic-warm-native.sh" --dry /dev/null "$W/static-dry-g022" G022
bash "$W/pkg/verify-terminal-group-generic-warm-native.sh" --check "$W/FC" "$W/checkwork-g022" G022
SH
# Native dedicated process session, conservative actual aggregate RSS/available-memory watchdog.
# Native VM physical memory or hard cgroup envelope is verified above; no-swap is required.
# This is not systemd-run. RSS, VM available and swap are independently monitored.
python3 - "$W" <<'PY'
import pathlib,os,sys,resource,subprocess,time,signal
w=pathlib.Path(sys.argv[1]); limit=0 # no artificial address-space limit; RSS and actual headroom monitored
grp_limit=12*1024**3; cap=7200; start=time.monotonic()
cg=next(x.strip().split(':',2)[2] for x in open('/proc/self/cgroup') if x.startswith('0::'))
cg=pathlib.Path('/sys/fs/cgroup')/cg.lstrip('/')
if not (cg/'memory.max').is_file():cg=pathlib.Path('/sys/fs/cgroup')
mxraw=(cg/'memory.max').read_text().strip();mx=None if mxraw=='max' else int(mxraw)
print('Q7_NATIVE_GROUP_WATCHDOG',limit,grp_limit,cap,flush=True)
def limits():
 resource.setrlimit(resource.RLIMIT_CPU,(6700,6800))
log=open(w/'runner-g022.log','xb',buffering=0)
cpu=min(os.sched_getaffinity(0));print('Q7_NATIVE_G022_CPU_AFFINITY',cpu,flush=True)
p=subprocess.Popen(['taskset','-c',str(cpu),'bash',str(w/'native-run-g022.sh'),str(w)],stdout=log,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits)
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


