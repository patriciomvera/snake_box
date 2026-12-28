#!/usr/bin/env bash
# Resume only exact G033 after setup-only V3 failure. No new checkout, no deletion, no auto push.
set -euo pipefail
umask 077
[[ $# == 0 ]] || exit 64
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=131072 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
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
[[ -d "$W/pkg" && -d "$W/FC/.lake" && -f "$W/runner.log" && ! -e "$W/runner-v4.log" && ! -e "$W/native-run-v4.sh" && ! -e "$W/checkwork" ]] || { echo 'Exact prior setup-only work missing or already attempted; stop'; exit 2; }
grep -F 'failed to create thread' "$W/runner.log" >/dev/null || grep -F 'failed to create thread' "$W/fc-prewarm.log" >/dev/null
if grep -Eq 'EXACT_SELECTOR|ACTUAL_ACCEPTED|Q7_TRI_RECEIPT|Q7_TRI_REJECTED' "$W/runner.log"; then echo 'Prior candidate started; no duplicate'; exit 2; fi
test "$(git -C "$W/pkg" rev-parse HEAD)" = c20c7d426dfc4ed1276e15438bab18a89226ebfb
test "$(git -C "$W/FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$W/FC/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test -z "$(git -C "$W/FC" status --porcelain)"
(cd "$W/pkg"; sha256sum --quiet -c SHA256SUMS)
echo 'b899fce27f6b0669fb1906fee16cb004571e2a854705ca411d075e74ee7b67b5  '"$W/pkg/verify-terminal-group-generic-warm.sh" | sha256sum -c -
echo '8efd4d21826816ecc04cab1606aa985beb6f38aa2b577d173e6ad065f24e0b4a  '"$W/pkg/verify-terminal-group-generic-warm-native.sh" | sha256sum -c -
python3 - "$W/pkg" <<'PY'
import pathlib,json,hashlib,sys
p=pathlib.Path(sys.argv[1]);c=json.loads((p/'cases-terminal.json').read_text());expected={"R2121111":"97226e07a2232ebfd98b1ef4e963f8af7ab7325e995ceba1bb3e54e693b2e18d","R2121112":"0dbd3f57bded9f4dde553cb82fe69585b6ae2d6c2a53f7ea2b5e128d855e2a11","R2121121":"4b3dd9625c3d394c99443727b05eb56a729b1a32f9387c47f92201472c87c4c0","R2121122":"a4b8dce60a895c641a1e03c1c57bd42f2927b8ce97a2daa7ddfbe5dcc267b9d4","R2121211":"2b7cb47b285b8a1bb28b4ab925cfce0f758513d2a624f5f8edca9ede41ec784a","R2121212":"392f08512344294f68d7ce36be61bcd16732b3227d3df3318ce2d1b394105976","R2121221":"57a46ac00fa132d3eef886aa8881fe8f78372fd7d0cd9e4df8a3461f4cfd9eb4","R2121222":"c693ccdc8e408154bbea216dd723e74638e95c9360ef73654fca2f5029ddd41d"}
assert list(c)==list(expected) and all(hashlib.sha256((p/c[k]['file']).read_bytes()).hexdigest()==c[k]['sha']==expected[k] for k in c)
for k in c:
 for rel,h in c[k]['ancestors']:assert hashlib.sha256((p/rel).read_bytes()).hexdigest()==h
assert hashlib.sha256((p/'native-time.py').read_bytes()).hexdigest()=='a8ba59a34702c9b09c66001905f926483532be54b6cb9bcb2223bc6cf0353a7d'
print('EXACT_G033_RESUME',*c,flush=True)
PY
# Ensure no stale workers have cwd/argv in the exact prior isolated work before resuming.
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
sha256sum "$W/runner.log" "$W/fc-prewarm.log" > "$W/failed-setup-v3.sha256"
cat > "$W/native-run-v4.sh" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
W="$1"; export LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=131072
cd "$W/FC"
# Pinned cache must be complete for Mathlib; no rebuilding Mathlib or replacing FC.
lake build --no-build +Mathlib > "$W/mathlib-no-build-v4.log" 2>&1 || { tail -c 12000 "$W/mathlib-no-build-v4.log"; exit 2; }
python3 - "$W" <<'PY'
import re,os,sys,pathlib,subprocess
w=pathlib.Path(sys.argv[1]);fc=w/'FC';target='FormalConjectures.Wikipedia.SnakeInTheBox'
prefixes=('FormalConjectures','FormalConjecturesForMathlib','FormalConjecturesUtil')
ordered=[];active=set();seen=set()
def visit(m):
 if m in seen:return
 assert m not in active,('import cycle',m)
 p=fc/(m.replace('.','/')+'.lean')
 if not p.is_file():
  assert not m.startswith(prefixes),('missing local source',m)
  return
 active.add(m)
 s=p.read_text()
 s=re.sub(r'/\-.*?\-/', '',s,flags=re.S)
 for line in s.splitlines():
  line=line.split('--',1)[0]
  q=re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.+)$',line)
  if q:
   for name in q[1].split():
    if re.fullmatch(r"[A-Za-z_][\w'.]*",name):visit(name)
 active.remove(m);seen.add(m);ordered.append(m)
visit(target)
assert ordered and ordered[-1]==target
cpu=min(os.sched_getaffinity(0));print('Q7_SERIAL_FC_TOPOLOGY',len(ordered),'CPU',cpu,flush=True)
for m in ordered:
 args=['taskset','-c',str(cpu),'lake','build']
 log=w/('warm-v4-'+m.replace('.','_')+'.log')
 with log.open('wb') as f:
  rc=subprocess.run(args+['--no-build','+'+m],cwd=fc,stdout=f,stderr=subprocess.STDOUT).returncode
 if rc==0:continue
 print('Q7_SERIAL_FC_BUILD_BEGIN',m,flush=True)
 with log.open('ab') as f:
  rc=subprocess.run(['timeout','600',*args,'+'+m],cwd=fc,stdout=f,stderr=subprocess.STDOUT).returncode
 if rc!=0:
  print(log.read_text(errors='replace')[-12000:],flush=True)
  raise SystemExit(rc)
 with log.open('ab') as f:
  subprocess.run(args+['--no-build','+'+m],cwd=fc,stdout=f,stderr=subprocess.STDOUT,check=True)
 print('Q7_SERIAL_FC_BUILD_READY',m,flush=True)
PY
lake build --no-build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox > "$W/native-no-build-v4.log" 2>&1
echo Q7_G033_NATIVE_V4_WARM_NO_BUILD_PASSED
echo 'Q7_G033_NATIVE_RUNTIME_ENV LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=131072; unchanged official checker; bounded native stack allocation'
# Same exact candidate source and warm transport, no official checker changes.
bash "$W/pkg/verify-terminal-group-generic-warm-native.sh" --check "$W/FC" "$W/checkwork" G033
SH
# Native dedicated process session, per-process virtual cap and conservative group RSS/available-memory watchdog.
# Native VM physical memory or hard cgroup envelope is verified above; no-swap is required.
# This is not systemd-run. RSS, VM available and swap are independently monitored.
python3 - "$W" <<'PY'
import pathlib,os,sys,resource,subprocess,time,signal
w=pathlib.Path(sys.argv[1]); limit=11*1024**3
grp_limit=10.5*1024**3; cap=7200; start=time.monotonic()
cg=next(x.strip().split(':',2)[2] for x in open('/proc/self/cgroup') if x.startswith('0::'))
cg=pathlib.Path('/sys/fs/cgroup')/cg.lstrip('/')
if not (cg/'memory.max').is_file():cg=pathlib.Path('/sys/fs/cgroup')
mxraw=(cg/'memory.max').read_text().strip();mx=None if mxraw=='max' else int(mxraw)
print('Q7_NATIVE_GROUP_WATCHDOG',limit,grp_limit,cap,flush=True)
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(limit,limit)); resource.setrlimit(resource.RLIMIT_CPU,(5400,5500))
log=open(w/'runner-v4.log','xb',buffering=0)
p=subprocess.Popen(['bash',str(w/'native-run-v4.sh'),str(w)],stdout=log,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits)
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
 if rss>grp_limit or sw or (mx is not None and cur>mx-1024**3) or avail<1536*1024**2 or swap_used>0 or time.monotonic()-start>cap:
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
 time.sleep(.25)
rc=p.wait();log.close()
print('Q7_NATIVE_EXIT',rc,'PEAK_SUM_RSS',peak,'RAW_DIR',w,flush=True)
if reason:sys.exit(2)
sys.exit(rc)
PY

