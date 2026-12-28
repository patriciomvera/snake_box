#!/usr/bin/env bash
# Native Codespace exact G033 only; no systemd requirement, fail closed if no safe native envelope.
set -euo pipefail
umask 077
[[ $# == 0 ]] || exit 64
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
for x in python3 git curl sha256sum timeout lean lake cp; do command -v "$x" >/dev/null || exit 2; done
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
W=$(mktemp -d /tmp/q7-g033-native.XXXXXX)
printf 'Q7_G033_ISOLATED_WORK=%s\n' "$W"
(( $(df -Pk "$W" | awk 'END{print $4}') >= 25000000 )) || { echo 'Insufficient /tmp free'; exit 2; }
git init -q "$W/pkg"
git -C "$W/pkg" fetch --depth=1 https://github.com/patriciomvera/snake_box.git c20c7d426dfc4ed1276e15438bab18a89226ebfb
git -C "$W/pkg" checkout --detach FETCH_HEAD
test "$(git -C "$W/pkg" rev-parse HEAD)" = c20c7d426dfc4ed1276e15438bab18a89226ebfb
(cd "$W/pkg"; echo '5128ad421d24ce01d56c89c0a4cd5b0258502e8474eed7b0771887491a636896  SHA256SUMS' | sha256sum -c -; sha256sum --quiet -c SHA256SUMS; echo 'b8bb1c2ae759893dd562806ae30acdc5217540392ead25c1d7170e0c7b3938b7  GROUPS.json' | sha256sum -c -; echo '4fdbf599a96bdd2c0aba846e6e325edf8db86c10f3748c4c37ce1a4253ffa818  verify-dormant-group-warm.sh' | sha256sum -c -; echo 'c7fd57c740f7319e64cbfc15885d6579dd7bf9a49c4b6fc0fe8c524cc7b7dc21  materialize-terminal-repair.py' | sha256sum -c -; echo 'a08e23c03382d8b02f249e9d3ae41eefc36c9baa5d54fe2eb12935f1cbaaa0d1  terminal-repair-manifest-v2.json' | sha256sum -c -; echo 'b899fce27f6b0669fb1906fee16cb004571e2a854705ca411d075e74ee7b67b5  verify-terminal-group-generic-warm.sh' | sha256sum -c -)
python3 -I "$W/pkg/materialize-terminal-repair.py" "$W/pkg" "$W/pkg/terminal-repair-manifest-v2.json" G033 R2121111 R2121112 R2121121 R2121122 R2121211 R2121212 R2121221 R2121222
(cd "$W/pkg"; sha256sum --quiet -c SHA256SUMS)
# Native metric shim only in isolated source package; the pinned official checker remains unchanged.
python3 - "$W/pkg" <<'PY'
import hashlib,pathlib,sys
p=pathlib.Path(sys.argv[1]);orig=(p/'verify-terminal-group-generic-warm.sh').read_bytes()
assert hashlib.sha256(orig).hexdigest()=='b899fce27f6b0669fb1906fee16cb004571e2a854705ca411d075e74ee7b67b5'
a=b"'/usr/bin/time','-v',";b=b"'python3',str(pkg/'native-time.py'),"
assert orig.count(a)==2
patched=orig.replace(a,b)
assert hashlib.sha256(patched).hexdigest()=='8efd4d21826816ecc04cab1606aa985beb6f38aa2b577d173e6ad065f24e0b4a'
assert patched.replace(b,a)==orig
(p/'verify-terminal-group-generic-warm-native.sh').write_bytes(patched)
PY
cat > "$W/pkg/native-time.py" <<'PY'
# Native transport metric; no Lean/checker source changes.
import sys,subprocess,resource,time
start=time.monotonic()
r=subprocess.run(sys.argv[1:])
u=resource.getrusage(resource.RUSAGE_CHILDREN)
print('Native transport metrics: wall_seconds=%.3f child_user_seconds=%.3f child_system_seconds=%.3f child_maxrss_kb=%d returncode=%d'%(time.monotonic()-start,u.ru_utime,u.ru_stime,u.ru_maxrss,r.returncode),file=sys.stderr,flush=True)
sys.exit(r.returncode if r.returncode>=0 else 128-r.returncode)
PY
# Reuse only a unique completed old cache if actually available; otherwise exact cold warm inside guarded session.
cat > "$W/native-run.sh" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
W="$1"
# Exactly one completed prior cache may be copied, not modified. No use of existing mutable worktree.
mapfile -t ready < <(find /tmp -maxdepth 2 -type f -name 'pair6_delivery2412.accepted' -printf '%h\n')
if [[ ${#ready[@]} == 1 ]]; then
old="${ready[0]}/FC"
test "$(git -C "$old" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$old/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test -d "$old/.lake/build"
test -d "$old/.git" && test ! -L "$old/.git"
test -d "$old/.lake/packages/mathlib/.git" && test ! -L "$old/.lake/packages/mathlib/.git"
# Refuse if any active process refers to the old cache (cwd or command argv), except this launcher.
python3 - "$old" <<'PY'
import os,pathlib,sys
old=os.path.realpath(sys.argv[1]); me={os.getpid(),os.getppid()}
for p in pathlib.Path('/proc').iterdir():
 if not p.name.isdigit() or int(p.name) in me:continue
 try:
  cwd=os.readlink(p/'cwd');cmd=(p/'cmdline').read_bytes().replace(b'\0',b' ').decode(errors='replace')
  assert not (cwd==old or cwd.startswith(old+'/') or old in cmd),f'Prior cache in use by PID {p.name}; stop'
 except (FileNotFoundError,PermissionError,ProcessLookupError):pass
PY
python3 - "$old" <<'PY'
import os,pathlib,sys
old=pathlib.Path(sys.argv[1]).resolve()
for p in old.rglob('*'):
 if not p.is_symlink():continue
 t=os.readlink(p)
 assert not os.path.isabs(t) and p.resolve().is_relative_to(old),f'Cache symlink is external/absolute: {p}'
PY
echo "COPY_COMPLETED_WARM_CACHE $old"
cp -a --reflink=auto "$old" "$W/FC"
fc="$W/FC"
# Restore recognized generated overlay in the copy only, preserve it separately.
statuses="$(git -C "$fc" status --porcelain)"
if [[ -n "$statuses" ]]; then
 if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$' | grep -q .; then echo 'Unexpected copied FC changes; stop'; exit 2; fi
 mkdir "$W/copied-generated"
 if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]]; then cp "$fc/lakefile.toml" "$W/copied-generated/lakefile.toml";git -C "$fc" restore --source=HEAD -- lakefile.toml;fi
 for d in OMAReductions OMAStatements; do [[ ! -d "$fc/$d" ]] || mv "$fc/$d" "$W/copied-generated/$d";done
fi
test "$(git -C "$fc" rev-parse --show-toplevel)" = "$fc"
test -z "$(git -C "$fc" status --porcelain)"
test "$(git -C "$fc" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$fc/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
(cd "$fc"; lake build --no-build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox) >"$W/native-no-build.log" 2>&1 || { cat "$W/native-no-build.log"; echo "Copied cache not ready; fail closed"; exit 2; }
else
  echo "NO_UNIQUE_COMPLETED_CACHE; exact cold warm in isolated /tmp under watchdog"
  fc="$W/FC"; pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
  git init -q "$fc"; git -C "$fc" remote add origin https://github.com/google-deepmind/formal-conjectures.git
  for wait_s in 0 30 60; do sleep "$wait_s"; git -C "$fc" fetch --depth=1 --no-tags origin "$pin" && break; done
  git -C "$fc" checkout -q --detach "$pin";test "$(git -C "$fc" rev-parse HEAD)" = "$pin"
  (cd "$fc"; timeout 1200 lake exe cache get >"$W/cache.log" 2>&1) || { tail -c 4000 "$W/cache.log"; exit 2; }
  test "$(git -C "$fc/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
  (cd "$fc"; timeout 1200 lake build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox >"$W/fc-prewarm.log" 2>&1) || { tail -c 12000 "$W/fc-prewarm.log"; exit 2; }
  (cd "$fc"; lake build --no-build +Mathlib FormalConjectures.Wikipedia.SnakeInTheBox >"$W/native-no-build.log" 2>&1) || { tail -c 12000 "$W/native-no-build.log"; exit 2; }
fi

echo Q7_G033_NATIVE_WARM_NO_BUILD_PASSED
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
log=open(w/'runner.log','wb',buffering=0)
p=subprocess.Popen(['bash',str(w/'native-run.sh'),str(w)],stdout=log,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits)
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
