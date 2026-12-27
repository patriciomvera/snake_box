#!/usr/bin/env bash
# Exact one-source existing warm C6 Codespace check. No cold build, no new OMA fetch, no submit.
set -euo pipefail
umask 077
cd "$(git rev-parse --show-toplevel)"
repo="$PWD"
test "$(git branch --show-current)" = q7-codespace-check
test -z "$(git diff --cached --name-only)"
pkg_orig="$repo/checkpoints/q7-derived/c6-oldstore7-early-pilot"
key=pair6_common411_r3_h1_split_2
old="$HOME/q7-codespace-work"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
test -d "$pkg_orig"
echo '1886fc59252aa4395ac1002ce39e6a97e8dd86790ea7434abc93c723c31d18b5  SHA256SUMS' | (cd "$pkg_orig" && sha256sum -c)
(cd "$pkg_orig" && sha256sum --quiet -c SHA256SUMS && sha256sum --quiet -c candidates.sha256)
lean --version | grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
if pgrep -x lean >/dev/null || pgrep -x lake >/dev/null || pgrep -f '[b]ash q7-c6-resume8.sh|[b]ash q7-c6-native8.sh|[b]ash q7-c6-local-oma.sh' >/dev/null; then echo 'Another existing C6 checker active; do not interrupt'; exit 9; fi
evidence="$repo/checkpoints/q7-derived/codespace-receipts/$key-early"
if [[ -f "$evidence/checked.sha256" ]]; then (cd "$evidence" && sha256sum --quiet -c checked.sha256); echo 'Exact earlier receipt present, no repeat'; exit 0; fi
if [[ -f "$evidence/NO_ACCEPTANCE.txt" ]]; then echo "Existing same-source failure, inspect before any retry"; exit 9; fi
# Existing clean materialized upstream source required, with every exact pinned object.
export GIT_NO_LAZY_FETCH=1
source_tree=''
shopt -s nullglob
for c in "$old"/result.*/oma /tmp/q7-c6-native.*/result.*/oma /tmp/q7-c6-oldstore7-early.*/result.*/oma; do
  [[ -d "$c/.git" ]] || continue
  [[ "$(git -C "$c" rev-parse HEAD 2>/dev/null)" == 26b4f6bc54ca49aa93a9f51111849daac01d9519 ]] || continue
  [[ -z "$(git -C "$c" status --porcelain)" ]] || continue
  if python3 -I - "$pkg_orig" "$c" <<'PY'
import pathlib,hashlib,subprocess,sys
pkg,oma=map(pathlib.Path,sys.argv[1:]);tip=(pkg/'oma-main.txt').read_text().strip();n=0
for line in (pkg/'oma-objects.txt').read_text().splitlines():
 blob,digest,path=line.split();assert hashlib.sha256((oma/path).read_bytes()).hexdigest()==digest,path
 assert subprocess.check_output(['git','-C',str(oma),'rev-parse',tip+':'+path],text=True).strip()==blob,path
 n+=1
assert n==15
print('Exact local pin objects verified',n)
PY
  then source_tree="$c";break;fi
done
test -n "$source_tree" || { echo 'No exact local pinned materialized OMA checkout; no fresh fetch'; exit 9; }
export OMA_PINNED_LOCAL="$source_tree"
echo "Reuse exact OMA $source_tree"
work=''
for w in /tmp/q7-c6-native.* /tmp/q7-c6-oldstore7-early.*; do
 [[ -d "$w/FC/.lake" ]] || continue
 [[ "$(git -C "$w/FC" rev-parse HEAD 2>/dev/null)" == 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]] || continue
 work="$w";break
done
if [[ -z "$work" ]]; then
 test -d "$old/FC/.lake"
 test "$(git -C "$old/FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
 need="$(du -sk "$old/FC" | cut -f1)"
 avail="$(df -Pk /tmp | awk 'END{print $4}')"
 ((avail > need+2097152)) || { echo 'Native tmp insufficient for exact warm FC copy'; exit 8; }
 work="$(mktemp -d /tmp/q7-c6-oldstore7-early.XXXXXXXX)"
 cp -a --reflink=auto "$old/FC" "$work/FC"
fi
echo "Reuse existing native FC $work"
export WORK="$work" GROUP="$key"
df -h "$work"
(( $(df -Pk "$work" | awk 'END{print $4}') > 1048576 )) || exit 8
fc="$work/FC"
st="$(git -C "$fc" status --porcelain)"
if [[ -n "$st" ]]; then
 if printf '%s\n' "$st" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$' | grep -q .; then echo "$st";exit 8;fi
 save="$(mktemp -d "$work/generated.XXXXXXXX")"
 if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]];then cp -a "$fc/lakefile.toml" "$save/";git -C "$fc" restore --source=HEAD -- lakefile.toml;fi
 for dir in OMAReductions OMAStatements; do [[ ! -d "$fc/$dir" ]] || mv "$fc/$dir" "$save/$dir";done
 test -z "$(git -C "$fc" status --porcelain)"
fi
(cd "$fc" && sha256sum --quiet -c <<'SUMS'
c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9  lake-manifest.json
738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c  lakefile.toml
3b9c7cff44f5cddc63e3e01d1219c83c9277cdd3903cc66ae8b93ea0dcdb4d83  FormalConjectures/Wikipedia/SnakeInTheBox.lean
SUMS
python3 -B "$pkg_orig/pins.py"
lake build --no-build +Mathlib FormalConjecturesUtil FormalConjecturesForMathlib FormalConjectures.Wikipedia.SnakeInTheBox
)
# No cold cache build. Copy and modify staging acquisition only, original exact checker unchanged.
pkg="$(mktemp -d "$work/oldstore7-pkg.XXXXXXXX")"
cp -a "$pkg_orig/." "$pkg/"
python3 -I - "$pkg" <<'PY'
import pathlib,sys,hashlib,json
p=pathlib.Path(sys.argv[1]);c=json.loads((p/'cases.json').read_text())['pair6_common411_r3_h1_split_2']
assert c['sha256']=='b643541e595c63ae023f77dc572554c326acc9f20b3dcb5eb975c769ad08bd4f' and len(c['inputs'])==13
assert hashlib.sha256((p/'validate.py').read_bytes()).hexdigest()=='df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1'
f=p/'check-leaves.sh';s=f.read_text();assert hashlib.sha256(s.encode()).hexdigest()=='83ca8cca8bc5fed8fd145502c1728ba1e66367dc5f6331e5d47d1257cdd4a6a8'
start=s.index('  git init -q "$oma"');end=s.index('source_tree=$oma',start)+len('source_tree=$oma')
new=s[:start]+'source_tree="$OMA_PINNED_LOCAL"\n  test -d "$source_tree/.git"\n  test "$(git -C "$source_tree" rev-parse HEAD)" = "$OMA_LINT_BASE"\n  test -z "$(git -C "$source_tree" status --porcelain)"'+s[end:]
f.write_text(new);print('TRANSPORT ONLY ADAPTER',hashlib.sha256(s.encode()).hexdigest(),hashlib.sha256(new.encode()).hexdigest())
(p/'SHA256SUMS').write_text(''.join(hashlib.sha256(x.read_bytes()).hexdigest()+'  '+str(x.relative_to(p))+'\n' for x in sorted(p.rglob('*')) if x.is_file() and x.name!='SHA256SUMS'))
PY
# Reject any current exact group key in queued/running GitHub Actions. The old rejected source run is completed.
live="$(for state in queued in_progress; do gh api --paginate "/repos/patriciomvera/snake_box/actions/runs?per_page=100&status=$state" --jq '.workflow_runs[].id'; done)" || exit 9
for run in $live; do
 names="$(gh api --paginate "/repos/patriciomvera/snake_box/actions/runs/$run/jobs?per_page=100" --jq '.jobs[] | select(.status!="completed" or .conclusion=="success") | .name')" || exit 9
 if grep -Fxq "verify ($key)" <<<"$names" || grep -Fxq "$key" <<<"$names"; then echo 'Current exact target active; stop';exit 9;fi
done
echo "BEGIN $key $(date -u)"
cd "$pkg"
set +e
if command -v systemd-run >/dev/null && sudo -n systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- true;then
 sudo -n --preserve-env=WORK,GROUP,ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GH_TOKEN,OMA_PINNED_LOCAL,GIT_NO_LAZY_FETCH systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" bash cap3.sh 2>&1 | tee "$work/oldstore7-early-check.log"
 rc=$?
else
 # Devcontainers may not expose systemd; conservative summed RSS watchdog for this exact launched process tree only.
 python3 -I - "$pkg" "$work" <<'PY' 2>&1 | tee "$work/oldstore7-early-check.log"
import pathlib,subprocess,os,signal,sys,time
pkg,work=map(pathlib.Path,sys.argv[1:]);p=subprocess.Popen(['bash',str(pkg/'check-leaves.sh'),'check',str(work)],start_new_session=True)
cap=12*1024*1024;peak=0
print('External process-tree summed RSS cap KiB',cap,flush=True)
def rss_total():
 parents={};sizes={}
 for q in pathlib.Path('/proc').iterdir():
  if not q.name.isdigit():continue
  try:
   vals=dict((a.split(':',1)[0],a.split(':',1)[1].strip())for a in (q/'status').read_text().splitlines()if ':'in a)
   parents[int(q.name)]=int(vals.get('PPid','0'));sizes[int(q.name)]=int(vals.get('VmRSS','0').split()[0])
  except (FileNotFoundError,PermissionError,ValueError,IndexError):pass
 descendants={p.pid}
 while True:
  add={i for i,pp in parents.items()if pp in descendants}
  if add<=descendants:break
  descendants|=add
 return sum(sizes.get(i,0)for i in descendants)
while p.poll() is None:
 v=rss_total();peak=max(peak,v)
 if v>cap:
  print('Conservative RSS limit exceeded, terminating only our exact checker',v,flush=True)
  os.killpg(p.pid,signal.SIGTERM)
  try:p.wait(timeout=5)
  except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
  print('Peak summed RSS KiB',peak,flush=True);sys.exit(137)
 time.sleep(1)
print('Peak summed RSS KiB',peak,flush=True);sys.exit(p.returncode)
PY
 rc=$?
fi
set -e
echo "END $key exit=$rc $(date -u)"
if ((rc!=0));then
 mkdir -p "$evidence/tests"
 printf 'Exact b643541e595c63ae023f77dc572554c326acc9f20b3dcb5eb975c769ad08bd4f not accepted; exit %s. See raw logs.\n' "$rc" > "$evidence/NO_ACCEPTANCE.txt"
 cp "$work/oldstore7-early-check.log" "$evidence/scope.log"
 for d in "$work"/result.*/"$key"; do
   [[ -d "$d" ]] || continue
   for f in check.log lint.log verdict.json; do [[ ! -f "$d/$f" ]] || cp "$d/$f" "$evidence/"; done
   for f in identifier ancestors.json lint.json lineage.json candidate; do [[ ! -f "$d/tests/$f" ]] || cp "$d/tests/$f" "$evidence/tests/";done
 done
 cd "$repo"
 git add -- "$evidence"
 git commit -m "Preserve exact early oldStore7 unverified raw checker result [skip ci]"
 git push origin HEAD:q7-codespace-check
 echo 'Unverified exact checker, raw logs preserved; do not rerun'
 exit "$rc"
fi
# Persist and independently validate actual clean official receipt.
mapfile -t receipts < <(find "$work" -type f -path "*/$key/checked.sha256")
test "${#receipts[@]}" = 1
dest="$(dirname "${receipts[0]}")";(cd "$dest" && sha256sum -c checked.sha256)
python3 -I - "$pkg" "$dest" <<'PY'
import json,pathlib,hashlib,re,sys
p,d=map(pathlib.Path,sys.argv[1:]);c=json.loads((p/'cases.json').read_text())['pair6_common411_r3_h1_split_2'];v=json.loads((d/'verdict.json').read_text());t=json.loads((d/'tests/lint.json').read_text())
assert v['ok'] and v['verdict']=='accepted' and v['file']==c['file'] and 'OMA guard: ok' in v['log']
assert all(v.get(k)==t.get(k)for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity'])
m=re.search(r"depends on axioms:\s*\[([^\]]*)\]",v['log']);assert m and set(re.split(r',\s*',m[1].strip()))<= {'propext','Classical.choice','Quot.sound'}
assert hashlib.sha256((d/'oma'/c['file']).read_bytes()).hexdigest()==c['sha256']
for f in c['inputs']:assert hashlib.sha256((d/'oma'/'reductions'/pathlib.Path(f).name).read_bytes()).hexdigest()==hashlib.sha256((p/f).read_bytes()).hexdigest()
PY
mkdir -p "$evidence/tests"
cp "$dest/"{checked.sha256,check.log,lint.log,verdict.json} "$evidence/"
cp "$dest/tests/"{identifier,ancestors.json,lint.json,lineage.json} "$evidence/tests/"
(cd "$evidence" && sha256sum --quiet -c checked.sha256)
cd "$repo"
git add -- "$evidence"
git commit -m "Record exact C6 oldStore7 early-order official accepted receipt [skip ci]"
git push origin HEAD:q7-codespace-check
echo "ACCEPTED $key"
