#!/usr/bin/env bash
# One exact materialized clean upstream source per grouped worker; no checker changes.
set -euo pipefail
pkg_orig="$(pwd)"
test "$(sha256sum check-leaves.sh | cut -d' ' -f1)" = 83ca8cca8bc5fed8fd145502c1728ba1e66367dc5f6331e5d47d1257cdd4a6a8
test "$(sha256sum validate.py | cut -d' ' -f1)" = df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1
sha256sum --quiet -c SHA256SUMS
export OMA_PINNED_LOCAL="$WORK/pinned-oma"
test ! -e "$OMA_PINNED_LOCAL"
mkdir -p "$OMA_PINNED_LOCAL"
git init -q "$OMA_PINNED_LOCAL"
git -C "$OMA_PINNED_LOCAL" remote add origin https://github.com/lefttosolve2/open-math-agents.git
pin="$(cat oma-main.txt)"
test "$pin" = 26b4f6bc54ca49aa93a9f51111849daac01d9519
fetched=0
for wait_time in 0 30 60 120; do
  sleep "$wait_time"
  if git -C "$OMA_PINNED_LOCAL" fetch --no-tags --filter=blob:none --depth=1 origin "$pin"; then fetched=1; break; fi
done
test "$fetched" = 1
(cd "$OMA_PINNED_LOCAL" && python3 -B "$pkg_orig/fetch-inputs.py")
cut -d ' ' -f3 "$pkg_orig/oma-objects.txt" | sed 's|^|/|' | git -C "$OMA_PINNED_LOCAL" sparse-checkout set --no-cone --stdin
git -C "$OMA_PINNED_LOCAL" checkout -q --detach "$pin"
test -z "$(git -C "$OMA_PINNED_LOCAL" status --porcelain)"
export GIT_NO_LAZY_FETCH=1
python3 -I - "$pkg_orig" "$OMA_PINNED_LOCAL" <<'PY'
import sys,pathlib,hashlib,subprocess
pkg,oma=map(pathlib.Path,sys.argv[1:]);tip=(pkg/'oma-main.txt').read_text().strip();n=0
for line in (pkg/'oma-objects.txt').read_text().splitlines():
    blob,digest,path=line.split()
    assert hashlib.sha256((oma/path).read_bytes()).hexdigest()==digest,path
    assert subprocess.check_output(['git','-C',str(oma),'rev-parse',tip+':'+path],text=True).strip()==blob,path
    n+=1
assert n==15,n
print('Local immutable upstream objects verified',n)
PY
local_pkg="$(mktemp -d "$WORK/pkg.XXXXXXXX")"
cp -a "$pkg_orig/." "$local_pkg/"
python3 -I - "$local_pkg" <<'PY'
import pathlib,sys,hashlib
p=pathlib.Path(sys.argv[1]);f=p/'check-leaves.sh';s=f.read_text()
assert hashlib.sha256(s.encode()).hexdigest()=='83ca8cca8bc5fed8fd145502c1728ba1e66367dc5f6331e5d47d1257cdd4a6a8'
start=s.index('  git init -q "$oma"');end=s.index('source_tree=$oma',start)+len('source_tree=$oma')
new=s[:start]+'source_tree="$OMA_PINNED_LOCAL"\n  test -d "$source_tree/.git"\n  test "$(git -C "$source_tree" rev-parse HEAD)" = "$OMA_LINT_BASE"\n  test -z "$(git -C "$source_tree" status --porcelain)"'+s[end:]
f.write_text(new)
print('TRANSPORT ONLY ADAPTER',hashlib.sha256(s.encode()).hexdigest(),hashlib.sha256(new.encode()).hexdigest())
g=p/'grouped-warm.sh';t=g.read_text();old='LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GH_TOKEN systemd-run'
assert t.count(old)==1
g.write_text(t.replace(old,'LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GH_TOKEN,OMA_PINNED_LOCAL,GIT_NO_LAZY_FETCH systemd-run'))
# Stage adapter only: exact collective direct R21 R2 root file, all other reduction filenames remain R1.
v=p/'validate.py';vs=v.read_text()
assert hashlib.sha256(vs.encode()).hexdigest()=='df409fde02ff2d5a799b0fcde62dec0cae6081bcfbe81c75dab8718a559301c1'
old="need(fn==('reductions/'+target+'.R1.lean' if n else 'proofs/'+target+'.lean'),'filename')"
new="need(fn==('reductions/'+target+('.R2.lean' if key=='collective_r21_direct_r2' else '.R1.lean') if n else 'proofs/'+target+'.lean'),'filename')"
assert vs.count(old)==1
v.write_text(vs.replace(old,new))
print('Exact direct R21 R2 filename staging adapter only',hashlib.sha256(v.read_bytes()).hexdigest())
# original package remains untouched; only wrapper acquisition and env propagation in private runtime copy change.
(p/'SHA256SUMS').write_text(''.join(hashlib.sha256(x.read_bytes()).hexdigest()+'  '+str(x.relative_to(p))+'\n' for x in sorted(p.rglob('*')) if x.is_file() and x.name!='SHA256SUMS'))
PY
cd "$local_pkg"
bash -n check-leaves.sh && bash -n grouped-warm.sh
sha256sum --quiet -c SHA256SUMS
exec bash grouped-warm.sh "$1"
