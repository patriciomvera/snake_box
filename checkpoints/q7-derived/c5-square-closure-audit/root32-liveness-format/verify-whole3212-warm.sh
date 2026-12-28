#!/usr/bin/env bash
# Grouped exact public checker replay: one warm FC and pinned untouched OMA template per shard.
# Each actual proof runs in its own 12GiB/no-swap memory scope; one failed proof does not
# cancel unrelated required siblings. Verify latest accepted/current-live dedup before launch.
set -euo pipefail
umask 077
if [[ $# != 3 ]]; then echo "Usage: PKG ABSOLUTE_NEW_WORK SHARD_ID"; exit 64; fi
pkg="$(cd "$1" && pwd)"
run="$2"; shard="$3"; [[ $run == /* && "$shard" =~ ^3212-[1-9]$ ]]
[[ ! -e "$run" ]] || { echo 'Provide dedicated new work directory'; exit 64; }
mkdir -p "$run"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
echo 'e1574db723cf57e00a89f51cbbc6922ace1dd594d7c8ed7b028c6d2cb0b7bac8  '"$pkg/SHA256SUMS" | sha256sum -c -
echo '1f73254535fb411bc847a12c2c1efa38ef0504e18d8d6a9060938d43e42b555d  '"$pkg/shards.json" | sha256sum -c -
(cd "$pkg"; sha256sum -c SHA256SUMS)
lean --version |grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
python3 - "$pkg" "$shard" "$run/keys.txt" <<'PY'
import pathlib,sys,json
pkg,shard,out=pathlib.Path(sys.argv[1]),sys.argv[2],pathlib.Path(sys.argv[3])
m=json.loads((pkg/'shards.json').read_bytes()); c=json.loads((pkg/'cases.json').read_bytes())
assert m['root']=='square5_delivery32'
expected=["square5_delivery321221121111111212","square5_delivery321221","square5_delivery32122","square5_delivery3212","square5_delivery321221121111111211","square5_delivery32122112112","square5_delivery3212211211","square5_delivery321221121","square5_delivery321221122","square5_delivery32122112","square5_delivery3212211","square5_delivery3212211211111111","square5_delivery3212112122212","square5_delivery321211212221","square5_delivery321211212222","square5_delivery32121121222","square5_delivery3212112122","square5_delivery321211212","square5_delivery3212211212","square5_delivery3212112121","square5_delivery3212112122212121","square5_delivery3212112122212122","square5_delivery321211212221212","square5_delivery32121121222121","square5_delivery32121121222122","square5_delivery321221121111112","square5_delivery321211212122112","square5_delivery32121121212211","square5_delivery3212112121221","square5_delivery3212112121222","square5_delivery321211212122","square5_delivery32121121212","square5_delivery3212112122211","square5_delivery32121121222121221","square5_delivery321211211","square5_delivery32121121211","square5_delivery3212112121221111","square5_delivery3212112121221112","square5_delivery321211212122111","square5_delivery321211212121","square5_delivery32121121221","square5_delivery3212211211111","square5_delivery3212211211112","square5_delivery321221121111","square5_delivery321221121112","square5_delivery32122112111","square5_delivery32121121212211121","square5_delivery321211212221211","square5_delivery32122112111111121","square5_delivery32122112111111122","square5_delivery3212211211111112","square5_delivery321221121111111","square5_delivery32122112111111","square5_delivery321222","square5_delivery32121121212212","square5_delivery32121121","square5_delivery32121122","square5_delivery3212112","square5_delivery321211","square5_delivery32121"]
ids=["3212-1","3212-2","3212-3","3212-4","3212-5","3212-6","3212-7","3212-8","3212-9"]
flat=[k for s in m['shards'] for k in s['keys']]
assert sorted(c)==sorted(expected)==sorted(flat) and len(flat)==len(set(flat))
assert [s['id'] for s in m['shards']]==ids
assert len(c)==60 and len(m['shards'])==9
a=next(x for x in m['shards'] if x['id']==shard)
assert len(a['keys'])<=7 and a['ops']<=60000 and len(a['keys'])==len(set(a['keys'])) and set(a['keys'])<=set(c)
out.write_text('\n'.join(a['keys'])+'\n')
print('EXACT_SHARD',shard,len(a['keys']),a['ops'],*a['keys'])
PY
bash "$pkg/check-leaves.sh" probe "$run" 2>&1 | tee "$run/01-probe.log"
bash "$pkg/check-leaves.sh" warm "$run" 2>&1 | tee "$run/02-warm.log"
clean_generated() {
  local fc="$run/FC" save statuses
  statuses="$(git -C "$fc" status --porcelain)"
  [[ -z "$statuses" ]] && return 0
  if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$' | grep -q .; then
    printf 'Unexpected FC changes:\n%s\n' "$statuses"; return 1
  fi
  save="$(mktemp -d "$run/generated.XXXXXXXX")"
  git -C "$fc" diff -- lakefile.toml > "$save/lakefile.diff"
  if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]]; then
    cp -a "$fc/lakefile.toml" "$save/lakefile.toml"
    git -C "$fc" restore --source=HEAD -- lakefile.toml
  fi
  for d in OMAReductions OMAStatements; do [[ ! -d "$fc/$d" ]] || mv "$fc/$d" "$save/$d"; done
  test -z "$(git -C "$fc" status --porcelain)"
}
# Fetch one pinned checker checkout as in original check-leaves.sh, then clone it per case.
export OMA_FC="$run/FC" OMA_LINT_BASE="$(cat "$pkg/oma-main.txt")" GIT_TERMINAL_PROMPT=0
unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM
oma="$run/oma-pinned"
test ! -e "$oma"
git init -q "$oma"
cd "$oma"
git remote add origin https://github.com/lefttosolve2/open-math-agents.git
for wait_time in 0 30 60 120; do
    sleep "$wait_time"
    if git fetch --no-tags --filter=blob:none --depth=1 origin "$OMA_LINT_BASE"; then break; fi
done
python3 -B "$pkg/fetch-inputs.py"
cut -d ' ' -f3 "$pkg/oma-objects.txt" | sed 's|^|/|' | git sparse-checkout set --no-cone --stdin
git checkout -q --detach "$OMA_LINT_BASE"
test "$(git rev-parse HEAD)" = "$OMA_LINT_BASE"
mkdir "$run/receipts"

cat > "$run/one.sh" <<'ONE_SH'
#!/usr/bin/env bash
set -euo pipefail
key="$1";pkg="$2";run="$3";oma="$4";dest="$run/receipts/$key";rc=0
  mkdir "$dest"
  cp -a "$oma" "$dest/oma"
  cd "$dest/oma"
  python3 -B "$pkg/validate.py" "$PWD" "$dest/tests" "$key" >"$dest/lint.log" 2>&1
  candidate='' ; id=''
  candidate=$(cat "$dest/tests/candidate")
  id=$(cat "$dest/tests/identifier")
  cmp "$candidate" "$pkg/$candidate"
  test ! -e .oma/verdict.json
  bash tools/oma.sh check "$id" > "$dest/check.log" 2>&1 || rc=$?
  echo "Client exit $rc" >> "$dest/check.log"
  mv .oma/verdict.json "$dest/verdict.json"
  cmp "$candidate" "$pkg/$candidate"
  test "$rc" = 0
  python3 -I - "$dest/verdict.json" "$dest/tests/lint.json" <<'PY'
import sys,json,re
v,t=[json.load(open(f)) for f in sys.argv[1:]]
if v.get('verdict')!='accepted' or not v['ok'] or any(v.get(k)!=t.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']):
    raise SystemExit(1)
report=v['log']
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',report)
if not m or 'OMA guard: ok' not in report or set(re.split(r',\s*',m[1].strip()))-{'propext','Classical.choice','Quot.sound'}:
    raise SystemExit('Unexpected audit')
PY
  cd "$dest"
  sha256sum check.log lint.log verdict.json tests/{identifier,ancestors.json,lint.json,lineage.json} > checked.sha256
  sha256sum -c checked.sha256 >/dev/null
  python3 - "$key" "$dest" <<'PY'
import base64,gzip,pathlib,sys
key,p=sys.argv[1],pathlib.Path(sys.argv[2])
files=['checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']
for f in files:
    data=base64.b64encode(gzip.compress((p/f).read_bytes(),mtime=0)).decode()
    chunks=[data[i:i+3000] for i in range(0,len(data),3000)]
    for i,c in enumerate(chunks,1): print('Q7_HF_RECEIPT',key,f,i,len(chunks),c,flush=True)
PY
  echo "Q7_HF_ACCEPTED $key"

ONE_SH
bash -n "$run/one.sh"
result=0
while IFS= read -r key; do
  clean_generated || exit 3
  echo "Q7_GROUP_BEGIN $key $(date -u)"
  rc=0
  sudo -n --preserve-env=ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT,GH_TOKEN,OMA_FC,OMA_LINT_BASE systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" bash "$run/one.sh" "$key" "$pkg" "$run" "$oma" || rc=$?
  echo "Q7_GROUP_END $key $rc"
  if (( rc != 0 )); then
    result=1
    for l in lint.log check.log; do [[ ! -f "$run/receipts/$key/$l" ]] || tail -c 2000 "$run/receipts/$key/$l"; done
  fi
done < "$run/keys.txt"
exit "$result"
