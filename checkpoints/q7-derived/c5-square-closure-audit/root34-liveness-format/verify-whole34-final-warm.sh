#!/usr/bin/env bash
# Grouped exact public checker replay: one warm FC and pinned untouched OMA template per shard.
# Each actual proof runs in its own 12GiB/no-swap memory scope; one failed proof does not
# cancel unrelated required siblings. Verify latest accepted/current-live dedup before launch.
set -euo pipefail
umask 077
if [[ $# != 3 ]]; then echo "Usage: PKG ABSOLUTE_NEW_WORK SHARD_ID"; exit 64; fi
pkg="$(cd "$1" && pwd)"
run="$2"; shard="$3"; [[ $run == /* && "$shard" =~ ^34final-(0[1-9]|[12][0-9]|3[0-4])$ ]]
[[ ! -e "$run" ]] || { echo 'Provide dedicated new work directory'; exit 64; }
mkdir -p "$run"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
echo '80d8da2265e01d0106034705ae50967f3d6aa7fb9b9f3a64dfd1d7f99e502bcd  '"$pkg/SHA256SUMS" | sha256sum -c -
echo '49f4f30a5e3084caebe09272b49cd6937a2deb4499e3e9cb50b3dde1545d7321  '"$pkg/shards.json" | sha256sum -c -
(cd "$pkg"; sha256sum -c SHA256SUMS)
lean --version |grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
python3 - "$pkg" "$shard" "$run/keys.txt" <<'PY'
import pathlib,sys,json
pkg,shard,out=pathlib.Path(sys.argv[1]),sys.argv[2],pathlib.Path(sys.argv[3])
m=json.loads((pkg/'shards.json').read_bytes()); c=json.loads((pkg/'cases.json').read_bytes())
assert m['root']=='square5_delivery34'
expected=["square5_delivery341","square5_delivery342111","square5_delivery342112111","square5_delivery342112112111111","square5_delivery3421121121111121","square5_delivery3421121121111122","square5_delivery342112112111112","square5_delivery34211211211111","square5_delivery3421121121111","square5_delivery34211211211121","square5_delivery3421121121112","square5_delivery342112112111","square5_delivery34211211211211211","square5_delivery3421121121121121","square5_delivery342112112112112","square5_delivery34211211211211","square5_delivery34211211211212","square5_delivery3421121121121","square5_delivery3421121121122","square5_delivery342112112112","square5_delivery34211211211","square5_delivery34211211212","square5_delivery3421121121","square5_delivery3421121122","square5_delivery342112112","square5_delivery34211211","square5_delivery34211212","square5_delivery3421121","square5_delivery3421122","square5_delivery342112","square5_delivery34211","square5_delivery3421211","square5_delivery34212121121111","square5_delivery3421212112111211","square5_delivery3421212112111212","square5_delivery342121211211121","square5_delivery342121211211122","square5_delivery34212121121112","square5_delivery3421212112111","square5_delivery3421212112112","square5_delivery342121211211","square5_delivery342121211212","square5_delivery34212121121","square5_delivery34212121122","square5_delivery3421212112","square5_delivery342121211","square5_delivery34212121211111","square5_delivery342121212111121","square5_delivery342121212111122","square5_delivery34212121211112","square5_delivery3421212121111","square5_delivery342121212111","square5_delivery342121212112","square5_delivery34212121211","square5_delivery34212121212","square5_delivery3421212121","square5_delivery3421212122","square5_delivery342121212","square5_delivery34212121","square5_delivery34212122112","square5_delivery3421212211","square5_delivery3421212212","square5_delivery342121221","square5_delivery342121222","square5_delivery34212122","square5_delivery3421212","square5_delivery342121","square5_delivery342122","square5_delivery34212","square5_delivery3421","square5_delivery3422111","square5_delivery3422112111111111","square5_delivery34221121111111121","square5_delivery34221121111111122","square5_delivery3422112111111112","square5_delivery342211211111111","square5_delivery34221121111111","square5_delivery34221121111112","square5_delivery3422112111111","square5_delivery342211211111211","square5_delivery34221121111121","square5_delivery34221121111122","square5_delivery3422112111112","square5_delivery342211211111","square5_delivery342211211112","square5_delivery34221121111","square5_delivery342211211121111","square5_delivery342211211121112","square5_delivery34221121112111","square5_delivery34221121112112","square5_delivery3422112111211","square5_delivery34221121112121","square5_delivery342211211121221","square5_delivery34221121112122","square5_delivery3422112111212","square5_delivery342211211121","square5_delivery342211211122","square5_delivery34221121112","square5_delivery3422112111","square5_delivery3422112112","square5_delivery342211211","square5_delivery342211212111","square5_delivery342211212112121","square5_delivery34221121211212211","square5_delivery342211212112122121","square5_delivery34221121211212212211","square5_delivery34221121211212212212","square5_delivery3422112121121221221","square5_delivery3422112121121221222","square5_delivery342211212112122122","square5_delivery34221121211212212","square5_delivery3422112121121221","square5_delivery3422112121121222","square5_delivery342211212112122","square5_delivery34221121211212","square5_delivery3422112121121","square5_delivery34221121211221111","square5_delivery3422112121122111211","square5_delivery3422112121122111212","square5_delivery342211212112211121","square5_delivery342211212112211122","square5_delivery34221121211221112","square5_delivery3422112121122111","square5_delivery3422112121122112","square5_delivery342211212112211","square5_delivery342211212112212","square5_delivery34221121211221","square5_delivery34221121211222","square5_delivery3422112121122","square5_delivery342211212112","square5_delivery34221121211","square5_delivery3422112121","square5_delivery3422112122111112","square5_delivery342211212211111","square5_delivery3422112122111121","square5_delivery3422112122111122","square5_delivery342211212211112","square5_delivery34221121221111","square5_delivery34221121221112","square5_delivery3422112122111","square5_delivery34221121221121","square5_delivery3422112122112212","square5_delivery342211212211221","square5_delivery342211212211222","square5_delivery34221121221122","square5_delivery3422112122112","square5_delivery342211212211","square5_delivery342211212212","square5_delivery34221121221","square5_delivery34221121222","square5_delivery3422112122","square5_delivery342211212","square5_delivery34221121","square5_delivery34221122111121112","square5_delivery3422112211112111","square5_delivery34221122111121121","square5_delivery34221122111121122","square5_delivery3422112211112112","square5_delivery342211221111211","square5_delivery342211221111212","square5_delivery34221122111121","square5_delivery34221122111122","square5_delivery3422112211112","square5_delivery342211221111","square5_delivery342211221112","square5_delivery34221122111","square5_delivery3422112211211111","square5_delivery3422112211211112","square5_delivery342211221121111","square5_delivery342211221121112","square5_delivery34221122112111","square5_delivery34221122112112","square5_delivery3422112211211","square5_delivery3422112211212","square5_delivery342211221121","square5_delivery342211221122","square5_delivery34221122112","square5_delivery3422112211","square5_delivery342211221211121","square5_delivery3422112212111222","square5_delivery342211221211122","square5_delivery34221122121112","square5_delivery3422112212111","square5_delivery3422112212112","square5_delivery342211221211","square5_delivery342211221212","square5_delivery34221122121","square5_delivery34221122122","square5_delivery3422112212","square5_delivery342211221","square5_delivery3422112221111","square5_delivery342211222111211","square5_delivery34221122211121","square5_delivery34221122211122","square5_delivery3422112221112","square5_delivery342211222111","square5_delivery342211222112","square5_delivery34221122211","square5_delivery34221122212","square5_delivery3422112221","square5_delivery3422112222","square5_delivery342211222","square5_delivery34221122","square5_delivery3422112","square5_delivery342211","square5_delivery342212","square5_delivery34221","square5_delivery342221","square5_delivery342222111111","square5_delivery34222211111","square5_delivery3422221111212","square5_delivery342222111121","square5_delivery342222111122","square5_delivery34222211112","square5_delivery3422221111","square5_delivery3422221112","square5_delivery342222111","square5_delivery342222112","square5_delivery34222211","square5_delivery34222212","square5_delivery3422221","square5_delivery3422222","square5_delivery342222","square5_delivery34222","square5_delivery3422","square5_delivery342","square5_delivery34"]
ids=["34final-01","34final-02","34final-03","34final-04","34final-05","34final-06","34final-07","34final-08","34final-09","34final-10","34final-11","34final-12","34final-13","34final-14","34final-15","34final-16","34final-17","34final-18","34final-19","34final-20","34final-21","34final-22","34final-23","34final-24","34final-25","34final-26","34final-27","34final-28","34final-29","34final-30","34final-31","34final-32","34final-33","34final-34"]
flat=[k for s in m['shards'] for k in s['keys']]
assert sorted(c)==sorted(expected)==sorted(flat) and len(flat)==len(set(flat))
assert [s['id'] for s in m['shards']]==ids
assert len(c)==227 and len(m['shards'])==34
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
