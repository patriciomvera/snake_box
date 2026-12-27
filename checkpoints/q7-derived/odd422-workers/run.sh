#!/usr/bin/env bash
# Only public signed C4 42221 sources. No job dispatch or submission.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:$PATH"
case "${1:-}" in
  A) assigned=(42221 422211 4222111 4222112 4222113 422212 4222121 4222122 4222123 42221231 422212311 4222123111 42221231111 42221231112 422212311121 422212311122 4222123111221 42221231112211 42221231112212 4222123111222) ;;
  B) assigned=(4222123112 422212312 42221232 422213 4222131 42221311 422213111 4222131111 42221311111 422213111111 4222131111111 42221311111111 42221311111112 422213111111121 422213111111122 4222131111112 42221311111121 42221311111122 422213111111221 422213111111222 422213111112 4222131111121 42221311111211 42221311111212 422213111112121 422213111112122) ;;
  C) assigned=(4222131111122 42221311111221 42221311111222 422213111112221 4222131111122211 42221311111222111 42221311111222112 4222131111122212 422213111112222 42221311112 422213111121 422213111122 4222131112 42221311121) ;;
  D) assigned=(42221311122 422213112 42221312 422213121 422213122 4222132 4222133 422214 4222141 4222142 4222143 4222144) ;;
  *) echo 'usage: bash run.sh A|B|C|D [exact assigned keys still outstanding...]'; exit 64 ;;
esac
shard=$1;shift
if (($#)); then
  declare -A keep=()
  for k; do k=${k#odd4_delivery}; [[ $k =~ ^42221[1-4]*$ && " ${assigned[*]} " == *" $k "* && ! -v keep[$k] ]] || exit 64;keep[$k]=1;done
  subset=()
  for k in "${assigned[@]}"; do if [[ -v keep[$k] ]]; then subset+=("$k"); fi; done
  assigned=("${subset[@]}")
fi
keys=("${assigned[@]/#/odd4_delivery}")
printf 'Q7_PLAN %s %s\n' "$shard" "${keys[*]}"
if [[ ${PLAN_ONLY:-0} == 1 ]]; then exit 0; fi
work=$(mktemp -d /tmp/q7-42221.XXXXXXXX)
pkg="$work/pkg";run="$work/run";mkdir -p "$pkg" "$run"
echo "HF WORK $work"
python3 -I - "$pkg" "${keys[@]}" <<'PY'
import concurrent.futures,hashlib,json,pathlib,sys,subprocess
pkg=pathlib.Path(sys.argv[1]);keys=sys.argv[2:]
base='https://raw.githubusercontent.com/patriciomvera/snake_box/e6dd0073a79e1cb07f4d33272a1172ffce902d09/checkpoints/q7-odd-42221/'
def fetch(p):
 f=pkg/p;f.parent.mkdir(parents=True,exist_ok=True)
 subprocess.run(['curl','-q','--proto','=https','--max-time','120','--retry','4','--retry-all-errors','-fsSL',base+p,'-o',str(f)],check=True)
 assert hashlib.sha256(f.read_bytes()).hexdigest()==pins[p],p
pins={'SHA256SUMS':'c5f90787693597cec647106a9fc9954e247dfe5a86eef14b0d72ee832f1aadf8'}
fetch('SHA256SUMS')
pins={p:h for h,p in (line.split() for line in (pkg/'SHA256SUMS').read_text().splitlines())}
fetch('manifest.json');fetch('cases.json')
m=json.loads((pkg/'manifest.json').read_text());cs=json.loads((pkg/'cases.json').read_text())
assert len(m)==72 and set(cs)=={'odd4_delivery'+k for k in m}
common=cs['odd4_delivery42221']['inputs']
for k,v in m.items():
 c=cs['odd4_delivery'+k];a=[m[k[:i]] for i in range(5,len(k))]
 assert c['target']==v['target'] and c['file']==v['file'] and c['sha256']==pins[c['file']]==v['sha256']
 assert c['inputs']==common+[x['file'] for x in a] and v['ancestors']==[x['sha256'] for x in a]
 assert c['subgoals']==sum(t[:-1]==k for t in m)
files={p for p in pins if '/' not in p}
for k in keys:
 c=cs[k];files.update([c['file'],*c['inputs']])
 print('Q7_LINEAGE',k,c['sha256'],*[pins[p] for p in c['inputs']],flush=True)
with concurrent.futures.ThreadPoolExecutor(4) as pool:list(pool.map(fetch,sorted(files-{'manifest.json','cases.json'})))
(pkg/'SHA256SUMS').write_text(''.join(pins[p]+'  '+p+'\n' for p in sorted(files)))
PY
(cd "$pkg" && sha256sum --quiet -c SHA256SUMS)
if [[ ${VERIFY_ONLY:-0} == 1 ]]; then exit 0; fi
for c in git curl python3 tar gzip; do command -v "$c" >/dev/null || { echo "Missing required $c"; exit 69; }; done
if ! command -v gh >/dev/null; then
  if [[ $(id -u) == 0 ]]; then apt-get update -qq && apt-get install -y -qq gh;
  else sudo -n apt-get update -qq && sudo -n apt-get install -y -qq gh; fi
fi
if ! command -v elan >/dev/null; then
  curl -q --proto '=https' -fsSL --retry 3 https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$work/elan.tar.gz"
  tar -xzf "$work/elan.tar.gz" -C "$work" elan-init
  "$work/elan-init" -y --no-modify-path --default-toolchain none
fi
elan toolchain install "$ELAN_TOOLCHAIN"

lean --version

bash "$pkg/check-leaves.sh" probe "$run"
bash "$pkg/check-leaves.sh" warm "$run"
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

out="$work/results"; mkdir "$out";oma="$out/oma";mode=check
export OMA_FC="$run/FC" OMA_LINT_BASE="$(cat "$pkg/oma-main.txt")" GIT_TERMINAL_PROMPT=0
unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY
unset MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM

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
source_tree=$oma
cd "$out"

one() {
  set -euo pipefail
  dest="$out/$1"
  mkdir "$dest"
  cp -a "$source_tree" "$dest/oma"
  cd "$dest/oma"
  python3 -B "$pkg/validate.py" "$PWD" "$dest/tests" "$1" 2>&1 | tee "$dest/lint.log"
  if [[ $mode == lint ]]; then exit 0; fi
  candidate=$(cat "$dest/tests/candidate")
  id=$(cat "$dest/tests/identifier")
  cmp "$candidate" "$pkg/$candidate"
  if [[ -e .oma/verdict.json ]];then echo 'Unexpected stale verdict';exit 6;fi
  rc=0
  bash tools/oma.sh check "$id" 2>&1 | tee "$dest/check.log" || rc=$?
  echo "Client exit $rc" | tee -a "$dest/check.log"
  mv .oma/verdict.json "$dest/verdict.json"
  cmp "$candidate" "$pkg/$candidate"
  echo "PUBLIC_VERDICT $1 $(gzip -n -c "$dest/verdict.json" | base64 -w0)"
  test "$rc" = 0
  python3 -I - "$dest/verdict.json" "$dest/tests/lint.json" <<'PYTHON'
import sys,json,re
v,t=[json.load(open(f)) for f in sys.argv[1:]]
print(v.get('verdict'),v.get('reason'),v.get('log','')[-500:])
if v.get('verdict')!='accepted' or not v['ok'] or any(v.get(k)!=t.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']):
    raise SystemExit(1)
report=v['log']
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',report)
if not m or 'OMA guard: ok' not in report or set(re.split(r',\s*',m[1].strip()))-{'propext','Classical.choice','Quot.sound'}:
    raise SystemExit('Unexpected audit')
PYTHON
  cd "$dest"
  sha256sum check.log lint.log verdict.json tests/{identifier,ancestors.json,lint.json,lineage.json} > checked.sha256
  echo "Verified $id"
}

result=0
for key in "${keys[@]}"; do
  clean_generated || exit 3
  echo "Q7_HF_BEGIN $key $(date -u)"
  set +e
  (one "$key") >"$out/$key.txt" 2>&1
  rc=$?
  set -e
  dest="$out/$key"
  python3 -I - "$key" "$dest" <<'PY'
import pathlib,sys,hashlib,base64,gzip
k,d=sys.argv[1],pathlib.Path(sys.argv[2])
for f in ['checked.sha256','verdict.json','check.log','lint.log','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']:
 p=d/f
 if not p.exists():continue
 b=p.read_bytes();s=base64.b64encode(gzip.compress(b,mtime=0)).decode()
 print('Q7_HF_HASH',k,f,len(b),hashlib.sha256(b).hexdigest(),flush=True)
 for i in range(0,len(s),3000):print('Q7_HF_RECEIPT',k,f,1+i//3000,(len(s)+2999)//3000,s[i:i+3000],flush=True)
PY
  if [[ $rc == 0 ]] && (cd "$dest" && sha256sum --quiet -c checked.sha256); then
    echo "Q7_HF_ACCEPTED $key"
  else
    echo "Q7_HF_UNVERIFIED $key exit=$rc";tail -c 800 "$out/$key.txt";echo;result=1
  fi
done
exit "$result"
