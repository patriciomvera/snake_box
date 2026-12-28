#!/usr/bin/env bash
# Exact complete B H3.H1 source-only candidate; 90-node plan, pilot only unless separately approved.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:$PATH"
[[ $# = 1 ]] || exit 64
batch="$1"
# Provider-exclusive claims; fail closed for HF and both deferred parent groups.
: "${Q7_PROVIDER_CLAIMS:?Need immutable provider claims}"
printf '%s  %s\n' '639293bcb984f7e925884c4ad5cba10938bf000e4ea07d3b5c3b3f32810b0570' "$Q7_PROVIDER_CLAIMS" | sha256sum -c -
mapfile -t keys < <(python3 -I - "$Q7_PROVIDER_CLAIMS" "$batch" <<'CLAIM'
import json,sys
c=json.load(open(sys.argv[1]));g=sys.argv[2]
h=sum(c['hf_groups'].values(),[]);a=sum(c['github_groups'].values(),[]);f=c['final_deferred'];prev=sum(c['previous_hf_groups'].values(),[])
assert c['provider_counts']=={'already_hf_exact':200,'hf_exact':123,'github_exact':187,'deferred':1} and len(set(prev+h+a+f))==511
assert g in ('gh_b_h4h3h2_18a','gh_b_h4h3h2_18b')
full=c['github_groups']['gh_b_h4h3h2_18'];assert full==[f'tripb_h4h3_31_{i:02d}' for i in range(1,9)]
keys=full[:4] if g.endswith('a') else full[4:]
assert len(keys)==4 and not set(keys)&set(prev+h+f)
print(*keys,sep='\n')
CLAIM
)
[[ "${#keys[@]}" -ge 1 && "${#keys[@]}" -le 8 ]] || exit 64
printf 'Q7_PLAN %s %s\n' "$batch" "${keys[*]}"
if [[ ${PLAN_ONLY:-0} == 1 ]]; then exit 0; fi
: "${Q7_LOCAL_PACKAGE:?Need exact staged source package}"
work=$(mktemp -d /tmp/q7-tripb-h4h3-offline.XXXXXXXX)
pkg="$work/pkg";run="$work/run";mkdir -p "$pkg" "$run"
echo "Q7_WORK $work"
cp -a "$Q7_LOCAL_PACKAGE"/. "$pkg"/
(cd "$pkg" && printf '%s  %s\n' 'fe691e351a78b14f9b248a9460653c93d89f6b4f37b929f2648120fed6373af5' SHA256SUMS.offline | sha256sum -c - && sha256sum --quiet -c SHA256SUMS.offline && cp SHA256SUMS.offline SHA256SUMS)
python3 -I - "$pkg" "$batch" "$Q7_PROVIDER_CLAIMS" "${keys[@]}" <<'PYTHON'
import json,pathlib,hashlib,sys
p=pathlib.Path(sys.argv[1]);g=sys.argv[2];claims=json.loads(pathlib.Path(sys.argv[3]).read_bytes());keys=sys.argv[4:];m=json.loads((p/'cases.json').read_bytes());pr=json.loads((p/'SOURCE-PROVENANCE.json').read_bytes())
sha=lambda b:hashlib.sha256(b).hexdigest()
assert pr['checker']=='26b4f6bc54ca49aa93a9f51111849daac01d9519'
assert sha((p/'cases.json').read_bytes())==pr['cases_sha'] and g in ('gh_b_h4h3h2_18a','gh_b_h4h3h2_18b') and (claims['github_groups']['gh_b_h4h3h2_18'][:4] if g.endswith('a') else claims['github_groups']['gh_b_h4h3h2_18'][4:])==keys and len(m)==511 and len(keys)==4
assert set(m)==set().union(*(set(x)for x in pr['groups'].values())) and len({x['target']for x in m.values()})==511
assert all(x['target']not in pr['prior'] for x in m.values())
expected=[]
for k in keys:
 x=m[k]
 h=sha((p/x['file']).read_bytes());assert h==x['sha256']
 line='Q7_LINEAGE '+k+' '+h+' '+' '.join(sha((p/f).read_bytes())for f in x['inputs'])
 assert line in pr['stage_log'];print(line,flush=True)
print('Q7_EXACT_STAGE',g,len(keys),'offline exact ordered source bytes',flush=True)
PYTHON
if [[ ${VERIFY_ONLY:-0} == 1 ]]; then [[ "$work" == /tmp/q7-tripb-h4h3-offline.* ]] || exit 69; rm -rf -- "$work"; exit 0; fi
# Refuse actual checks outside the approved 12GiB cgroup (no swap).
cgroup=$(awk -F: '$1=="0"{print $3}' /proc/self/cgroup)
[[ -n "$cgroup" && -r "/sys/fs/cgroup$cgroup/memory.max" ]] || { echo "Missing cgroup memory cap"; exit 69; }
cap=$(cat "/sys/fs/cgroup$cgroup/memory.max");swap=$(cat "/sys/fs/cgroup$cgroup/memory.swap.max")
[[ "$cap" =~ ^[0-9]+$ && "$cap" -le 12884901888 && "$swap" = 0 ]] || { echo "Expected <=12GiB and zero swap"; exit 69; }
echo "Q7_B_CGROUP cap=$cap swap=$swap"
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
export GIT_HTTP_LOW_SPEED_LIMIT=1024 GIT_HTTP_LOW_SPEED_TIME=120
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

  : "${Q7_LOCAL_OMA:?Need offline reconstructed exact upstream OMA}"
  cp -a "$Q7_LOCAL_OMA" "$oma"
  test "$(git -C "$oma" rev-parse HEAD)" = "$OMA_LINT_BASE"
  test -z "$(git -C "$oma" status --porcelain)"
  while read -r blob digest f; do
    test "$(git -C "$oma" rev-parse "HEAD:$f")" = "$blob"
    printf '%s  %s\n' "$digest" "$oma/$f" | sha256sum --quiet -c -
  done < "$pkg/oma-objects.txt"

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
  /usr/bin/time -v -o "$dest/metrics.txt" bash tools/oma.sh check "$id" 2>&1 | tee "$dest/check.log" || rc=$?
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
  sha256sum check.log lint.log verdict.json metrics.txt tests/{identifier,ancestors.json,lint.json,lineage.json} > checked.sha256
  echo "Verified $id"
}

result=0
for key in "${keys[@]}"; do
  clean_generated || exit 3
  echo "Q7_B_BEGIN $key $(date -u)"
  set +e
  (one "$key") >"$out/$key.txt" 2>&1
  rc=$?
  set -e
  dest="$out/$key"
  python3 -I - "$key" "$dest" <<'PY'
import pathlib,sys,hashlib,base64,gzip
k,d=sys.argv[1],pathlib.Path(sys.argv[2])
for f in ['checked.sha256','verdict.json','check.log','lint.log','metrics.txt','tests/identifier','tests/ancestors.json','tests/lint.json','tests/lineage.json']:
 p=d/f
 if not p.exists():continue
 b=p.read_bytes();s=base64.b64encode(gzip.compress(b,mtime=0)).decode()
 print('Q7_B_HASH',k,f,len(b),hashlib.sha256(b).hexdigest(),flush=True)
 for i in range(0,len(s),3000):print('Q7_B_RECEIPT',k,f,1+i//3000,(len(s)+2999)//3000,s[i:i+3000],flush=True)
PY
  if [[ $rc == 0 ]] && (cd "$dest" && sha256sum --quiet -c checked.sha256); then
    echo "Q7_B_ACCEPTED $key"
  else
    echo "Q7_B_UNVERIFIED $key exit=$rc";tail -c 800 "$out/$key.txt";echo;result=1
  fi
done
exit "$result"
