#!/usr/bin/env bash
# Only public pinned C4 422 sources. No job dispatch or submission.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:$PATH"
case "${1:-}" in
  422124|42213|42222|42223|42224|42232|42233|42234|422411|422412|422413|422414) shard=$1; shift ;;
  *) exit 64;;
esac
(( $#>=1 && $#<=8 )) || exit 64
declare -A keep=()
assigned=()
for k; do
 k=${k#odd4_delivery}
 [[ $k =~ ^[1-4]+$ && $k == "$shard"* && ! -v keep[$k] ]] || exit 64
 keep[$k]=1
 assigned+=("$k")
done
keys=("${assigned[@]/#/odd4_delivery}")
[[ "${keys[*]}" == "odd4_delivery422124411 odd4_delivery4221244111 odd4_delivery42212441111 odd4_delivery42212441112 odd4_delivery4221244112 odd4_delivery422124412" ||
   "${keys[*]}" == "odd4_delivery42212442" ||
   "${keys[*]}" == "odd4_delivery422124431 odd4_delivery4221244311 odd4_delivery42212443111 odd4_delivery422124431111 odd4_delivery422124431112 odd4_delivery4221244311121 odd4_delivery4221244311122" ||
   "${keys[*]}" == "odd4_delivery42212443112 odd4_delivery4221244312 odd4_delivery422124432" ||
   "${keys[*]}" == "odd4_delivery422124441 odd4_delivery4221244411 odd4_delivery42212444111 odd4_delivery422124441111 odd4_delivery4221244411111 odd4_delivery4221244411112 odd4_delivery42212444111121" ||
   "${keys[*]}" == "odd4_delivery422124441111211 odd4_delivery422124441111212 odd4_delivery42212444111122 odd4_delivery422124441112 odd4_delivery4221244411121 odd4_delivery4221244411122 odd4_delivery42212444111221 odd4_delivery422124441112211" ||
   "${keys[*]}" == "odd4_delivery422124441112212 odd4_delivery42212444111222 odd4_delivery42212444112 odd4_delivery4221244412 odd4_delivery422124442 odd4_delivery4221244421 odd4_delivery42212444211 odd4_delivery422124442111" ||
   "${keys[*]}" == "odd4_delivery4221244421111 odd4_delivery42212444211111 odd4_delivery422124442111111 odd4_delivery4221244421111111 odd4_delivery42212444211111111 odd4_delivery42212444211111112 odd4_delivery422124442111111121 odd4_delivery4221244421111111211" ||
   "${keys[*]}" == "odd4_delivery4221244421111111212 odd4_delivery422124442111111122 odd4_delivery4221244421111112 odd4_delivery42212444211111121 odd4_delivery42212444211111122 odd4_delivery422124442111112 odd4_delivery4221244421111121 odd4_delivery42212444211111211" ||
   "${keys[*]}" == "odd4_delivery422124442111112111 odd4_delivery4221244421111121111 odd4_delivery42212444211111211111 odd4_delivery42212444211111211112 odd4_delivery422124442111112111121 odd4_delivery4221244421111121111211 odd4_delivery4221244421111121111212 odd4_delivery42212444211111211112121" ||
   "${keys[*]}" == "odd4_delivery422124442111112111121211 odd4_delivery4221244421111121111212111 odd4_delivery4221244421111121111212112 odd4_delivery42212444211111211112121121 odd4_delivery42212444211111211112121122 odd4_delivery422124442111112111121212 odd4_delivery42212444211111211112122 odd4_delivery422124442111112111122" ||
   "${keys[*]}" == "odd4_delivery4221244421111121112 odd4_delivery42212444211111211121 odd4_delivery422124442111112111211 odd4_delivery4221244421111121112111 odd4_delivery42212444211111211121111 odd4_delivery422124442111112111211111 odd4_delivery422124442111112111211112 odd4_delivery4221244421111121112111121" ||
   "${keys[*]}" == "odd4_delivery42212444211111211121111211 odd4_delivery422124442111112111211112111 odd4_delivery422124442111112111211112112 odd4_delivery4221244421111121112111121121 odd4_delivery4221244421111121112111121122 odd4_delivery42212444211111211121111212 odd4_delivery4221244421111121112111122 odd4_delivery42212444211111211121112" ||
   "${keys[*]}" == "odd4_delivery4221244421111121112112 odd4_delivery422124442111112111212 odd4_delivery42212444211111211122 odd4_delivery422124442111112112 odd4_delivery4221244421111121121 odd4_delivery42212444211111211211 odd4_delivery422124442111112112111 odd4_delivery4221244421111121121111" ||
   "${keys[*]}" == "odd4_delivery4221244421111121121112 odd4_delivery422124442111112112112 odd4_delivery42212444211111211212 odd4_delivery4221244421111121122 odd4_delivery42212444211111211221 odd4_delivery42212444211111211222 odd4_delivery42212444211111212 odd4_delivery422124442111112121" ||
   "${keys[*]}" == "odd4_delivery4221244421111121211 odd4_delivery4221244421111121212 odd4_delivery42212444211111212121 odd4_delivery422124442111112121211 odd4_delivery4221244421111121212111 odd4_delivery4221244421111121212112 odd4_delivery422124442111112121212 odd4_delivery42212444211111212122" ||
   "${keys[*]}" == "odd4_delivery422124442111112122 odd4_delivery4221244421111121221 odd4_delivery42212444211111212211 odd4_delivery422124442111112122111 odd4_delivery422124442111112122112 odd4_delivery42212444211111212212 odd4_delivery4221244421111121222 odd4_delivery4221244421111122" ||
   "${keys[*]}" == "odd4_delivery42212444211112 odd4_delivery422124442111121 odd4_delivery4221244421111211 odd4_delivery4221244421111212 odd4_delivery42212444211112121 odd4_delivery422124442111121211 odd4_delivery4221244421111212111 odd4_delivery42212444211112121111" ||
   "${keys[*]}" == "odd4_delivery422124442111121211111 odd4_delivery4221244421111212111111 odd4_delivery4221244421111212111112 odd4_delivery42212444211112121111121 odd4_delivery42212444211112121111122 odd4_delivery422124442111121211112 odd4_delivery42212444211112121112 odd4_delivery422124442111121211121" ||
   "${keys[*]}" == "odd4_delivery4221244421111212111211 odd4_delivery4221244421111212111212 odd4_delivery422124442111121211122 odd4_delivery4221244421111212112 odd4_delivery42212444211112121121 odd4_delivery42212444211112121122 odd4_delivery422124442111121212 odd4_delivery42212444211112122" ||
   "${keys[*]}" == "odd4_delivery422124442111122 odd4_delivery4221244421111221 odd4_delivery42212444211112211 odd4_delivery422124442111122111 odd4_delivery422124442111122112 odd4_delivery4221244421111221121 odd4_delivery42212444211112211211 odd4_delivery422124442111122112111" ||
   "${keys[*]}" == "odd4_delivery422124442111122112112 odd4_delivery42212444211112211212 odd4_delivery4221244421111221122 odd4_delivery42212444211112212 odd4_delivery422124442111122121 odd4_delivery422124442111122122 odd4_delivery4221244421111222 odd4_delivery42212444211112221" ||
   "${keys[*]}" == "odd4_delivery422124442111122211 odd4_delivery422124442111122212 odd4_delivery42212444211112222 odd4_delivery422124442111122221 odd4_delivery4221244421111222211 odd4_delivery4221244421111222212 odd4_delivery422124442111122222 odd4_delivery4221244421112" ||
   "${keys[*]}" == "odd4_delivery42212444211121 odd4_delivery422124442111211 odd4_delivery4221244421112111 odd4_delivery4221244421112112 odd4_delivery422124442111212 odd4_delivery42212444211122 odd4_delivery422124442112 odd4_delivery4221244421121" ||
   "${keys[*]}" == "odd4_delivery42212444211211 odd4_delivery422124442112111 odd4_delivery4221244421121111 odd4_delivery42212444211211111 odd4_delivery422124442112111111 odd4_delivery422124442112111112 odd4_delivery42212444211211112 odd4_delivery4221244421121112" ||
   "${keys[*]}" == "odd4_delivery42212444211211121 odd4_delivery422124442112111211 odd4_delivery4221244421121112111 odd4_delivery42212444211211121111 odd4_delivery42212444211211121112 odd4_delivery4221244421121112112 odd4_delivery422124442112111212 odd4_delivery42212444211211122" ||
   "${keys[*]}" == "odd4_delivery422124442112112 odd4_delivery42212444211212 odd4_delivery422124442112121 odd4_delivery422124442112122 odd4_delivery4221244421122 odd4_delivery42212444212 odd4_delivery422124442121 odd4_delivery4221244421211" ||
   "${keys[*]}" == "odd4_delivery4221244421212 odd4_delivery42212444212121 odd4_delivery42212444212122 odd4_delivery422124442122 odd4_delivery4221244422 odd4_delivery42212444221 odd4_delivery422124442211 odd4_delivery4221244422111" ||
   "${keys[*]}" == "odd4_delivery4221244422112 odd4_delivery422124442212 odd4_delivery42212444222" ||
   "${keys[*]}" == "odd4_delivery42212441" ||
   "${keys[*]}" == "odd4_delivery42212443" ||
   "${keys[*]}" == "odd4_delivery42212444" ||
   "${keys[*]}" == "odd4_delivery4221244" ]] || exit 64
printf 'Q7_PLAN %s %s\n' "$shard" "${keys[*]}"
if [[ ${PLAN_ONLY:-0} == 1 ]]; then exit 0; fi
work=$(mktemp -d /tmp/q7-odd422.XXXXXXXX)
pkg="$work/pkg";run="$work/run";mkdir -p "$pkg" "$run"
echo "HF WORK $work"
# Transport only: immutable sparse package checkout verified byte-for-byte.
test -n "${Q7_LOCAL_PACKAGE:-}" && test -d "$Q7_LOCAL_PACKAGE"
python3 -I - "$pkg" "$Q7_LOCAL_PACKAGE" "$shard" "${keys[@]}" <<'PY'
import hashlib,json,pathlib,sys
pkg=pathlib.Path(sys.argv[1]);src=pathlib.Path(sys.argv[2]);group=sys.argv[3];keys=sys.argv[4:]
assert group=="422124"
pins={p:h for h,p in (line.split() for line in (src/'SHA256SUMS').read_text().splitlines())}
assert hashlib.sha256((src/'SHA256SUMS').read_bytes()).hexdigest()==(src/'SHA256SUMS.sha256').read_text().split()[0]
cases=json.loads((src/'cases.json').read_text());plan=json.loads((src/'EXACT-PLAN.json').read_text())
assert set(cases)==set(plan["cases"]) and len(set(keys))==len(keys)
assert plan["source"]=="7d923865ba31ab4b2c13bf9c09027958fac3e0a2"
assert plan["checker"]=="26b4f6bc54ca49aa93a9f51111849daac01d9519"
files={p for p in pins if '/' not in p}
for k in keys:
 c=cases[k];n=plan["cases"][k]
 assert c['sha256']==pins[c['file']]==n["source_sha256"] and c["subgoals"]==n["children"]
 h=hashlib.sha256(bytes.fromhex(pins[c['inputs'][0]])+bytes.fromhex(pins[c['inputs'][1]])).digest()
 for f in [*c['inputs'][2:],c['file']]:h=hashlib.sha256(h+bytes.fromhex(pins[f])).digest()
 assert h.hex()==n["ordered_chain_digest"]
 files.update([c['file'],*c['inputs']])
 print('Q7_LINEAGE',k,c['sha256'],*[pins[p] for p in c['inputs']],flush=True)
for p in sorted(files):
 f=src/p;d=pkg/p;d.parent.mkdir(parents=True,exist_ok=True);b=f.read_bytes()
 assert hashlib.sha256(b).hexdigest()==pins[p],p
 d.write_bytes(b)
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

# Exact pre-checked local OMA checkout; no raw blob requests in this transport adapter.
test -n "${Q7_LOCAL_OMA:-}" && test -d "$Q7_LOCAL_OMA/.git"
test "$(git -C "$Q7_LOCAL_OMA" rev-parse HEAD)" = "$OMA_LINT_BASE"
test -z "$(git -C "$Q7_LOCAL_OMA" status --porcelain)"
while read -r blob checksum name; do
  test "$(git -C "$Q7_LOCAL_OMA" rev-parse "$OMA_LINT_BASE:$name")" = "$blob"
  test "$(git -C "$Q7_LOCAL_OMA" hash-object "$Q7_LOCAL_OMA/$name")" = "$blob"
  printf '%s  %s\n' "$checksum" "$Q7_LOCAL_OMA/$name" | sha256sum --quiet -c -
done < "$pkg/oma-objects.txt"
cp -a "$Q7_LOCAL_OMA" "$oma"
test "$(git -C "$oma" rev-parse HEAD)" = "$OMA_LINT_BASE"
test -z "$(git -C "$oma" status --porcelain)"
echo 'Verified exact local OMA checkout and all 15 pinned public objects'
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
