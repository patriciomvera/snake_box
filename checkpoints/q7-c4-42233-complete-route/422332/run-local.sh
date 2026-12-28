#!/usr/bin/env bash
# Only public pinned C4 422 sources. No job dispatch or submission.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACEHUB_API_TOKEN GIT_ASKPASS SSH_ASKPASS OMA_PREVIEW_KEY
export GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:$PATH"
case "${1:-}" in
  42213|42222|42223|42224|42232|42233|42234|422411|422412|422413|422414) shard=$1; shift ;;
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
[[ "${keys[*]}" == "odd4_delivery4223321 odd4_delivery42233211 odd4_delivery422332111 odd4_delivery4223321111 odd4_delivery4223321112 odd4_delivery42233211121 odd4_delivery42233211122 odd4_delivery42233211123" ||
   "${keys[*]}" == "odd4_delivery422332112 odd4_delivery42233212" ||
   "${keys[*]}" == "odd4_delivery4223322 odd4_delivery42233221 odd4_delivery42233222" ||
   "${keys[*]}" == "odd4_delivery4223323 odd4_delivery42233231 odd4_delivery422332311 odd4_delivery4223323111 odd4_delivery42233231111 odd4_delivery42233231112 odd4_delivery422332311121 odd4_delivery422332311122" ||
   "${keys[*]}" == "odd4_delivery42233231113 odd4_delivery42233231114 odd4_delivery4223323112 odd4_delivery42233231121 odd4_delivery422332311211 odd4_delivery422332311212 odd4_delivery42233231122 odd4_delivery422332311221" ||
   "${keys[*]}" == "odd4_delivery422332311222 odd4_delivery4223323112221 odd4_delivery4223323112222 odd4_delivery422332311223 odd4_delivery42233231123 odd4_delivery422332311231 odd4_delivery422332311232 odd4_delivery42233231124" ||
   "${keys[*]}" == "odd4_delivery422332311241 odd4_delivery422332311242 odd4_delivery422332312 odd4_delivery4223323121 odd4_delivery4223323122 odd4_delivery42233231221 odd4_delivery42233231222 odd4_delivery42233232" ||
   "${keys[*]}" == "odd4_delivery422332321 odd4_delivery4223323211 odd4_delivery42233232111 odd4_delivery422332321111 odd4_delivery4223323211111 odd4_delivery4223323211112 odd4_delivery422332321112 odd4_delivery422332321113" ||
   "${keys[*]}" == "odd4_delivery4223323211131 odd4_delivery42233232111311 odd4_delivery42233232111312 odd4_delivery422332321113121 odd4_delivery4223323211131211 odd4_delivery4223323211131212 odd4_delivery422332321113122 odd4_delivery422332321113123" ||
   "${keys[*]}" == "odd4_delivery42233232111313 odd4_delivery422332321113131 odd4_delivery4223323211131311 odd4_delivery4223323211131312 odd4_delivery4223323211131313 odd4_delivery4223323211131314 odd4_delivery422332321113132 odd4_delivery4223323211131321" ||
   "${keys[*]}" == "odd4_delivery4223323211131322 odd4_delivery422332321113133 odd4_delivery4223323211132 odd4_delivery42233232111321 odd4_delivery42233232111322 odd4_delivery422332321113221 odd4_delivery422332321113222 odd4_delivery422332321113223" ||
   "${keys[*]}" == "odd4_delivery42233232111323 odd4_delivery422332321113231 odd4_delivery422332321113232 odd4_delivery42233232111324 odd4_delivery4223323211133 odd4_delivery42233232111331 odd4_delivery42233232111332 odd4_delivery42233232111333" ||
   "${keys[*]}" == "odd4_delivery4223323211134 odd4_delivery422332321114 odd4_delivery4223323211141 odd4_delivery4223323211142 odd4_delivery4223323211143 odd4_delivery4223323211144 odd4_delivery42233232111441 odd4_delivery42233232111442" ||
   "${keys[*]}" == "odd4_delivery42233232111443 odd4_delivery42233232112 odd4_delivery422332321121 odd4_delivery4223323211211 odd4_delivery4223323211212 odd4_delivery42233232112121 odd4_delivery422332321121211 odd4_delivery422332321121212" ||
   "${keys[*]}" == "odd4_delivery42233232112122 odd4_delivery42233232112123 odd4_delivery4223323211213 odd4_delivery42233232112131 odd4_delivery42233232112132 odd4_delivery4223323211214 odd4_delivery422332321122 odd4_delivery422332321123" ||
   "${keys[*]}" == "odd4_delivery422332321124 odd4_delivery42233232113 odd4_delivery422332321131 odd4_delivery4223323211311 odd4_delivery4223323211312 odd4_delivery4223323211313 odd4_delivery422332321132 odd4_delivery4223323211321" ||
   "${keys[*]}" == "odd4_delivery4223323211322 odd4_delivery422332321133 odd4_delivery42233232114 odd4_delivery422332321141 odd4_delivery4223323211411 odd4_delivery4223323211412 odd4_delivery4223323211413 odd4_delivery422332321142" ||
   "${keys[*]}" == "odd4_delivery422332321143 odd4_delivery4223323212 odd4_delivery42233232121 odd4_delivery42233232122 odd4_delivery42233232123 odd4_delivery422332321231 odd4_delivery422332321232 odd4_delivery422332322" ||
   "${keys[*]}" == "odd4_delivery4223323221 odd4_delivery42233232211 odd4_delivery422332322111 odd4_delivery422332322112 odd4_delivery422332322113 odd4_delivery42233232212 odd4_delivery422332322121 odd4_delivery422332322122" ||
   "${keys[*]}" == "odd4_delivery422332322123 odd4_delivery4223323221231 odd4_delivery4223323221232 odd4_delivery42233232213 odd4_delivery4223323222 odd4_delivery42233232221 odd4_delivery42233232222" ||
   "${keys[*]}" == "odd4_delivery4223324 odd4_delivery42233241 odd4_delivery42233242 odd4_delivery422332421 odd4_delivery4223324211 odd4_delivery42233242111 odd4_delivery42233242112 odd4_delivery4223324212" ||
   "${keys[*]}" == "odd4_delivery422332422" ||
   "${keys[*]}" == "odd4_delivery422332" ]] || exit 64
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
assert group=="42233"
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
