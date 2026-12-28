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
[[ "${keys[*]}" == "odd4_delivery42241311 odd4_delivery42241312 odd4_delivery422413121 odd4_delivery422413122 odd4_delivery4224131221 odd4_delivery42241312211 odd4_delivery422413122111 odd4_delivery4224131221111" ||
   "${keys[*]}" == "odd4_delivery42241312211111 odd4_delivery422413122111111 odd4_delivery422413122111112 odd4_delivery422413122111113 odd4_delivery4224131221111131 odd4_delivery4224131221111132 odd4_delivery42241312211111321 odd4_delivery42241312211111322" ||
   "${keys[*]}" == "odd4_delivery4224131221111133 odd4_delivery4224131221111134 odd4_delivery422413122111114 odd4_delivery4224131221111141 odd4_delivery42241312211111411 odd4_delivery42241312211111412 odd4_delivery4224131221111142 odd4_delivery42241312211111421" ||
   "${keys[*]}" == "odd4_delivery42241312211111422 odd4_delivery4224131221111143 odd4_delivery4224131221111144 odd4_delivery42241312211112 odd4_delivery42241312211113 odd4_delivery422413122111131 odd4_delivery4224131221111311" ||
   "${keys[*]}" == "odd4_delivery4224131221111312 odd4_delivery422413122111132 odd4_delivery422413122111133 odd4_delivery4224131221111331 odd4_delivery4224131221111332 odd4_delivery4224131221111333 odd4_delivery422413122111134" ||
   "${keys[*]}" == "odd4_delivery42241312211114 odd4_delivery4224131221112 odd4_delivery42241312211121 odd4_delivery42241312211122 odd4_delivery422413122111221 odd4_delivery4224131221112211 odd4_delivery4224131221112212" ||
   "${keys[*]}" == "odd4_delivery4224131221112213 odd4_delivery422413122111222 odd4_delivery422413122111223 odd4_delivery42241312211123 odd4_delivery422413122111231 odd4_delivery422413122111232 odd4_delivery4224131221112321 odd4_delivery4224131221112322" ||
   "${keys[*]}" == "odd4_delivery42241312211123221 odd4_delivery42241312211123222 odd4_delivery4224131221112323 odd4_delivery4224131221112324" ||
   "${keys[*]}" == "odd4_delivery422413122111233 odd4_delivery42241312211124 odd4_delivery4224131221113 odd4_delivery42241312211131 odd4_delivery422413122111311 odd4_delivery422413122111312" ||
   "${keys[*]}" == "odd4_delivery42241312211132 odd4_delivery42241312211133 odd4_delivery4224131221114 odd4_delivery42241312211141 odd4_delivery422413122111411 odd4_delivery422413122111412 odd4_delivery42241312211142 odd4_delivery42241312211143" ||
   "${keys[*]}" == "odd4_delivery422413122111431 odd4_delivery422413122111432 odd4_delivery42241312211144 odd4_delivery422413122112 odd4_delivery4224131221121 odd4_delivery42241312211211 odd4_delivery42241312211212" ||
   "${keys[*]}" == "odd4_delivery42241312211213 odd4_delivery4224131221122 odd4_delivery4224131221123 odd4_delivery42241312211231 odd4_delivery42241312211232 odd4_delivery42241312211233 odd4_delivery42241312211234 odd4_delivery4224131221124" ||
   "${keys[*]}" == "odd4_delivery42241312211241 odd4_delivery42241312211242 odd4_delivery422413122113 odd4_delivery4224131221131 odd4_delivery4224131221132 odd4_delivery42241312211321 odd4_delivery42241312211322" ||
   "${keys[*]}" == "odd4_delivery42241312211323 odd4_delivery42241312211324 odd4_delivery4224131221133 odd4_delivery42241312211331 odd4_delivery422413122113311 odd4_delivery422413122113312" ||
   "${keys[*]}" == "odd4_delivery42241312211332 odd4_delivery42241312211333 odd4_delivery422413122113331 odd4_delivery422413122113332 odd4_delivery422413122113333 odd4_delivery42241312211334 odd4_delivery4224131221134 odd4_delivery422413122114" ||
   "${keys[*]}" == "odd4_delivery4224131221141 odd4_delivery4224131221142 odd4_delivery4224131221143 odd4_delivery42241312212 odd4_delivery422413122121 odd4_delivery4224131221211 odd4_delivery4224131221212" ||
   "${keys[*]}" == "odd4_delivery4224131221213 odd4_delivery422413122122 odd4_delivery4224131221221 odd4_delivery4224131221222 odd4_delivery4224131221223" ||
   "${keys[*]}" == "odd4_delivery422413122123 odd4_delivery422413122124 odd4_delivery42241312213 odd4_delivery422413122131 odd4_delivery4224131221311 odd4_delivery42241312213111 odd4_delivery42241312213112 odd4_delivery422413122131121" ||
   "${keys[*]}" == "odd4_delivery422413122131122 odd4_delivery422413122131123 odd4_delivery42241312213113 odd4_delivery4224131221312 odd4_delivery42241312213121 odd4_delivery42241312213122 odd4_delivery422413122131221 odd4_delivery422413122131222" ||
   "${keys[*]}" == "odd4_delivery42241312213123 odd4_delivery4224131221313 odd4_delivery42241312213131 odd4_delivery42241312213132 odd4_delivery422413122131321 odd4_delivery422413122131322 odd4_delivery42241312213133 odd4_delivery4224131221314" ||
   "${keys[*]}" == "odd4_delivery422413122132 odd4_delivery4224131221321 odd4_delivery42241312213211 odd4_delivery42241312213212 odd4_delivery42241312213213 odd4_delivery4224131221322 odd4_delivery4224131221323" ||
   "${keys[*]}" == "odd4_delivery422413122133 odd4_delivery422413122134 odd4_delivery42241312214 odd4_delivery422413122141 odd4_delivery422413122142 odd4_delivery4224131222 odd4_delivery42241312221 odd4_delivery422413122211" ||
   "${keys[*]}" == "odd4_delivery4224131222111 odd4_delivery4224131222112 odd4_delivery42241312221121 odd4_delivery42241312221122 odd4_delivery4224131222113 odd4_delivery42241312221131 odd4_delivery42241312221132" ||
   "${keys[*]}" == "odd4_delivery42241312221133 odd4_delivery4224131222114 odd4_delivery422413122212 odd4_delivery422413122213 odd4_delivery4224131222131 odd4_delivery4224131222132 odd4_delivery4224131222133 odd4_delivery422413122214" ||
   "${keys[*]}" == "odd4_delivery42241312222 odd4_delivery422413122221 odd4_delivery422413122222 odd4_delivery4224131222221 odd4_delivery4224131222222 odd4_delivery422413122223 odd4_delivery42241312223 odd4_delivery42241312224" ||
   "${keys[*]}" == "odd4_delivery42241313 odd4_delivery422413131 odd4_delivery4224131311 odd4_delivery42241313111 odd4_delivery422413131111 odd4_delivery422413131112 odd4_delivery4224131311121 odd4_delivery4224131311122" ||
   "${keys[*]}" == "odd4_delivery4224131311123 odd4_delivery422413131113 odd4_delivery42241313112 odd4_delivery422413131121 odd4_delivery422413131122 odd4_delivery422413131123" ||
   "${keys[*]}" == "odd4_delivery42241313113 odd4_delivery4224131312 odd4_delivery422413132 odd4_delivery42241314 odd4_delivery422413141 odd4_delivery422413142 odd4_delivery4224131421 odd4_delivery42241314211" ||
   "${keys[*]}" == "odd4_delivery422413142111 odd4_delivery4224131421111 odd4_delivery42241314211111 odd4_delivery422413142111111 odd4_delivery422413142111112 odd4_delivery4224131421111121 odd4_delivery4224131421111122 odd4_delivery42241314211111221" ||
   "${keys[*]}" == "odd4_delivery422413142111112211 odd4_delivery422413142111112212 odd4_delivery42241314211111222 odd4_delivery42241314211111223 odd4_delivery42241314211111224 odd4_delivery4224131421111123 odd4_delivery42241314211111231" ||
   "${keys[*]}" == "odd4_delivery42241314211111232 odd4_delivery42241314211111233 odd4_delivery4224131421111124 odd4_delivery422413142111113 odd4_delivery422413142111114 odd4_delivery4224131421111141 odd4_delivery4224131421111142 odd4_delivery42241314211111421" ||
   "${keys[*]}" == "odd4_delivery42241314211111422 odd4_delivery42241314211111423 odd4_delivery42241314211111424 odd4_delivery4224131421111143 odd4_delivery4224131421111144 odd4_delivery42241314211111441 odd4_delivery42241314211111442 odd4_delivery42241314211111443" ||
   "${keys[*]}" == "odd4_delivery42241314211112 odd4_delivery422413142111121 odd4_delivery4224131421111211 odd4_delivery4224131421111212 odd4_delivery422413142111122 odd4_delivery422413142111123 odd4_delivery42241314211113 odd4_delivery422413142111131" ||
   "${keys[*]}" == "odd4_delivery4224131421111311 odd4_delivery4224131421111312 odd4_delivery42241314211113121 odd4_delivery42241314211113122 odd4_delivery42241314211113123 odd4_delivery4224131421111313 odd4_delivery42241314211113131 odd4_delivery42241314211113132" ||
   "${keys[*]}" == "odd4_delivery422413142111131321 odd4_delivery422413142111131322 odd4_delivery422413142111131323 odd4_delivery42241314211113133 odd4_delivery422413142111132 odd4_delivery422413142111133" ||
   "${keys[*]}" == "odd4_delivery4224131421111331 odd4_delivery4224131421111332 odd4_delivery4224131421111333 odd4_delivery42241314211113331 odd4_delivery42241314211113332 odd4_delivery42241314211113333 odd4_delivery422413142111134 odd4_delivery42241314211114" ||
   "${keys[*]}" == "odd4_delivery422413142111141 odd4_delivery422413142111142 odd4_delivery422413142111143 odd4_delivery4224131421111431 odd4_delivery4224131421111432 odd4_delivery42241314211114321 odd4_delivery42241314211114322 odd4_delivery4224131421111433" ||
   "${keys[*]}" == "odd4_delivery4224131421112 odd4_delivery42241314211121 odd4_delivery422413142111211 odd4_delivery422413142111212 odd4_delivery422413142111213 odd4_delivery4224131421112131 odd4_delivery4224131421112132 odd4_delivery42241314211122" ||
   "${keys[*]}" == "odd4_delivery422413142111221 odd4_delivery422413142111222 odd4_delivery42241314211123 odd4_delivery422413142111231 odd4_delivery422413142111232" ||
   "${keys[*]}" == "odd4_delivery42241314211124 odd4_delivery4224131421113 odd4_delivery4224131421114 odd4_delivery422413142112 odd4_delivery4224131421121 odd4_delivery42241314211211 odd4_delivery422413142112111 odd4_delivery422413142112112" ||
   "${keys[*]}" == "odd4_delivery422413142112113 odd4_delivery42241314211212 odd4_delivery42241314211213 odd4_delivery4224131421122 odd4_delivery4224131421123 odd4_delivery42241314211231 odd4_delivery42241314211232 odd4_delivery422413142112321" ||
   "${keys[*]}" == "odd4_delivery422413142112322 odd4_delivery42241314211233 odd4_delivery4224131421124 odd4_delivery42241314211241 odd4_delivery42241314211242 odd4_delivery42241314211243 odd4_delivery422413142113" ||
   "${keys[*]}" == "odd4_delivery4224131421131 odd4_delivery4224131421132 odd4_delivery4224131421133 odd4_delivery422413142114 odd4_delivery42241314212" ||
   "${keys[*]}" == "odd4_delivery422413142121 odd4_delivery422413142122 odd4_delivery422413142123 odd4_delivery42241314213 odd4_delivery422413142131 odd4_delivery4224131421311 odd4_delivery4224131421312 odd4_delivery42241314213121" ||
   "${keys[*]}" == "odd4_delivery42241314213122 odd4_delivery4224131421313 odd4_delivery422413142132 odd4_delivery422413142133 odd4_delivery4224131421331 odd4_delivery4224131421332 odd4_delivery422413142134 odd4_delivery42241314214" ||
   "${keys[*]}" == "odd4_delivery422413142141 odd4_delivery422413142142 odd4_delivery4224131422 odd4_delivery42241314221 odd4_delivery422413142211 odd4_delivery4224131422111 odd4_delivery4224131422112 odd4_delivery4224131422113" ||
   "${keys[*]}" == "odd4_delivery422413142212 odd4_delivery4224131422121 odd4_delivery4224131422122 odd4_delivery42241314221221 odd4_delivery42241314221222 odd4_delivery42241314221223 odd4_delivery42241314221224" ||
   "${keys[*]}" == "odd4_delivery4224131422123 odd4_delivery422413142213 odd4_delivery422413142214 odd4_delivery4224131422141 odd4_delivery4224131422142 odd4_delivery4224131422143 odd4_delivery42241314221431 odd4_delivery42241314221432" ||
   "${keys[*]}" == "odd4_delivery42241314222 odd4_delivery42241314223 odd4_delivery42241314224" ||
   "${keys[*]}" == "odd4_delivery4224131" ]] || exit 64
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
assert group=="422413"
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
