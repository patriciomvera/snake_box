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
(( $#>=1 && $#<=16 )) || exit 64
declare -A keep=()
assigned=()
for k; do
 k=${k#odd4_delivery}
 [[ $k =~ ^[1-4]+$ && $k == "$shard"* && ! -v keep[$k] ]] || exit 64
 keep[$k]=1
 assigned+=("$k")
done
keys=("${assigned[@]/#/odd4_delivery}")
[[ "${keys[*]}" == "odd4_delivery4224124421111112411 odd4_delivery4224124421111112412 odd4_delivery422412442111111241 odd4_delivery4224124421111112421 odd4_delivery4224124421111112422 odd4_delivery4224124421111112423 odd4_delivery422412442111111242 odd4_delivery4224124421111112431 odd4_delivery4224124421111112432 odd4_delivery422412442111111243" || "${keys[*]}" == "odd4_delivery4224124421111112441 odd4_delivery4224124421111112442 odd4_delivery422412442111111244" || "${keys[*]}" == "odd4_delivery422412442111111211 odd4_delivery422412442111111212 odd4_delivery42241244211111121 odd4_delivery42241244211111122 odd4_delivery4224124421111112311 odd4_delivery4224124421111112312 odd4_delivery422412442111111231 odd4_delivery422412442111111232 odd4_delivery422412442111111233 odd4_delivery42241244211111123" || "${keys[*]}" == "odd4_delivery4224124421111111 odd4_delivery42241244211111131 odd4_delivery422412442111111321 odd4_delivery422412442111111322 odd4_delivery422412442111111323 odd4_delivery42241244211111132 odd4_delivery42241244211111133 odd4_delivery422412442111111341 odd4_delivery422412442111111342 odd4_delivery422412442111111343 odd4_delivery42241244211111134 odd4_delivery4224124421111113" || "${keys[*]}" == "odd4_delivery422412442111112121 odd4_delivery4224124421111121221 odd4_delivery42241244211111212221 odd4_delivery42241244211111212222 odd4_delivery42241244211111212223 odd4_delivery4224124421111121222 odd4_delivery4224124421111121223 odd4_delivery422412442111112122 odd4_delivery422412442111112123 odd4_delivery4224124421111121241 odd4_delivery4224124421111121242 odd4_delivery422412442111112124" || "${keys[*]}" == "odd4_delivery42241244211111211 odd4_delivery422412442111112131 odd4_delivery4224124421111121321 odd4_delivery4224124421111121322 odd4_delivery422412442111112132 odd4_delivery422412442111112133 odd4_delivery42241244211111213" || "${keys[*]}" == "odd4_delivery42241244211111221 odd4_delivery42241244211111222 odd4_delivery4224124421111122 odd4_delivery42241244211111231 odd4_delivery42241244211111232 odd4_delivery42241244211111233 odd4_delivery4224124421111123 odd4_delivery4224124421111124" || "${keys[*]}" == "odd4_delivery42241244211111311 odd4_delivery42241244211111312 odd4_delivery422412442111113131 odd4_delivery422412442111113132 odd4_delivery422412442111113133 odd4_delivery42241244211111313 odd4_delivery422412442111113141 odd4_delivery422412442111113142 odd4_delivery422412442111113143 odd4_delivery42241244211111314 odd4_delivery4224124421111131" || "${keys[*]}" == "odd4_delivery42241244211111321 odd4_delivery42241244211111322 odd4_delivery42241244211111323 odd4_delivery42241244211111324 odd4_delivery4224124421111132 odd4_delivery4224124421111133" || "${keys[*]}" == "odd4_delivery422412442111114" || "${keys[*]}" == "odd4_delivery422412442111121 odd4_delivery422412442111122 odd4_delivery422412442111123 odd4_delivery42241244211112" || "${keys[*]}" == "odd4_delivery422412442111141" || "${keys[*]}" == "odd4_delivery42241244211114211 odd4_delivery422412442111142121 odd4_delivery422412442111142122 odd4_delivery42241244211114212 odd4_delivery422412442111142131 odd4_delivery422412442111142132 odd4_delivery422412442111142133 odd4_delivery42241244211114213 odd4_delivery4224124421111421 odd4_delivery4224124421111422 odd4_delivery4224124421111423 odd4_delivery422412442111142" || "${keys[*]}" == "odd4_delivery4224124421111431 odd4_delivery4224124421111432 odd4_delivery42241244211114331 odd4_delivery42241244211114332 odd4_delivery4224124421111433 odd4_delivery422412442111143 odd4_delivery4224124421111441 odd4_delivery42241244211114421 odd4_delivery42241244211114422 odd4_delivery4224124421111442 odd4_delivery4224124421111443 odd4_delivery422412442111144" || "${keys[*]}" == "odd4_delivery422412442111131 odd4_delivery422412442111132 odd4_delivery4224124421111331 odd4_delivery42241244211113321 odd4_delivery42241244211113322 odd4_delivery42241244211113323 odd4_delivery4224124421111332 odd4_delivery4224124421111333 odd4_delivery422412442111133 odd4_delivery422412442111134 odd4_delivery42241244211113" ]] || exit 64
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
assert group=="422412"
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
test -s "$pkg/cases.json" && test -s "$pkg/EXACT-PLAN.json"
python3 -I - "$pkg" "${keys[@]}" <<'PYPOST'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]);ks=sys.argv[2:];c=json.loads((p/"cases.json").read_text());q=json.loads((p/"EXACT-PLAN.json").read_text());assert set(c)==set(q["cases"]) and all(k in c for k in ks);print("EXACT_POST_COPY_CASES_READY",len(ks))
PYPOST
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
  python3 -I - "$pkg" "$out" "$key" <<'Q7GATE'
import pathlib,json,sys,hashlib,re
p,e,k=pathlib.Path(sys.argv[1]),pathlib.Path(sys.argv[2]),sys.argv[3]
cases=json.loads((p/"cases.json").read_text())
pins={f:h for h,f in (x.split() for x in (p/"SHA256SUMS").read_text().splitlines())}
def verified(ch):
 c=cases[ch];d=e/ch
 v=json.loads((d/"verdict.json").read_text());t=json.loads((d/"tests/lint.json").read_text());lin=json.loads((d/"tests/lineage.json").read_text())
 assert v["ok"] and v["verdict"]=="accepted" and v["problem"]==c["target"]+(".R1" if c["subgoals"] else "") and v["file"]==c["file"]
 assert all(v.get(a)==t.get(a) for a in ("file","theorem","imports","target","hypotheses","prerequisite","type","polarity"))
 assert lin["sha256"]==c["sha256"]==pins[c["file"]] and lin["rev"]=="26b4f6bc54ca49aa93a9f51111849daac01d9519"
 assert "OMA guard: ok" in v["log"]
 m=re.search(r"depends on axioms:\s*\[([^\]]*)\]",v["log"])
 assert m and set(re.split(r",\s*",m[1].strip())) <= {"propext","Classical.choice","Quot.sound"}
 actual=re.findall(r"Proposed ancestor (\S+) ([0-9a-f]{64})",(d/"lint.log").read_text())
 assert actual==[(pathlib.Path(f).name,pins[f]) for f in c["inputs"]]
 for row in (d/"checked.sha256").read_text().splitlines():
  h,f=row.split("  ");assert hashlib.sha256((d/f).read_bytes()).hexdigest()==h
 return True
for i in range(1,cases[k]["subgoals"]+1):assert verified(k+str(i))
Q7GATE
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
    echo "Q7_HF_UNVERIFIED $key exit=$rc";tail -c 800 "$out/$key.txt";echo;exit 1
  fi
done
exit "$result"
