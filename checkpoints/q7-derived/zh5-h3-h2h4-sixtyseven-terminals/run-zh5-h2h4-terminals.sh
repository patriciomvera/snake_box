#!/usr/bin/env bash
# Exact seven-gate sequential standard warm official checker. No solver/submission.
set -euo pipefail
umask 077
[[ $# = 4 ]]
[[ "$4" =~ ^shard([1-9]|1[0-7])$ ]]
pkg="$(cd "$1" && pwd)";run="$2";oma="$3"
[[ "$run" == /* && ! -e "$run" ]]
mkdir -p "$run/receipts"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
export OMA_FC="$run/FC" OMA_LINT_BASE=26b4f6bc54ca49aa93a9f51111849daac01d9519
unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
echo '6f02aabbad27870a1a74cb428fc0a7eab432e6783063d96cd9eae60b8407ea38  '"$pkg/PILOT-SCOPE.json" |sha256sum -c -
test "$(git -C "$oma" rev-parse HEAD)" = "$OMA_LINT_BASE"
test -z "$(git -C "$oma" status --porcelain)"
while read -r blob checksum name;do
  test "$(git -C "$oma" rev-parse "$OMA_LINT_BASE:$name")" = "$blob"
  test "$(git -C "$oma" hash-object "$oma/$name")" = "$blob"
  printf '%s  %s\n' "$checksum" "$oma/$name" |sha256sum --quiet -c -
done < "$pkg/oma-objects.txt"
python3 - "$pkg" "$run/keys.txt" "$4" <<'PY'
import pathlib,json,sys,hashlib,zipfile
p,o=map(pathlib.Path,sys.argv[1:3])
m=json.loads((p/"PILOT-SCOPE.json").read_bytes());c=json.loads((p/"cases.json").read_bytes())
ks=["zh5h2h4_04","zh5h2h4_05","zh5h2h4_06","zh5h2h4_07","zh5h2h4_08","zh5h2h4_09","zh5h2h4_11","zh5h2h4_14","zh5h2h4_15","zh5h2h4_16","zh5h2h4_19","zh5h2h4_20","zh5h2h4_22","zh5h2h4_23","zh5h2h4_25","zh5h2h4_26","zh5h2h4_28","zh5h2h4_29","zh5h2h4_30","zh5h2h4_31","zh5h2h4_34","zh5h2h4_35","zh5h2h4_37","zh5h2h4_39","zh5h2h4_40","zh5h2h4_42","zh5h2h4_43","zh5h2h4_44","zh5h2h4_45","zh5h2h4_47","zh5h2h4_49","zh5h2h4_50","zh5h2h4_51","zh5h2h4_52","zh5h2h4_54","zh5h2h4_55","zh5h2h4_57","zh5h2h4_59","zh5h2h4_60","zh5h2h4_62","zh5h2h4_63","zh5h2h4_65","zh5h2h4_66","zh5h2h4_68","zh5h2h4_69","zh5h2h4_71","zh5h2h4_72","zh5h2h4_73","zh5h2h4_75","zh5h2h4_77","zh5h2h4_78","zh5h2h4_79","zh5h2h4_80","zh5h2h4_82","zh5h2h4_83","zh5h2h4_84","zh5h2h4_86","zh5h2h4_88","zh5h2h4_89","zh5h2h4_90","zh5h2h4_91","zh5h2h4_93","zh5h2h4_95","zh5h2h4_96","zh5h2h4_97","zh5h2h4_98","zh5h2h4_99"]
assert list(c)==ks==m["selector"] and c==m["cases"]
for name,field in [("ACTUAL-PREVIOUS-COMPLETE.json","approvedPreviousActual"),("ACTUAL-SIBLINGS.json","approvedPreviousSiblingActual")]:
 seal=json.loads((p/name).read_bytes());assert seal==m[field] and not seal["missing"] and not seal["duplicates"]
 for row in seal["rows"]:
    k=row["key"];v=json.loads((p/(k+"-actual-verdict.json")).read_bytes());lin=json.loads((p/(k+"-actual-lineage.json")).read_bytes())
    assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and lin["rev"]==m["checker"] and lin["sha256"]==row["sourceSHA"]
    assert hashlib.sha256((p/(k+"-actual-verdict.json")).read_bytes()).hexdigest()==row["verdictSHA"]
    assert all(c[x]["sha256"]!=row["sourceSHA"]for x in ks)
whole=json.loads((p/"WHOLE-SIX-NODE-PARENT.json").read_bytes());assert whole==m["approvedWholeSixParent"] and whole["actual"]==6 and not whole["missing"]
prior=json.loads((p/"ACTUAL-WHOLE118.json").read_bytes());assert prior["actual"]==118 and prior["noMissing"] and prior["noDuplicates"] and prior["checker"]==m["checker"]
assert prior["actualH4H2"]["nodes"]==47 and prior["actualH4"]["nodes"]==95 and prior["actualUpper"]["nodes"]==118
assert all(c[k]["sha256"]!=row["sourceSHA"] for k in ks for row in prior["allUpperActualRows"])
prior33=json.loads((p/"ACTUAL-WHOLE33.json").read_bytes());assert prior33["actual"]==33 and prior33["noMissing"] and prior33["noDuplicates"] and prior33["checker"]==m["checker"] and prior33["edgeCount"]==32
assert all(rr["guard"] for rr in prior33["allNodes"]) and all(c[k]["sha256"]!=rr["sourceSHA"] for k in ks for rr in prior33["allNodes"])
prior57=json.loads((p/"ACTUAL-WHOLE57.json").read_bytes());assert prior57["actual"]==57 and prior57["noMissing"] and prior57["noDuplicates"] and prior57["checker"]==m["checker"] and prior57["edgeCount"]==56
assert all(rr["guard"] for rr in prior57["allNodes"]) and all(c[k]["sha256"]!=rr["sourceSHA"] for k in ks for rr in prior57["allNodes"])
a=json.loads((p/"SELECTED-SOURCE-AUDIT.json").read_bytes());assert a["nodes"]==99 and a["reductions"]==32 and a["terminals"]==67 and a["terminalKeys"]==ks and a["noOverlapWithActual"] and len(a["edges"])==98
h42=json.loads((p/"ACTUAL-NEXT-ROOT32.json").read_bytes());assert h42["actual"]==32 and not h42["missing"] and not h42["duplicates"] and h42["checker"]==m["checker"] and [rr["key"] for rr in h42["rows"]]==a["rootKeys"]
with zipfile.ZipFile(p/"ACTUAL-NEXT-ROOT32.zip") as q:
 assert q.testzip() is None
 assert q.read("u13-lean-run/keys.txt").decode().split()==a["rootKeys"]
 for row in h42["rows"]:
  base="u13-lean-run/receipts/"+row["key"]+"/"
  for name,sha in row["raw"].items(): assert hashlib.sha256(q.read(base+name)).hexdigest()==sha
  v=json.loads(q.read(base+"verdict.json"));li=json.loads(q.read(base+"tests/lineage.json"))
  assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==row["sourceSHA"]
  assert m["pins"][row["file"]]["sha"]==row["sourceSHA"]==a["cases"][row["key"]]["sha256"]
  assert all(c[k]["sha256"]!=row["sourceSHA"] for k in ks)
for k in ks:
 y=c[k];assert y["subgoals"]==0 and not y["requires"]
 assert hashlib.sha256((p/y["file"]).read_bytes()).hexdigest()==y["sha256"]
 assert all((p/a).is_file() and y["target"].startswith(pathlib.Path(a).stem+".H") for a in y["inputs"])
 assert 7<=len(y["inputs"])<=14
 assert {z for z in a["cases"][k]["requires"]}=={rr["key"] for rr in h42["rows"] if rr["file"] in y["inputs"]}
 assert all(y[f]==a["cases"][k][f] for f in ("file","target","sha256","inputs","subgoals"))
 assert all(c[x]["file"] not in y["inputs"] for x in ks)
assert sorted(sum(m["groups"].values(),[]))==sorted(ks) and len(set(sum(m["groups"].values(),[])))==67
g=m["groups"][sys.argv[3]]
o.write_text("\n".join(g)+"\n")
print("EXACT_DISJOINT_SCOPE",*g)
PY
if [[ "${PLAN_ONLY:-0}" = 1 ]];then exit 0;fi
lean --version |grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
# Transport-only: prefetch exactly pinned FC + every manifest dependency by shallow revision,
# bounded retry before official probe. Existing original checker and cache client unchanged.
fc="$run/FC"
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
mkdir -p "$fc"
git init -q "$fc"
git -C "$fc" remote add origin https://github.com/google-deepmind/formal-conjectures.git
fetch_exact() {
  local folder="$1" rev="$2"
  for delay in 0 15 45; do
    sleep "$delay"
    if timeout 480 git -C "$folder" -c protocol.version=2 -c http.lowSpeedLimit=1024 -c http.lowSpeedTime=90 fetch --no-tags --depth=1 origin "$rev"; then
      git -C "$folder" checkout -q --detach "$rev"
      test "$(git -C "$folder" rev-parse HEAD)" = "$rev"
      test -z "$(git -C "$folder" status --porcelain --untracked-files=no)"
      return 0
    fi
  done
  echo "TRANSPORT_PREFETCH_FAILED $folder $rev";return 1
}
fetch_exact "$fc" "$pin"
(cd "$fc"; echo 'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9  lake-manifest.json' | sha256sum -c -)
python3 - "$fc" >"$run/pinned-deps.tsv" <<'PYDEP'
import json,sys,pathlib,re
p=pathlib.Path(sys.argv[1]);m=json.loads((p/'lake-manifest.json').read_bytes())
assert m['packagesDir']=='.lake/packages'
for d in m['packages']:
 assert d['type']=='git' and re.fullmatch(r'[A-Za-z0-9_-]+',d['name']) and re.fullmatch(r'[0-9a-f]{40}',d['rev'])
 assert re.fullmatch(r'https://github[.]com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+',d['url'])
 print(d['name'],d['url'],d['rev'],sep='\t')
PYDEP
while IFS=$'\t' read -r name url rev; do
  dst="$fc/.lake/packages/$name"
  mkdir -p "$dst"
  git init -q "$dst"
  git -C "$dst" remote add origin "$url"
  fetch_exact "$dst" "$rev"
done < "$run/pinned-deps.tsv"
(cd "$fc"; python3 -B "$pkg/pins.py")
echo "EXACT_PINNED_DEPENDENCIES_READY"
bash "$pkg/check-leaves.sh" probe "$run" 2>&1|tee "$run/01-probe.log"
bash "$pkg/check-leaves.sh" warm "$run" 2>&1|tee "$run/02-warm.log"
clean_generated() {
  local fc="$run/FC" save statuses
  statuses="$(git -C "$fc" status --porcelain)"
  [[ -z "$statuses" ]] && return 0
  if printf '%s\n' "$statuses" |grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$'|grep -q .;then printf 'Unexpected FC changes:\n%s\n' "$statuses";return 1;fi
  save="$(mktemp -d "$run/generated.XXXXXXXX")"
  git -C "$fc" diff -- lakefile.toml > "$save/lakefile.diff"
  if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]];then cp -a "$fc/lakefile.toml" "$save/lakefile.toml";git -C "$fc" restore --source=HEAD -- lakefile.toml;fi
  for d in OMAReductions OMAStatements;do [[ ! -d "$fc/$d" ]]||mv "$fc/$d" "$save/$d";done
  test -z "$(git -C "$fc" status --porcelain)"
}
cat > "$run/one.sh" <<'ONE_SH'
#!/usr/bin/env bash
set -euo pipefail
key="$1";pkg="$2";run="$3";oma="$4";dest="$run/receipts/$key"
mkdir "$dest"
cp -a "$oma" "$dest/oma"
cd "$dest/oma"
python3 -B "$pkg/validate.py" "$PWD" "$dest/tests" "$key" >"$dest/lint.log" 2>&1
candidate=$(cat "$dest/tests/candidate");id=$(cat "$dest/tests/identifier")
cmp "$candidate" "$pkg/$candidate"
test ! -e .oma/verdict.json
rc=0
/usr/bin/time -v -o "$dest/metrics.txt" bash tools/oma.sh check "$id" >"$dest/check.log" 2>&1 || rc=$?
echo "Client exit $rc" >> "$dest/check.log"
if [[ -f .oma/verdict.json ]];then mv .oma/verdict.json "$dest/verdict.json";fi
cmp "$candidate" "$pkg/$candidate"
test "$rc" = 0
python3 -I - "$dest/verdict.json" "$dest/tests/lint.json" <<'PY'
import sys,json,re
v,t=[json.load(open(f)) for f in sys.argv[1:]]
if v.get('verdict')!='accepted' or not v['ok'] or any(v.get(k)!=t.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']):raise SystemExit(1)
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
if not m or 'OMA guard: ok' not in v['log'] or set(re.split(r',\s*',m[1].strip()))-{'propext','Classical.choice','Quot.sound'}:raise SystemExit('Unexpected audit')
PY
cd "$dest"
sha256sum check.log lint.log metrics.txt verdict.json tests/{identifier,ancestors.json,lint.json,lineage.json} > checked.sha256
sha256sum --quiet -c checked.sha256
echo "Q7_ACCEPTED $key"
ONE_SH
bash -n "$run/one.sh"
while IFS= read -r key;do
  clean_generated || exit 3
  python3 - "$pkg" "$run" "$key" <<'PY'
import json,pathlib,sys,subprocess
p,r=map(pathlib.Path,sys.argv[1:3]);k=sys.argv[3];c=json.loads((p/"cases.json").read_bytes())
for req in c[k]["requires"]:
 d=r/"receipts"/req
 assert json.loads((d/"verdict.json").read_bytes())["verdict"]=="accepted"
 subprocess.run(["sha256sum","--quiet","-c","checked.sha256"],cwd=d,check=True)
PY
  echo "Q7_BEGIN $key $(date -u)"
  rc=0
  sudo -n --preserve-env=ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT,OMA_FC,OMA_LINT_BASE systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" bash "$run/one.sh" "$key" "$pkg" "$run" "$oma" || rc=$?
  echo "Q7_END $key $rc"
  if ((rc!=0));then
    for l in lint.log check.log;do [[ ! -f "$run/receipts/$key/$l" ]]||tail -c 3000 "$run/receipts/$key/$l";done
    echo "FAIL_STOP $key further scopes withheld";exit "$rc"
  fi
  (cd "$run/receipts/$key";sha256sum --quiet -c checked.sha256)
done < "$run/keys.txt"
echo "ZH5_H4H2_THIRTYTWO_TERMINALS_ACTUAL_ACCEPTED"
