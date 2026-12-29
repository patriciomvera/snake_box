#!/usr/bin/env bash
# Exact two-gate sequential standard warm official checker. No solver/submission.
set -euo pipefail
umask 077
[[ $# = 3 ]]
pkg="$(cd "$1" && pwd)";run="$2";oma="$3"
[[ "$run" == /* && ! -e "$run" ]]
mkdir -p "$run/receipts"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
export OMA_FC="$run/FC" OMA_LINT_BASE=26b4f6bc54ca49aa93a9f51111849daac01d9519
unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
echo '596973193599fe8ad701ff26c91f05dc234991daf329b5c9b6e73dd13b62b354  '"$pkg/PILOT-SCOPE.json" |sha256sum -c -
test "$(git -C "$oma" rev-parse HEAD)" = "$OMA_LINT_BASE"
test -z "$(git -C "$oma" status --porcelain)"
while read -r blob checksum name;do
  test "$(git -C "$oma" rev-parse "$OMA_LINT_BASE:$name")" = "$blob"
  test "$(git -C "$oma" hash-object "$oma/$name")" = "$blob"
  printf '%s  %s\n' "$checksum" "$oma/$name" |sha256sum --quiet -c -
done < "$pkg/oma-objects.txt"
python3 - "$pkg" "$run/keys.txt" <<'PY'
import pathlib,json,sys,hashlib
p,o=map(pathlib.Path,sys.argv[1:])
m=json.loads((p/"PILOT-SCOPE.json").read_bytes());c=json.loads((p/"cases.json").read_bytes())
ks=["ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3","ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3"]
assert list(c)==ks==m["selector"] and c==m["cases"]
for i,k in enumerate(ks):
    x=c[k]
    assert set(x["requires"]) <= set(ks[:i]) and isinstance(x["subgoals"],int) and (x["subgoals"]==0)==x["file"].startswith("proofs/")
    assert 8<=len(x["inputs"])<=16
    assert hashlib.sha256((p/x["file"]).read_bytes()).hexdigest()==x["sha256"]
    assert x["file"] not in x["inputs"]
    assert all((p/a).is_file() for a in x["inputs"])
import os
selected=m["groups"][os.environ["GROUP"]]
assert set(selected)<=set(ks) and len(selected)==len(set(selected))
o.write_text("\n".join(selected)+"\n")
print("EXACT_INDEPENDENT_GROUP",os.environ["GROUP"],*selected)
PY
python3 -I - "$pkg" <<'PY'
import pathlib,json,sys,hashlib,re
p=pathlib.Path(sys.argv[1]);m=json.loads((p/"PILOT-SCOPE.json").read_bytes());r=json.loads((p/"PRIOR-COMMON-ROOT-ACTUAL.json").read_bytes());x=r["files"];v=json.loads(x["verdict.json"]);l=json.loads(x["tests/lineage.json"])
assert v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and l["rev"]==m["checker"] and l["sha256"]==r["source_sha256"]==m["prior_common_root"]["sha"] and v["problem"]==m["prior_common_root"]["target"]
for row in x["checked.sha256"].splitlines():
 h,f=row.split("  ");assert hashlib.sha256(x[f].encode()).hexdigest()==h
f=v["file"];assert m["pins"][f]["sha"]==r["source_sha256"]
for c in m["cases"].values():
 j=c["inputs"].index(f);assert r["ordered_ancestors"]==[[pathlib.PurePosixPath(a).name,m["pins"][a]["sha"]] for a in c["inputs"][:j]]
print("EXACT_PRIOR_COMMON_ROOT_RAW_VERIFIED")
for g,r in json.loads((p/"PRIOR-GROUP-ROOTS-ACTUAL.json").read_bytes()).items():
 q=m["prior_group_roots"][g];x=r["files"];v=json.loads(x["verdict.json"]);l=json.loads(x["tests/lineage.json"])
 assert v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and l["rev"]==m["checker"] and l["sha256"]==r["source_sha256"]==q["sha"] and v["problem"]==q["target"]
 for row in x["checked.sha256"].splitlines():
  h,f=row.split("  ");assert hashlib.sha256(x[f].encode()).hexdigest()==h
 f=v["file"];assert m["pins"][f]["sha"]==r["source_sha256"]
 for k in q["selector"]:
  c=m["cases"][k];j=c["inputs"].index(f);assert r["ordered_ancestors"]==[[pathlib.PurePosixPath(a).name,m["pins"][a]["sha"]] for a in c["inputs"][:j]]
 print("EXACT_PRIOR_GROUP_ROOT_RAW_VERIFIED",g)
PY
if [[ "${PLAN_ONLY:-0}" = 1 ]];then exit 0;fi
lean --version |grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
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
if not m or 'OMA guard: ok' not in v['log'] or set(re.split(r',\s*',m[1].strip()))-{'propext','Classical.choice','Quot.sound',''}:raise SystemExit('Unexpected audit')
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
echo "ZH5_WHOLE64_NEXT26_ACTUAL_ACCEPTED"
