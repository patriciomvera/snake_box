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
echo 'fe5fbc4ff0e7274ce2da2e6332bc26dffe62abe033a2724ddc8da4883caca066  '"$pkg/PILOT-SCOPE.json" |sha256sum -c -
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
ks=["odd4_delivery4224124"]
assert list(c)==ks==m["selector"] and c==m["cases"]
for i,k in enumerate(ks):
    x=c[k]
    assert set(x["requires"]) <= set(ks[:i])
    assert len(x["inputs"])==9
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
import pathlib,json,sys,hashlib
p=pathlib.Path(sys.argv[1]);m=json.loads((p/"PILOT-SCOPE.json").read_bytes());s=json.loads((p/"PREREQUISITE-SEAL.json").read_bytes())
assert s["checker"]==m["checker"] and s["actual_ref"]==m["prior_actual_ref"]
prior=s["accepted"]
assert s["count"]==655==len(prior) and set(prior)==set(m["expected_prior"])
import re
for k,x in prior.items():
 q=m["expected_prior"][k];assert x["source_sha256"]==q["source_sha256"] and x["ordered_chain_digest"]==q["ordered_chain_digest"]
 r=json.loads((p/"actual-accepted"/(k+".json")).read_bytes());f=r["files"];v=json.loads(f["verdict.json"]);l=json.loads(f["tests/lineage.json"])
 assert r["source_sha256"]==x["source_sha256"] and r["ordered_chain_digest"]==x["ordered_chain_digest"]
 if "job_id" in r:assert r["job_id"]==x["job_id"]
 else:
  normalized={'odd4_delivery42241242': [162393918816, 18132183829, '3dfb870346aec1ce1cc22372037546af1c57da7b915d3cad5721ea37513bc17c'], 'odd4_delivery422412421': [162393918816, 18132183829, '9cae587ab2d2ebadec34d55269e76f26270539c3a634f93bd5806354a3d5236e'], 'odd4_delivery4224124211': [162393918816, 18132183829, '9372e78f5255c3f643faa52f2258b39f6c05bd38c3319db320c440a0c7103432'], 'odd4_delivery42241242112': [162393918816, 18132183829, '3a5b60407f817028ad9e22aba81de69b2b9a43df164e638840b6cb7ac3c49497'], 'odd4_delivery422412421121': [162393918816, 18132183829, 'a133efade4cabf422e7fa177caa521883ef3dbdf678b57084a4e41228379f10a'], 'odd4_delivery42241243': [162393918229, 18133610875, '0977e8bd56104af121559633082aa5e96b2e06eef22a45e2f323513c3eaa7c53'], 'odd4_delivery422412431': [162393918229, 18133610875, 'f2c2cd1b2cdd4642d3d4eb0d50392803476f9f917afe476e945905ad6e5f511a'], 'odd4_delivery4224124311': [162393918229, 18133610875, 'ccbfe736516acfcd98b5437512119594a63cf472b9640479c24facabe6a67770'], 'odd4_delivery42241243111': [162393918229, 18133610875, '164fb9722e8a218125c88938f89d1755b94cce573c547afe11b1b4acb4a39002'], 'odd4_delivery422412431111': [162393918229, 18133610875, 'ff7e00c66680457a171321ef0ae7e95e7e5eb5acac6cc8cd9dda62457940d4e9']}
  assert k in normalized and r["key"]==k and r["artifact"]==x["artifact"] and [x["job_id"],x["artifact"],hashlib.sha256((p/"actual-accepted"/(k+".json")).read_bytes()).hexdigest()]==normalized[k]
 assert v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and l["rev"]==m["checker"] and l["sha256"]==x["source_sha256"]
 for row in f["checked.sha256"].splitlines():
  h,name=row.split("  ");assert hashlib.sha256(f[name].encode()).hexdigest()==h
 a=re.search(r"depends on axioms:\s*\[([^\]]*)\]",v["log"]);assert a and set(re.split(r",\s*",a[1].strip()))<={"propext","Classical.choice","Quot.sound",""}
 print("EXACT_PRIOR_RAW",k)
ks=m["selector"];allcases=set(prior)|set(ks)
for i,k in enumerate(ks):
 c=m["cases"][k];q=m["expected_held"][k];assert c["sha256"]==q["source_sha256"] and c["subgoals"]==q["children"]
 children=[k+str(i) for i in range(1,c["subgoals"]+1)]
 assert set(children)<=allcases and c["requires"]==[a for a in children if a in ks] and set(c["requires"])<=set(ks[:i])
 hs=[m["pins"][x]["sha"] for x in c["inputs"]]+[c["sha256"]];assert [[x,m["pins"][x]["sha"]] for x in c["inputs"]]==q["ordered_ancestors"]
 h=hashlib.sha256(bytes.fromhex(hs[0])+bytes.fromhex(hs[1])).digest()
 for a in hs[2:]:h=hashlib.sha256(h+bytes.fromhex(a)).digest()
 assert h.hex()==q["ordered_chain_digest"]
 print("EXACT_INNER_PREREQUISITES_DURABLE",k)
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
echo "C4_4224124_WHOLE656_EXACT_JOIN_ACTUAL_ACCEPTED"
