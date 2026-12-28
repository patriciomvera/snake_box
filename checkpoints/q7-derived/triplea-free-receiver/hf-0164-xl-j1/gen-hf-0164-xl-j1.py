import json,hashlib,urllib.request,re
from pathlib import Path
p=json.load(open('hf-priority8-fixed-plan.json'));key='tripa_0164';c=p['cases'][key];ref='7e6726f9806bb16e7f5cd689fba1ce8f8210222f'
b=urllib.request.urlopen('https://raw.githubusercontent.com/patriciomvera/snake_box/'+ref+'/'+p['prefix']+'LOCAL_CLAIMS.json',timeout=60).read();j=json.loads(b);res=[x['target']if isinstance(x,dict)else x for x in j['local_active_or_reserved']]
assert key in j['excluded_kai_hf_priority8']['keys'] and c['target'] not in set(res)|set(j['accepted'])
p.update(schema='q7-triplea-hf0164-xl-thread1-v1',claims_ref=ref,claims_sha256=hashlib.sha256(b).hexdigest(),excluded_accepted=j['accepted'],excluded_reserved=res,cases={key:c},corrections={key:p['corrections'][key]},shards={key:[key]},balanced_steps={key:c['live_steps']},whole_parent_candidates={key:p['whole_parent_candidates'][key]},failure_class={key:'prior_native32_26GiB_aggregate_guard_exit137'})
p['pins']={f:v for f,v in p['pins'].items()if '/' not in f or f in [c['file'],*c['inputs']]}
p['thread_transport_policy']={'stock_lean_sha256':'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550','stock_lake_sha256':'60330ab6f07dce20f3fa9ebb08e8b984ea9549eac172afeb15d9d2227060e2b3','lean_githash':'819816b2e0a3bf405af45ae5c7af2491d8f5bee6','only_added_cli_arg':'-j1','no_checker_source_or_binary_modifications':True,'source_identical_previous_corrected_sha256':p['corrections'][key]['corrected_sha256']}
b=(json.dumps(p,indent=2)+'\n').encode();Path('hf-0164-xl-j1-plan.json').write_bytes(b);sha=hashlib.sha256(b).hexdigest()
s=Path('run-triplea-hf-priority8-fixed.sh').read_text().replace('74a31877a1c38ff7ebcacb1f5c4ca784bc186aa2165063d75930e5e79b9a931d',sha).replace('q7-triplea-hf-priority8-fixed-v1','q7-triplea-hf0164-xl-thread1-v1').replace('and len(targets)==8','and len(targets)==1')
s=re.sub(r'^assert G==.*? and set\(C\)==.*$',"assert G=={'tripa_0164':['tripa_0164']} and set(C)=={'tripa_0164'}",s,count=1,flags=re.M)
s=s.replace("assert set(claims['accepted'])==", "assert 'tripa_0164' in claims['excluded_kai_hf_priority8']['keys']\nassert set(claims['accepted'])==",1)
# Use exact transparent toolchain overlay only after real FC cache warm/health. All original inputs/checker remain unchanged.
marker='clean_generated() {'
threadcode=r'''# Runtime-only documented Lean CLI thread control; no checker or candidate changes.
stock="$(realpath "$(lean --print-prefix)")"; test "$("$stock/bin/lean" --githash)" = 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
printf '%s  %s\n' e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550 "$stock/bin/lean" | sha256sum -c -
printf '%s  %s\n' 60330ab6f07dce20f3fa9ebb08e8b984ea9549eac172afeb15d9d2227060e2b3 "$stock/bin/lake" | sha256sum -c -
overlay="$work/stock-j1-toolchain";mkdir "$overlay" "$overlay/bin"
for x in "$stock"/*;do [ "${x##*/}" = bin ] || ln -s "$x" "$overlay/";done
for x in "$stock"/bin/*;do case "${x##*/}" in lean) ;;lake) cp -p "$x" "$overlay/bin/lake";;*) ln -s "$x" "$overlay/bin/";;esac;done
cmp "$stock/bin/lake" "$overlay/bin/lake"
export Q7_REAL_LEAN="$stock/bin/lean" Q7_THREAD_LOG="$work/thread-invocations.log"
cat > "$overlay/bin/lean" <<'Q7THREAD'
#!/usr/bin/env bash
set -euo pipefail
for a in "$@";do case "$a" in -j|--threads|-j*|--threads=*) echo "unexpected competing lean thread setting: $a" >&2;exit 64;;esac;done
printf 'Q7_STOCK_LEAN -j1' >> "$Q7_THREAD_LOG"
printf ' %q' "$@" >> "$Q7_THREAD_LOG";printf '\n' >> "$Q7_THREAD_LOG"
exec "$Q7_REAL_LEAN" -j1 "$@"
Q7THREAD
chmod755() { chmod 755 "$1"; }
chmod755 "$overlay/bin/lean"
export LAKE_OVERRIDE_LEAN=true LEAN_SYSROOT="$overlay" LEAN_NUM_THREADS=1 PATH="$overlay/bin:$PATH"
test "$(lean --githash)" = 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
mkdir "$work/thread-dry"
(
 cd "$work/thread-dry"
 printf 'name = "ThreadDry"\ndefaultTargets = ["ThreadDry"]\n[[lean_lib]]\nname = "ThreadDry"\n' > lakefile.toml
 printf 'theorem exactUnit : True := by trivial\n' > ThreadDry.lean
 printf 'leanprover/lean4:v4.33.1\n' > lean-toolchain
 lake build ThreadDry
 test "$(lake env sh -c 'command -v lean')" = "$overlay/bin/lean"
 lake env lean ThreadDry.lean
 grep -q 'Q7_STOCK_LEAN -j1 .*ThreadDry.lean .*\.olean' "$Q7_THREAD_LOG"
 grep -q '^Q7_STOCK_LEAN -j1 ThreadDry.lean$' "$Q7_THREAD_LOG"
 printf '#eval IO.sleep 4000\n' > SleepOnly.lean
 for variant in env-only fixed;do
  if [[ $variant = env-only ]];then "$stock/bin/lean" SleepOnly.lean >/dev/null 2>&1 & else lean SleepOnly.lean >/dev/null 2>&1 & fi
  pid=$!;sleep 1;threads=$(awk '/^Threads:/ {print $2}' "/proc/$pid/status");affinity=$(awk '/^Cpus_allowed_list:/ {print $2}' "/proc/$pid/status")
  echo "Q7_THREAD_MEASURE $variant threads=$threads affinity=$affinity"
  if [[ $variant = fixed ]];then test "$threads" -le 5;fi
  wait "$pid"
 done
)
echo Q7_THREAD_DRY_PASS
(cd "$run/FC" && test "$(lake env sh -c 'command -v lean')" = "$overlay/bin/lean")
echo "Q7_THREAD_FC_PATH_VERIFIED $overlay/bin/lean exact stock -j1"
# The disposable toy is not a proof submission; original unchanged checker below still performs all required checks.
'''
assert marker in s;s=s.replace(marker,threadcode+'\n'+marker,1)
# Copy actual argv trace into fault or accepted external receipt; include before raw chunk writer.
s=s.replace('dest="$out/$key"\n  python3 -I', 'dest="$out/$key"\n  if [[ -d "$dest" ]];then cp "$Q7_THREAD_LOG" "$dest/thread-invocations.log";fi\n  python3 -I',1)
s=s.replace("'resource-telemetry.json']","'resource-telemetry.json','thread-invocations.log']",1)
s=s.replace('30064771072','114000000000').replace('38654705664','140000000000').replace('27917287424','112742891520').replace('25769803776','107374182400').replace('26GiB','105GiB').replace('native32','nativeXL')
Path('run-triplea-hf0164-xl-j1.sh').write_text(s);print(sha,hashlib.sha256(s.encode()).hexdigest())
