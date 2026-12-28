#!/usr/bin/env bash
set -euo pipefail
work=$(mktemp -d /tmp/q7-j1-exact-dry.XXXXXXXX)
run="$work/run"
mkdir -p "$run/FC"
export PATH="$(realpath "$1")/bin:$PATH"
# Runtime-only documented Lean CLI thread control; no checker or candidate changes.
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
