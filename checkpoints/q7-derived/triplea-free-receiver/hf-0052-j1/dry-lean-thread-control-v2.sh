#!/usr/bin/env bash
set -euo pipefail
stock="$(realpath "$1")"; test -x "$stock/bin/lean" && test -x "$stock/bin/lake"
test "$("$stock/bin/lean" --githash)" = 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
d=$(mktemp -d /tmp/q7-lean-j1-dry.XXXXXXXX); overlay="$d/toolchain";mkdir "$overlay" "$overlay/bin" "$d/project"
for x in "$stock"/*; do [ "${x##*/}" = bin ] || ln -s "$x" "$overlay/"; done
for x in "$stock"/bin/*; do case "${x##*/}" in lean) ;; lake) cp -p "$x" "$overlay/bin/lake";; *) ln -s "$x" "$overlay/bin/";; esac; done
cmp "$stock/bin/lake" "$overlay/bin/lake"
export Q7_REAL_LEAN="$stock/bin/lean" Q7_THREAD_LOG="$d/thread-invocations.log"
cat > "$overlay/bin/lean" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
for a in "$@"; do case "$a" in -j|--threads|-j*|--threads=*) echo "unexpected competing lean thread setting: $a" >&2; exit 64;; esac; done
printf 'Q7_STOCK_LEAN -j1' >> "$Q7_THREAD_LOG"
printf ' %q' "$@" >> "$Q7_THREAD_LOG"; printf '\n' >> "$Q7_THREAD_LOG"
exec "$Q7_REAL_LEAN" -j1 "$@"
EOF
chmod 755 "$overlay/bin/lean"
export LAKE_OVERRIDE_LEAN=true LEAN_SYSROOT="$overlay" LEAN_NUM_THREADS=1 PATH="$overlay/bin:$PATH"
cd "$d/project"
cat > lakefile.toml <<'EOF'
name = "ThreadDry"
defaultTargets = ["ThreadDry"]
[[lean_lib]]
name = "ThreadDry"
EOF
cat > ThreadDry.lean <<'EOF'
theorem exactUnit : True := by trivial
EOF
cat > lean-toolchain <<'EOF'
leanprover/lean4:v4.33.1
EOF
sha256sum "$Q7_REAL_LEAN" "$stock/bin/lake"
test "$(lean --githash)" = 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
lake build ThreadDry
test "$(lake env sh -c 'command -v lean')" = "$overlay/bin/lean"
lake env lean ThreadDry.lean
cat "$Q7_THREAD_LOG"
grep -q 'Q7_STOCK_LEAN -j1 .*ThreadDry.lean' "$Q7_THREAD_LOG"
grep -q 'Q7_STOCK_LEAN -j1 .*\.olean' "$Q7_THREAD_LOG"
grep -q '^Q7_STOCK_LEAN -j1 ThreadDry.lean$' "$Q7_THREAD_LOG"
cat > SleepOnly.lean <<'EOF'
#eval IO.sleep 4000
EOF
# Exact same harmless file, actual OS thread count under supported CLI thread setting vs env-only.
for variant in default fixed; do
  if [[ $variant == default ]]; then "$stock/bin/lean" SleepOnly.lean >/dev/null 2>&1 & else lean SleepOnly.lean >/dev/null 2>&1 & fi
  pid=$!; sleep 1
  threads=$(awk '/^Threads:/ {print $2}' "/proc/$pid/status"); affinity=$(awk '/^Cpus_allowed_list:/ {print $2}' "/proc/$pid/status")
  echo "Q7_THREAD_MEASURE $variant pid=$pid threads=$threads affinity=$affinity"
  if [[ $variant == fixed ]]; then test "$threads" -le 5; fi
  wait "$pid"
done
echo Q7_THREAD_DRY_PASS
