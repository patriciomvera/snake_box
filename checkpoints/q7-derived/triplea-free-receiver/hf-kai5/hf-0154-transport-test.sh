set -euo pipefail
work=$(mktemp -d); pkg="$work/pkg"; run="$work/run"; mkdir -p "$pkg" "$run"
transport_fault() { grep -Eiq 'early EOF|unexpected disconnect|invalid index-pack|curl [0-9]+|RPC failed|Connection reset|timed out|could not resolve|HTTP (429|50[0234])|body are still expected' "$1"; }
setup_attempt() {
  local phase="$1" attempt="$2" cap="$3"
  local log="$work/$phase-$attempt.log"
  local rc=0
  GIT_CONFIG_COUNT=2 GIT_CONFIG_KEY_0=http.lowSpeedLimit GIT_CONFIG_VALUE_0=1024 GIT_CONFIG_KEY_1=http.lowSpeedTime GIT_CONFIG_VALUE_1=120 \
    timeout --signal=TERM --kill-after=20s "$cap" bash "$pkg/check-leaves.sh" "$phase" "$run" >"$log" 2>&1 || rc=$?
  echo "Q7_SETUP_ATTEMPT $phase $attempt exit=$rc"
  if [[ "$rc" == 0 ]]; then return 0; fi
  tail -n 30 "$log"
  if [[ "$rc" == 124 ]] || transport_fault "$log"; then return 75; fi
  return 68
}

cat > "$pkg/check-leaves.sh" <<'MOCK'
#!/usr/bin/env bash
if [[ "$1" == probe ]]; then echo fatal: early EOF; exit 128; fi
if [[ "$1" == warm ]]; then echo invalid theorem;exit 7;fi
exit 0
MOCK
rc=0; setup_attempt probe 1 2 || rc=$?; [[ "$rc" == 75 ]]
rc=0; setup_attempt warm 1 2 || rc=$?; [[ "$rc" == 68 ]]
rc=0; setup_attempt success 1 2 || rc=$?; [[ "$rc" == 0 ]]
echo TRANSPORT_TEST_PASS
