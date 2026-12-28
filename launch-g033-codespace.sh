#!/usr/bin/env bash
# Exact G033 only; no Git push and no mutation to existing Codespace checkout.
set -euo pipefail
umask 077
[[ $# == 0 ]] || { echo 'No arguments; this launcher targets G033 only'; exit 64; }
command -v sudo >/dev/null; command -v systemd-run >/dev/null
sudo -n systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- true || { echo 'Q7_G033_RESOURCE_GUARD_UNAVAILABLE; no check started'; exit 2; }
W=$(mktemp -d /tmp/q7-g033.XXXXXX)
printf 'Q7_G033_ISOLATED_WORK=%s\n' "$W"
git init -q "$W/pkg"
git -C "$W/pkg" fetch --depth=1 https://github.com/patriciomvera/snake_box.git c20c7d426dfc4ed1276e15438bab18a89226ebfb
git -C "$W/pkg" checkout --detach FETCH_HEAD
test "$(git -C "$W/pkg" rev-parse HEAD)" = c20c7d426dfc4ed1276e15438bab18a89226ebfb
curl --proto '=https' -fLsS --retry 3 --retry-delay 10 --retry-all-errors 'https://raw.githubusercontent.com/patriciomvera/snake_box/e4e43cb89bda1a05784722c92fd79e906f1ee187/verify-terminal-group-generic-standard12g.sh' -o "$W/run.sh"
echo 'e248a269649e93a1830821d0c37abfddd312495379e52ddd029ecf2ef58062ed  '"$W/run.sh" | sha256sum -c -
set +e
bash "$W/run.sh" "$W/pkg" "$W/checkwork" G033 R2121111 R2121112 R2121121 R2121122 R2121211 R2121212 R2121221 R2121222 |& tee "$W/runner.log"
rc=${PIPESTATUS[0]}
set -e
printf 'Q7_G033_EXIT=%s RAW_PATH=%s\n' "$rc" "$W"
if [[ -d "$W/checkwork/check/receipts" ]]; then
 find "$W/checkwork/check/receipts" -name checked.sha256 -print | while IFS= read -r f; do (cd "$(dirname "$f")"; sha256sum -c checked.sha256); done
fi
exit "$rc"
