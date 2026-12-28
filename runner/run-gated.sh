#!/usr/bin/env bash
set -euo pipefail
pkg="$(realpath "$1")";work="$(realpath "$2")";vendor="$(realpath "$3")";metadata="$(realpath "$4")";prep="$(realpath "$5")"
test "$(sha256sum "$prep"|cut -d' ' -f1)" = bd4e11b172398ea7ae52620d2c4db2ad4fd448ea21c506d76672a63f142738fc
test "$(sha256sum "$metadata/chunks.sha256"|cut -d' ' -f1)" = 8d9d40bfe5be2f79b1a38b85051e335c79ede407bebd649cfe031cfb67122ae2
test "$(sha256sum "$metadata/objects.txt"|cut -d' ' -f1)" = fe10f468ccf19643e1994bfac0e8c1a1ab2bda593e879521337fd12f6f189aa5
export OMA_PINNED_LOCAL="$work/pinned-oma" GIT_NO_LAZY_FETCH=1 ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
bash "$prep" "$vendor" "$pkg/oma-objects.txt" "$OMA_PINNED_LOCAL" "$metadata"
test "$(git -C "$OMA_PINNED_LOCAL" rev-parse HEAD)" = 26b4f6bc54ca49aa93a9f51111849daac01d9519
export WORK="$work/check"
mkdir -p "$WORK" "$work/evidence"
if ! command -v elan >/dev/null;then curl --proto '=https' -fsSL --retry 3 https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-unknown-linux-gnu.tar.gz -o "$work/elan.tar.gz";tar -xzf "$work/elan.tar.gz" -C "$work" elan-init;"$work/elan-init" -y --no-modify-path --default-toolchain none;export PATH="$HOME/.elan/bin:$PATH";fi
elan toolchain install "$ELAN_TOOLCHAIN";lean --version|grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
bash "$pkg/check-leaves-local-transport.sh" probe "$WORK"
bash "$pkg/check-leaves-local-transport.sh" warm "$WORK"
clean_generated() {
 local fc="$WORK/FC" save statuses
 statuses="$(git -C "$fc" status --porcelain)"
 [[ -z "$statuses" ]] && return 0
 if printf '%s\n' "$statuses" | grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$' | grep -q .;then echo "Unexpected FC changes $statuses";return 1;fi
 save="$(mktemp -d "$work/generated.XXXXXXXX")";git -C "$fc" diff -- lakefile.toml > "$save/lakefile.diff"
 if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]];then cp -a "$fc/lakefile.toml" "$save/lakefile.toml";git -C "$fc" restore --source=HEAD -- lakefile.toml;fi
 for d in OMAReductions OMAStatements;do [[ ! -d "$fc/$d" ]] || mv "$fc/$d" "$save/$d";done
 test -z "$(git -C "$fc" status --porcelain)"
}
while IFS= read -r GROUP;do
 export GROUP;[[ "$GROUP" =~ ^r(7|21)_balanced_[0-9]+$ ]]
 clean_generated;echo "Q7_C6_FREE_BEGIN $GROUP"
 rc=0
 sudo -n --preserve-env=WORK,GROUP,ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,OMA_PINNED_LOCAL,GIT_NO_LAZY_FETCH,GIT_TERMINAL_PROMPT systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" /usr/bin/time -v -o "$work/evidence/$GROUP.metrics" bash "$pkg/check-leaves-local-transport.sh" check "$WORK" 2>&1 | tee "$work/evidence/$GROUP.log" || rc=$?
 mkdir -p "$work/evidence/$GROUP"
 for d in "$WORK"/result.*/"$GROUP";do
  [[ -d "$d" ]] || continue
  for f in verdict.json check.log lint.log checked.sha256 tests/identifier tests/ancestors.json tests/lint.json tests/lineage.json;do
   [[ ! -f "$d/$f" ]] || { mkdir -p "$work/evidence/$GROUP/$(dirname "$f")";cp "$d/$f" "$work/evidence/$GROUP/$f"; }
  done
 done
 echo "Q7_C6_FREE_END $GROUP $rc"
 [[ "$rc" = 0 ]] || exit "$rc"
done < "$work/keys"
