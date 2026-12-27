#!/usr/bin/env bash
set -euo pipefail
# Run inside the private extraction with Lean and the matching banks on LEAN_PATH.
lean --version | grep -F '4.33.1'
sha256sum --quiet -c SHA256SUMS
export LEAN_PATH="$PWD:${LEAN_PATH:?set LEAN_PATH to the archived libraries}"
build(){ lean -j1 -s65536 -o "$1.olean" "$1.lean"; }
case "${1:?support, group, rows, profile or full}" in
 support) for i in Replay Store Interface Over; do build "$i"; done ;;
 group) n=${2:?bank ID}; build "Bind$n"
    if test "$n" = U60a21; then build First; elif test -e Window"$n".lean; then build Window"$n"; fi
    if test -e Reuse"$n".lean; then build "Reuse$n"; fi ;;
 rows) build "Rows${2:?six digits}" ;;
 full) build "Full${2:?six digits}" ;;
 profile) build Profiles11 ;;
 *) exit 2;;
esac
