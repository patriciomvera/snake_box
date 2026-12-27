#!/usr/bin/env bash
# Stock Lean mathematical verification of extracted modular source.
# Separate pinned OMA review is required for official delivery.
set -euo pipefail
dir=$(realpath "$1"); manifest=$(realpath "$2"); shift 2
cd "$dir"; sha256sum -c "$manifest" --quiet
lean=${LEAN_BIN:-lean}; "$lean" --version | grep -F 'version 4.33.1'
tag=${TAG:-TripleARup}; max=${LEAN_MAX_MB:-2400}
mkdir -p build logs
export LEAN_PATH="$PWD/build"
compile(){ 
 local n=$1 f="$1.lean" hash
 hash=$(sha256sum "$f"|cut -d' ' -f1)
 if [[ -f logs/$n.ok && -s build/$n.olean ]] &&
    [[ $(head -1 logs/$n.ok) = "$hash" ]] &&
    tail -1 logs/$n.ok | sha256sum -c --quiet -; then return; fi
 printf 'CHECK %s %s\n' "$n" "$hash"
 "$lean" -M"$max" -j1 -s65536 -o "build/$n.olean" "$f" > "logs/$n.log" 2>&1 || { tail -100 "logs/$n.log"; return 1; }
 if grep -E '(^| )error:|sorryAx' "logs/$n.log"; then exit 2; fi
 printf '%s\n' "$hash" > "logs/$n.ok.tmp"
 sha256sum "build/$n.olean" >> "logs/$n.ok.tmp"
 mv "logs/$n.ok.tmp" "logs/$n.ok"
}
compile RupReplay5
case "${1:-all}" in
 b-range)
   for i in $(seq "$2" "$3"); do printf -v n '%sB%05d' "$tag" "$i"; compile "$n"; done
   exit ;;
 physical|all|assembly) ;;
 *) exit 2 ;;
esac
if [[ ${1:-all} != assembly ]]; then
 while read -r n; do [[ $n = RupReplay5 ]] || compile "$n"; done < BUILD-PHYSICAL.txt
 [[ ${1:-all} != physical ]] || exit
 for f in "$tag"B[0-9][0-9][0-9][0-9][0-9].lean; do compile "${f%.lean}"; done
fi
compile "${tag}Roots"
for f in "$tag"A[0-9][0-9][0-9][0-9][0-9].lean; do compile "${f%.lean}"; done
compile "${tag}Refutation"
compile "${tag}Geometry"
cat "logs/${tag}Refutation.log" "logs/${tag}Geometry.log"
