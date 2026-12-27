#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for id; do
 case $id in
   42213) archive=A ;;
   42222|42223|42224) archive=B ;;
   42232|42233|42234|422411|422412|422413|422414) archive=C ;;
   *) exit 64 ;;
 esac
 if [[ -f "$id/out/manifest.json" ]]; then continue; fi
 if [[ $(df -B1 --output=avail . | tail -1) -lt 1700000000 ]]; then exit 75;fi
 mkdir -p "$id"
 (
   cd "$id"
   if [[ ! -e Q7-four-$archive.zip ]]; then ln -s "../../Q7-four-$archive.zip" .; fi
   ulimit -v 3900000
   python3 -B ../stream.py ../../inputs "$id" >>run.log 2>>errors.log
 ) && echo "$id ready" || { echo "$id incomplete"; tail -5 "$id/errors.log"; }
done