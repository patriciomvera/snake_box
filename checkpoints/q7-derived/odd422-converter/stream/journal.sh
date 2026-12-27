#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
groups=(42213 42222 42223 42224 42232 42233 42234 422411 422412 422413 422414)
prev=0
stale=0
while :;do
  python3 -B checkpoint.py "${groups[@]}"
  n=$(cat 422*/verified.jsonl|wc -l)
  if ((n==prev)); then stale=$((stale+1));else stale=0;fi
  prev=$n
  if (( stale>=10 ));then exit 0;fi
  sleep 120
done