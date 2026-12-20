set -euo pipefail
export LEAN_PATH="$PWD"
for m in "$@";do
  echo "Testing $m"
  lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { grep -A4 -m5 'error:' "$m.log"|cut -c1-138 || tail -5 "$m.log"; exit 1; }
  if grep -E 'sorryAx|uses .sorry.|error[:(]' "$m.log";then exit 1;fi
  tail -2 "$m.log"
done
