set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lean --version | grep -F 'version 4.33.1'
tmp=$(mktemp -d)
lean -j1 -s65536 -o "$tmp/Six57.olean" Six57.lean >"$tmp/run.log"
grep 'depends on axioms' "$tmp/run.log" >"$tmp/report"
diff -u audit.txt "$tmp/report"
