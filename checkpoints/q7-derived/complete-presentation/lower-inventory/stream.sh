#!/usr/bin/env bash
# Arguments: package directory and dedicated private rclone destination.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source_dir=${1:?Specify the package directory}
destination=${2:?Specify the private destination}
copy_one() {
    local path=$1 expected=$2 remote
    remote="${destination%/}/$(basename "$path")"
    test "$(sha256sum "$path" |cut -d' ' -f1)" = "$expected"
    rclone copyto --copy-links --immutable --transfers 1 --multi-thread-streams 0 "$path" "$remote"
    test "$(rclone cat "$remote" |sha256sum |cut -d' ' -f1)" = "$expected"
    echo "SHA-256 readback passed for $(basename "$path")"
}
copy_one "$here/packages.sha256" "$(sha256sum "$here/packages.sha256" |cut -d' ' -f1)"
if [[ ${3:-} == --probe-only ]]; then exit 0; fi
for name in Q7-recovery-small.zip Q7-lower-C3-supplement.zip Q7-resolution-checks.zip Snake-Q7-Two-Crossings-Source.zip Q7-lower-sources.zip Q7-upper-sources.zip; do
    expected=$(awk -v file="$name" '$2==file {print $1}' "$here/packages.sha256")
    copy_one "$source_dir/$name" "$expected"
done
