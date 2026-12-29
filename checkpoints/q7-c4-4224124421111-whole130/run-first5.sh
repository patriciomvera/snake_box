#!/usr/bin/env bash
set -euo pipefail
p="$(cd "$(dirname "$0")" && pwd)"
echo '7d7148808bf20897937a3f67f8eb459defed30cc8690fefa1f346867c53da801  '"$p/FIRST5-SCOPE.json" |sha256sum -c -
echo '2fab3ef7cb01bf571327a0288f1d922ab113c91c4f1be05d322ea3aa536f88ba  '"$p/run-local.sh" |sha256sum -c -
echo '850d242ede7ad902cdbd47946ed1f17931aa125c4921e211a1ed6eea1b3d30cc  '"$p/SHA256SUMS" |sha256sum -c -
echo 'b591a3117771f7e5c6ad4576a574d56f64dd275096aeda2bc3d4780f262ff244  '"$p/EXACT-PLAN.json" |sha256sum -c -
python3 -I - "$p" "$@" <<'PY'
import json,pathlib,sys
p=pathlib.Path(sys.argv[1]);group=sys.argv[2];ks=sys.argv[3:]
m=json.loads((p/'FIRST5-SCOPE.json').read_bytes());q=json.loads((p/'EXACT-PLAN.json').read_bytes())
assert group=='422412' and ks in list(m['groups'].values()) and len(ks)==len(set(ks))
assert set(m['selected'])==set(sum(m['groups'].values(),[])) and len(m['selected'])==47
assert not(set(m['selected']) & (set(m['held_prerequisites'])|set(m['held_joins'])))
assert len(m['held_prerequisites'])==73 and len(m['held_joins'])==10
for k in ks:
 x=m['selected'][k];y=q['cases'][k]
 assert all(x[a]==y[a] for a in ['source_sha256','ordered_chain_digest','children'])
print('EXACT_FIRST5_SCOPE_OK',len(ks),*ks,flush=True)
PY
exec bash "$p/run-local.sh" "$@"
