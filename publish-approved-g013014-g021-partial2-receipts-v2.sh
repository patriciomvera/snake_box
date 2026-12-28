#!/usr/bin/env bash
# Authorized exact native accepted checker receipts only: G013014 eight and G021 two.
# No G022, P127, source bank, credentials, or unrelated worktree.
set -euo pipefail
umask 077
[[ $# == 0 ]] || exit 64
W=/tmp/q7-g033-native.xxV7rm
T="$(mktemp -d /tmp/q7-native-approved-two-receipt-publish.XXXXXXXX)"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/a95369a55fe0eaa6c65d70d90ee97f336529906a/publish-g013014-native-receipts.sh' -o "$T/g013014.sh"
curl --proto '=https' -fLsS --retry 3 'https://raw.githubusercontent.com/patriciomvera/snake_box/19221975a45ecbcbe4de051d565a3c25ab0172f5/publish-g021-native-partial2-receipts-v2.sh' -o "$T/g021.sh"
echo '5029933b769a711023a5eb25ac0c0762fa368d1899f461a6804cb479354e8599  '"$T/g013014.sh" | sha256sum -c -
echo 'b85707de742d8038530ea1fa653f915af76dd2ac1e93784f41f18b69a516be40  '"$T/g021.sh" | sha256sum -c -
python3 - "$W" <<'PY'
import pathlib,sys,hashlib,re
w=pathlib.Path(sys.argv[1])
groups={'checkwork-g013014':['R122111','R122112','R122121','R122122','R122211','R122212','R122221','R122222'],'checkwork-g021':['R1221111','R1221112']}
allow={'lineage.json','lint.json','lint.log','ancestors.json','ancestor-stage.log','ancestor-warm.log','verdict.json','check.log','checked.sha256'}
mandatory={'lineage.json','lint.json','lint.log','verdict.json','check.log','checked.sha256'}
# Reject recognizable private keys, token formats, authorization headers, and credential assignments/URLs.
# Never print a match, its bytes, or context. Only a generic safe failure.
patterns=[
 rb'-----BEGIN (?:[A-Z0-9 ]*PRIVATE KEY|OPENSSH PRIVATE KEY)-----',
 rb'\b(?:gh[pousr]_[A-Za-z0-9]{12,}|github_pat_[A-Za-z0-9_]{12,}|hf_[A-Za-z0-9]{16,}|sk-(?:proj-|svcacct-)?[A-Za-z0-9_-]{16,}|xox[baprs]-[A-Za-z0-9-]{12,}|AKIA[A-Z0-9]{16}|ASIA[A-Z0-9]{16}|AIza[A-Za-z0-9_-]{30,})\b',
 rb'(?i)\b(?:authorization|proxy-authorization)\s*[:=]\s*(?:bearer|basic)\s+[A-Za-z0-9+/_=.-]{8,}',
 rb'(?i)\b(?:password|passwd|secret[_-]?key|client[_-]?secret|access[_-]?token|api[_-]?key|github_token|hf_token|openai_api_key)\s*[:=]\s*["\']?[^\s"\'{}<>]{8,}',
 rb'(?i)https?://[^/\s:@]+:[^/\s@]+@',
 rb'(?i)\b(?:cookie|set-cookie)\s*:\s*[^\r\n]{8,}'
]
rx=[re.compile(p) for p in patterns]
count=0
for group,keys in groups.items():
 for key in keys:
  d=w/group/'receipts'/key
  assert d.is_dir() and not d.is_symlink()
  fs={p.name for p in d.iterdir() if p.is_file()}
  extra={'actual-result.json'} if group=='checkwork-g021' else set()
  assert mandatory|extra <= fs <= allow|extra,(group,key,'checked file inventory differs')
  index={}
  for l in (d/'checked.sha256').read_text().splitlines():
   h,n=l.split('  ',1);assert n in fs and n not in index;index[n]=h
  assert set(index)==fs-{'checked.sha256'}
  for n in sorted(fs):
   f=d/n;assert not f.is_symlink() and f.stat().st_size<5*1024**2
   b=f.read_bytes()
   assert n=='checked.sha256' or hashlib.sha256(b).hexdigest()==index[n]
   if any(r.search(b) for r in rx):raise SystemExit('Q7_RECEIPT_SECRET_SCAN_REJECTED: no upload; matched content suppressed')
   count+=1
print('Q7_RECEIPT_SECRET_SCAN_OK',count,'files, 10 exact cases')
PY
# Both groups are complete/inactive; existing publishers independently verify every exact receipt again,
# construct isolated allowlisted Git trees, push without force, and verify every remote byte.
bash "$T/g013014.sh"
bash "$T/g021.sh"
echo Q7_EXACT_APPROVED_RECEIPT_BACKUPS_COMPLETE_10
