#!/usr/bin/env python3
"""Exact physical-source compression: one theorem wrapper, no macros."""
from pathlib import Path
import json,hashlib
f=next(p for p in Path('U13-indexed-bank-complete-source-v1/proofs').glob('*.lean') if p.stat().st_size>524288)
old=f.read_text();rows=[json.loads(x)['term'] for x in Path('U13-all-root-terms-v1.jsonl').read_text().splitlines()]
mapping={x:'(c '+x[len('(carry '):-len(' (by decide +kernel))')]+')' for x in rows if x.startswith('(carry ')}
assert all(x.endswith(' (by decide +kernel))') for x in mapping)
n=0;s=old
for a,b in sorted(mapping.items(),key=lambda q:-len(q[0])):
 n+=s.count(a);s=s.replace(a,b)
assert n==3137
rev=s
for a,b in sorted(mapping.items(),key=lambda q:-len(q[1])):rev=rev.replace(b,a)
assert rev==old
needle='namespace U13PhysicalBank\nopen CertV Q7.Orbit001247 Q7.VReach Replay\n'
helper='''set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem c {t d : List Nat} {p : Path} {m : Nat}
    (h : CertV.Valid (Q7.VReach.total t p d) m) (bound : m < 2^5722 := by decide +kernel) :
    CertV.Valid (Q7.VReach.plus t p d) m := Q7.VReach.carry h bound
'''
assert s.count(needle)==1;s=s.replace(needle,needle+helper)
out=Path('U13-indexed-bank-complete-source-v1/proofs-compact');out.mkdir(exist_ok=True);q=out/f.name;q.write_text(s)
assert hashlib.sha256(q.read_bytes()).hexdigest()=='d4d55df271aba52dfb346fafd96e52a32adadb6bc5f69bad9dd1518ea8afb838'
print('reverse exact; 3137 unchanged bound proof obligations; 475427 bytes')
