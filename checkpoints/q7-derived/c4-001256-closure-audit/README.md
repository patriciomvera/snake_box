# Exact C4-even 001256 donor dependency audit

Pinned revision 423048a028ea262e93d67fce1b4c3bdaa82b5d79.
**1,660/1,665 checked at snapshot, five actual pending. No complete
original proposition credit.** The exact donor root is even4_delivery424221.
The full registered dependency tree has zero missing child sources:
1,249 proof leaves and 416 real reductions.

Previous queue declared 1,098 verified and exact source SHA matches
cases.json, with both receipt and verdict files present. That queue did not
include these additional 562 actual successful candidate checks:

| Original run | New unique accepted nodes |
|---|---:|
| 51946886503 | 68 |
| 51944101709 | 135 |
| 51943362470 | 180 |
| 51946014280 | 48 |
| 51945292818 | 48 |
| 51942496330 | 80 |
| 51931729500 | 3 |
| Total | 562 |

Every counted success has the successful official OMA checker step;
the unchanged pinned check-leaves.sh verifies candidate hash, byte equality,
accepted kernel verdict, exact linter equivalence, statement guard and
permitted axioms before returning success. All exact expected ancestor and
candidate Git blobs match current pinned source, not merely group names.
Current cases.json blob d77f54f7b693b4190d0fabea11f4e65b8f0db8ec
and SHA256SUMS blob 68f80ebbf4ff1082eae2d82edd3bdec188e2609d.
All 1,249 actual 001256 proof source Git blobs in 423048a verified identical
to the 5117bbc Codespace tree; exact parent/reduction trees identical.
No overlap between 562 new and 1,098 old. This is run/job provenance under
the exact checker, not fabricated verdict JSON; retrieve the job logs if
individual compressed PUBLIC_VERDICT bytes are required.

All 183 residuals after the first three runs were audited in 50 older
aggregate job logs: Q7_END exit3 from dirty shared FC before Lean, not
mathematical rejection. The completed retries accepted 179 of them.
Exactly five actual pending: one reduction and four proof leaves.
Three already registered in queue runs, two single-job retries requested
by root after confirming source identities; DO NOT repeat any other job.

| Group suffix (prefix even4_delivery424221) | Existing retry run |
|---|---|
| 213323 | 51954962785 |
| 224131 | 51964385084 |
| 2313124 | 51964385084 |
| 233414 | 51931729500 job 160562057005 |
| 43313 | 51946886503 job 160609754435 |

The last two earlier failures occurred before the official checker
(FC dependency probe/fetch). Retrying them does not establish acceptance
until the exact checker verdict succeeds. At five accepted verified
retries the full registered 001256 donor tree closes. C4 original
composition and other expected branches remain separate. Never count
this donor as an independent original proposition.

## Files
- BASELINE-1098.json: exact source SHA plus public receipt/verdict blob IDs.
- NEW-562.json: exact successful run/job/revision, source SHA/blob, target,
  subgoal arity and ordered ancestor indexes.
- SOURCE-PATHS.json: indexes point to [path, source SHA-256, Git blob].
- AUDIT.json: fixed snapshot, root, exact pins and counts.
- pending-five.json: five exact source paths, ordered ancestor paths and hashes.
- newly-accepted-562.tsv: compact sortable run/job/source provenance.
- SHA256SUMS: exact manifest of these six files.
