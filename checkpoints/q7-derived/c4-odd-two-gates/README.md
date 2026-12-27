# Two exact source-complete C4 odd retry gates

Both original failures occurred before Lean evaluated the candidate:
- `odd4_delivery42123441`, source SHA-256 `25b49eb1ea73e56bb64d87795730025ca321a2a1e61235f059567f5c7991011d`, run 51970671567 job 160684630673: explicit 12-minute timeout of the pinned Mathlib cache probe, no checker candidate verdict. The remaining 204 jobs succeeded.
- `odd4_delivery421132442`, source SHA-256 `c5c996a82027f09ea8655e6b95aaec1349712a74e4c4624d45847fb45548120f`, run 51969513521 job 160680964929: repeated HTTP 429 while fetching the pinned OMA checker; git rev-parse returned exit 128, no Lean verdict or OOM. The remaining 92 jobs succeeded.

Both exact candidate sources and all ordered inputs independently hashed against immutable 1bad48cf51f521b85ebc401a9e80a0de29611089. The current Codespace receipt directory does not contain either ID and recent Actions metadata shows no named retry. The pinned prior successful wrapper from 3d7171fd289fa94b625834c5c79e9a0f7d629223 is retained with only the exact two-key specification and selection assertions changed. No new proof, checker modification or dispatch.

Runner SHA-256: `d1bdeb8a60cb42834008e41f91e0f8b4ab06d98f5686b2bf39ecffe7c57b5a11`. Bash syntax and both no-network plans verified. When authorized, verify/run A (42123441) or B (421132442) separately on a suitable warm Linux environment. Preserve all exact receipts; no upstream submissions.

```bash
bash hf-421-single-gates.sh --plan A
bash hf-421-single-gates.sh --plan B
# Run only an authorized, deduplicated candidate:
bash hf-421-single-gates.sh --run A
# or
bash hf-421-single-gates.sh --run B
```
