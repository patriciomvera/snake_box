# C6 exact modular delivery plan (format review, not a public OMA proof)

**Ledger unchanged.** This checkpoint is for C6.H2.H1 and, via the already checked
`reuse6`, C6.H2.H2. It contains reproducible code, public source identities and
hash manifests only. It does **not** contain the private CNFs, LRATs, proof masks,
resolution rows, compiled banks, credentials, or an amended checker. No new
solver/path search, CI dispatch, upstream submission or checker acceptance
occurred. The four original C6 targets are not marked closed by this plan.

## Exact recovered inputs and mathematical dependency

Upstream checker: `26b4f6bc54ca49aa93a9f51111849daac01d9519`.
Stock Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
Public source baseline: `423048a028ea262e93d67fce1b4c3bdaa82b5d79`.

The existing public `pair6_delivery0` reduction for C6.H2.H1 contains the
projection and the two unrestricted donor exclusions. The previously
checked projection `pair6_delivery1` preserves injectivity, induced
adjacency, exact six crossings and the nine-hole budgets. The archived
`R7Bridge.of_refutation` and `R21Bridge.of_refutation` turn refutations of
their exact CNF root formulas into `Higher.Banned 6 [0,12,48,7]` and
`Higher.Banned 6 [0,12,48,21]`. These donor facts are stronger than the
triangle-free condition. The final source-only adapter to the exact
projected child types, or the direct witness adapter, must be kernel-checked;
its proof is not asserted by the Python plan. The exact public implication
`checkpoints/q7-derived/fork/Redirect.lean: reuse6` transfers H1 to H2.

All public file identities (248 Git paths/blob SHAs), underlying historical
archive SHA-256 hashes and exact raw CNF/LRAT identities are in
`source-manifest.json`. The recovered complete original DAGs matched their
archived final node numbers (6,092,981 and 5,988,260), visible root tables,
and empty terminal masks. The SHA-256 of each entire public
`src/six/ExactBridges/R{7,21}Roots.lean` also matches the pinned archive,
and all 6,647 / 7,205 ordered `Valid f` root masks were compared exactly, in
order, against the reconstructed root tables. No witness expressions were
changed. `Higher-base.zip` matches the original published archive SHA, and
all 3,900 entries of its internal BASE.sha256 were verified without extraction.

## Complete graph-level block plan

The exact recovered visible DAG was traversed once per donor. For each
ordered resolution row, both parents and opposite pivot literals were checked
and the resolvent recomputed. A root or earlier block reference must already
have a persisted node. A node is persisted if referenced beyond the block,
has multiple uses, is the goal, or would exceed an inline proof weight of
128. This bounds inline expression growth and avoids re-replaying shared
predecessors. The data format is identical to the archived kernel-term
loader's row format. These are verified **graph-level** replay hashes; not
Lean kernel verdicts for the repacked blocks.

| Donor | Root clauses | Visible resolutions | Parts (40,000 rows max) | Persistent theorems | Raw data bytes |
|---|---:|---:|---:|---:|---:|
| R7 | 6,647 | 6,033,358 | 151 | 188,649 | 1,056,321,039 |
| R21 | 7,205 | 5,928,590 | 149 | 182,088 | 1,105,235,520 |
| Total | 13,852 | 11,961,948 | 300 | 370,737 | 2,161,556,559 |

Largest raw parts: 10,924,400 and 14,072,270 bytes. No part bytes were
written in the plan run; only SHA-256, size and row/reference counts of
every part. Actual Lean runtime and peak RAM of the new block plan have
**not been measured**. The working graph took approximately 77 MB per donor
after discarding temporary reconstruction masks. Reconstruction requires
temporary disk-backed arrays of roughly 3.3 GB per donor, sequentially.
The source archive documented a historical large proof bank; the
maintainer should allocate sufficient persistent disk/RAM or use their
own verified compact Store4 kernel implementation on the same data.

This is not another combinatorial attack. A study of the existing delivery
tree showed 215 missing clause instances (179 distinct, allowing repeated
IDs), only three closed by original-root unit propagation. Of 93 distinct
R7 pending clauses, 79 matched an exact original DAG node; their
target-restricted exact dependencies still ranged from 4,249 to 4,864,769
resolutions with a median of 1,056,326 and only six below 50,000.
The latest shared R21 cut has 415 distinct outputs. Its archived explicit
conjunction is 26,915 characters before model/witness wrappers.
A 2,000-character limit per hypothesis and 512 KiB source limit therefore
make this existing proof format ill-suited to direct tree delivery.
No lower bound on the size of a different mathematical proof is claimed.

## Reproduce the data plan

Use Python 3.11+ on a little-endian machine, in a **private** scratch
directory with sufficient disk. Copy this package's three Python files
`graph_exact.py`, `graph_io.py`, `prepare_data.py` and
`verify_root_order.py` there. Extract the two original regenerated LRAT
archives into R7-inputs/ and R21-inputs/ respectively (exactR7.cnf,
exactR7.lrat, exactR21.cnf, exactR21.lrat); verify archive/raw hashes from
`source-manifest.json`. No solver is called.

    python -B graph_exact.py R7
    python -B graph_exact.py R21
    python -B verify_root_order.py /path/to/snake_box-at-423048a
    python -B prepare_data.py R7 plan/R7
    python -B prepare_data.py R21 plan/R21

Compare plan/R{7,21}/manifest.json with the checked-in R7/R21-part-manifest
JSON. Graph files must match R7/R21-graph-manifest JSON; use a fresh
isolated directory and do not overwrite an original archive. The optional
`--emit` flag instead writes private gzip parts and a root_ids file.
Compare each part's uncompressed SHA-256 to the plan before processing.
Gzip SHA-256 is secondary; the raw data digest is the identity. The raw
row format is `id mask` for an already proved earlier root/node, or
`id mask posParent negParent pivot persist` for a checked resolution step.
The decimal mask encodes positive literal bit 2v and negative bit 2v+1.

## Smallest proposed maintainer-approved contract (requires explicit approval)

* Permit a **pinned multi-file support module and data manifest**, referenced
  by the final proof. Permit only the precisely identified supporting
  theorem/model/root modules whose imports are audited; source data
  may be split into ordinary bounded modules or decoded from manifest-pinned
  data arrays. Do not allow arbitrary private imports or opaque compiled
  objects from a contributor as a substitute for a kernel build.
* The maintainer-owned replay implementation reads the declarative
  data only, verifies exact root/order and part digests, and constructs
  checked ordinary resolution proofs using the pinned sound resolution
  lemma. Every module is verified by Lean's kernel on a clean build
  against the same assignment and root proposition. The existing archive
  loader (`R7Checker.lean`, `R21Checker.lean`) generates kernel theorem
  declarations, but uses `run_cmd/addDecl`, which the current OMA checker
  disallows. It is **not** proposed as an unauthorized submission.
  An approved maintainer-controlled kernel replay (or an ordinary verified
  Store4 implementation over the same exact data) can preserve existing
  trust requirements without permitting arbitrary contributor code.
* No contributor executable, hidden data via a theorem's opaque proof,
  `native_decide`, fabricated assumptions, unchecked coercions, weakened
  statement guard, or checker bypass. Keep 2–4 real hypotheses and the 2k
  per-hypothesis limit for mathematical reductions; large internal data
  and proved lemmas live only in the explicit approved support module.
  Existing per-file source limits may be kept for logical files; the two
  original root-list modules are 730,934 bytes and larger for R21, so
  either split their definitions transparently or approve those exact
  manifest-pinned files under the existing size-exception mechanism.
* Rebuild support source on trusted infrastructure, share only that
  verified cache between independent final checks. Both exact original
  `OMA.solution` statement guards, followed by `#print axioms` with only
  `propext`, `Classical.choice`, `Quot.sound`, must pass. A hash manifest
  alone never proves a proposition. Upstream merge/parent closure remain
  distinct from local verification.

## Historical exact local proof audit (not source-only delivery)

The already checked private consumer `Q7-H2-local-final.zip` (SHA in
source-manifest) is obtainable from `Q7-high-private.zip`, which is
inside the user's existing seven-private checked archive. Its README
and unmodified `verify.sh` provide `--high-only` mode. No
BoardMath.tar.zst is needed in that mode. Its exact archived AuditSix
log is included here; the module `ApiSix` contains guarded
`sixTriangle`, `sixFork` and `sixMinimum`, with no hypotheses beyond
the exact source statements and the three allowed axioms. This is
not circular use of the global H2 theorem. The audit imports already
checked **compiled interfaces**, so it checks the theorem applications
not a fresh rebuild of their enormous proof banks. Do not submit as
OMA source proof.

    bash check_high_only.sh /path/to/Q7-H2-local-final.zip /new/output

A fresh invocation was deliberately not started while other Lean jobs
held the shared memory lock. The archive SHA and all 245 internal
consumer manifest entries were checked. The optional `--child-audit`
argument stages a small candidate `AuditC6Originals.lean` using the exact
public C6.H2 child statement bodies and the stronger archived sixFork
theorem; that extra wrapper has not yet received a fresh Lean result.
It is a local historical application candidate, not an official proof.

The original six proof reconstruction/coverage commands are documented
in public `tools/six/README.md`, `replay-sources.sh`, and
`assemble.sh`; the public exact R7/R21 source wrappers are pinned in
source-manifest. The complete source-only rebuild must be distinguished
from the historical compiled-interface audit.
