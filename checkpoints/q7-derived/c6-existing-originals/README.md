# C6 exact originals: reuse the proof, do not solve again

This is a recovery and delivery manifest, **not a Left to Solve verdict**. The two
original propositions were already checked locally. No new solver, proof
search, packet rebuild, checker modification, or upstream submission was made
for this checkpoint.

## Already verified theorem and exact public statement

Immutable reference [423048a](https://github.com/patriciomvera/snake_box/tree/423048a028ea262e93d67fce1b4c3bdaa82b5d79/checkpoints/q7-derived/delivery17/local-joins):
`Six90.lean` imports the already verified `Reuse89`, `R7Refutation`, and
`R21Refutation` modules. It establishes, without assumptions:

* `ApplySix.child2 := use7 CertR7.refutes`
* `ApplySix.child3 := use21 CertR21.refutes`
* `ApplySix.full` (exact C6.H2.H1) applies the accepted three-way join to
  the accepted first child and those two checked donor exclusions.
* `ApplySix.sibling` (exact C6.H2.H2) applies `reuse6 full`.

The saved `Six90.audit` has **exactly propext, Classical.choice, Quot.sound**
for all four. `statements.json` pins both exact original target statements and
their parent source. `SHA256SUMS` pins source and audit. This was a compact
stock-Lean application replay over already checked private interfaces, not a
new full recompile or an upstream checker acceptance.

## Exact archive recovery

The accompanying recovery-manifest.json pins the source Git blobs, all 155
historical dependency packet hashes, and recovered archive SHA-256 values.
The existing BoardMath (original SHA 645982c45fcaf661bd6d1c09786af621ffc3e8b37b14c4a91f94175bc0fe29c6),
Higher-base, ExactBridges, SixFinish, R21 input and all four R21 sealed archives
were independently hashed and match their historical pins. All **77/77**
R21 .ltar members were individually streamed and independently verified
against the original target-specific private-hashes manifest.

The only original archive-container gap from the inspected backup is the
five R7 ZIPs (inputs plus four sealed banks, 78 .ltar packets). This is **not
missing mathematics**. The original `R7/hashes` member of exact
ExactBridges.zip pins:

* p.cnf: b3f7eb0bdbd740628b4f218d60b65139f7fc97c3e5eb1bd1ba91352e2d73e9e5
* p.lrat: ee6b458682f9f8d18de2a944841e623295f9070f4bc99cf306ad84dc9585fa6c

Both are byte-identical to the recovered archived R7 CNF/LRAT data. The
recovered archive container has a different name; the archived member data
hashes are exact. R21 member pins likewise match. ExactBridges.zip contains
the original R7/R21 root and link source files, already checked bridge
interfaces, `Six/` modules, `trim6.py`, `prepare.sh`, `packets.sh`,
R7Base, R7Closed, R21Base and R21Closed. The whole archived mathematical
dependency path is therefore identified and the certificate inputs are
available without another combinatorial search.

### Existing local replay / recovery (not performed again)

1. Restore private **copies** of exact Higher-base, BoardMath and
   ExactBridges, using their existing manifests, pinned Linux x86_64
   Lean 4.33.1 build 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
2. Extract the already checked R21 sealed ZIPs in a private ExactSix restore
   directory. If the original R7 sealed ZIPs are recovered, do the same;
   verify every packet against `private-hashes.json`. The local-joins
   `replay.sh six <ExactSix>` script checks both .ltar and imported .olean
   SHA-256, compiles only its original small application files, and
   compares the precise allowed-axiom reports. Set LEAN_PATH to the
   exact pinned BoardMath, Higher-base and ExactBridges dependencies,
   as documented in the immutable local-joins README. This reuses the
   checked proof; do not recompile the complete proof banks gratuitously.
3. If the R7 sealed objects cannot be recovered and a fresh reproducibility
   build is explicitly wanted, restore the byte-identical R7 p.cnf and
   p.lrat members at the original paths in a **new copy** of ExactBridges.
   Verify `R7/hashes`; its existing `prepare.sh 7` regenerates the exact
   ordered packet data from the archived LRAT, checks matching root_ids
   and R7Roots.lean, and requires a separate OUT and adequate storage.
   Its existing `packets.sh 7` builds and seals only missing packets,
   using the original pinned Lean kernel. No solver runs. Compare the
   historical packet, .olean and audit manifests, rather than pretending
   a new compiled archive has the original hash before verification.
   This recovery was **not executed** here.

## Why copying the existing theorem into a single public file fails

Pinned official checker
[26b4f6bc tools/lint.py](https://github.com/lefttosolve2/open-math-agents/blob/26b4f6bc54ca49aa93a9f51111849daac01d9519/tools/lint.py)
excludes:

* strings, `run_cmd` / `run_elab`, `addDecl`, `IO`, `import Lean`
  and other compile-time code (lines 843–865);
* private project imports (lines 923–925: approved module prefixes only);
* default source files above 512 KiB (line 988 onward);
* fewer than 2 or more than 4 genuine reduction hypotheses, or any H
  body over 2000 characters (1271–1286). Actual proved helper lemmas
  are permitted; administrative/vacuous premises are not.

Historical R7Checker/R21Checker use the now-prohibited declaration loader.
Merely copying the existing source modules together fails before kernel:
R7Roots.lean = 745,248 bytes; R21Roots.lean = 1,315,411 bytes.
The fourteen original top-level R7 source files total 1,261,957 bytes;
R21 fourteen files total 1,929,687 bytes, **before the resolution-packet
data and shared foundation**. Deduplicating the header alone cannot fit
both existing root sources within 512 KiB. Even a size exception by
itself does not resolve prohibited private imports/loader.

The separate exact direct-RUP audit at
[8151d93b](https://github.com/patriciomvera/snake_box/commit/8151d93b0b0f02869143dd32d1685fde2cd2edb1)
already proves the reusable typed DonorSeed root bridge. Its shortest
archived-direct reachable closure for R7 contains 262,048 additions /
6,420,319 ordered hints for the empty target; R21 253,271 additions /
6,307,446 hints. The six presently missing shallow clause groups use
almost the **same complete** traces even individually. These are exact
archived dependency measurements, not lower bounds on every possible
mathematical proof. The specific contiguous live frontier at step 512
already needs 11,505/9,119 characters (R7/R21) before its statement wrapper.
This excludes that direct 2000-character hypothesis representation.

## Minimum complete source-only conversion

Reuse, **once**, the checked pure reflective `Q7Rup.check_sound`,
`DonorSeed.Rule.sound` and exact model bridge; convert the already available
R7/R21 archived ordered RUP hints into genuine kernel-checked source
modules. `emit_donor_project.py` and its exact root and proof-data pins
at 8151d93b describe this source-only conversion, with no data loader or
solver in the generated proof. Each module must prove its own actual
dependency handoff; final donor statements are exactly
`Higher.Banned 6 [0,12,48,7]` and
`Higher.Banned 6 [0,12,48,21]` (or equivalent exact public child statements).
Then apply the already verified Link87/Six90 + reuse6 geometry, preserving
the official original statement and permitted-axiom audit.

Stock Lean can check the actual modular project without relying on a
trusted executable. A complete bounded standalone source-only hierarchy
using only current official genuine reductions has **not** been
demonstrated: already accepted ancestors define H/main but do not expose
the needed unconditional shared donor lemmas, and the known frontier exceeds
the hypothesis limit. Do not introduce dummy hypotheses or edit accepted
ancestors to simulate a module system. The minimum administratively
different delivery is a maintainer-approved pinned multi-file source proof
with checked dependency declarations, retaining exact statement, kernel,
and allowed-axiom checks. Its complete source-only rebuild and original
checker verdict would still be required. This checkpoint requests no
relaxation of mathematical soundness; it makes no external submission.

The original fixed ledger remains unchanged until such a complete official
proof actually passes.
