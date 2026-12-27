# Genuine reusable-ancestor C6 package (candidate, not accepted)

This is one deterministic source-format conversion of **already accepted** public
C6 subproof bodies. No path search, new SAT call, certificate generation,
upstream change, or new kernel verdict occurred here.

The exact target is existing pending `pair6_delivery241111411`, an
11-clause packed proposition. This alternative is a genuine `R2` with two
remaining hypotheses (two real clauses each); the previous R1 and all accepted
ancestors remain untouched. Seven clauses were already accepted in the
sibling bodies `pair6_delivery2311114112` and `pair6_delivery2311114113`,
at exact source revision 5e5861fdc7a457a9d6c18df71a4e396b6a288353.
The two provider propositions are byte-normalized identical to the pending
24 siblings. Their exact source retargets already exist; do not regenerate
or duplicate them for this R2.

## Transformations

1. The two accepted provider proof scripts have one identical 11,308-byte
   LeafLink header and 454 identical physical-model proof lines
   (23,833 bytes). Their only global data definitions become local let
   bindings and resolution lemma declarations become local have bindings.
2. The source shares 388 exact top-level physical/root proof declarations
   (62,905 bytes), with dependencies on earlier shared names checked.
   Hoist these exact proof bodies once. The V3 public theorem `sharedRootFacts`
   has their exact typed conjunction under the same physical model
   f, c, w. It provides those already-proved facts for any descendant that
   imports this genuine reduction. Three actual generic capacity theorems
   remain theorem declarations (allowed by official lint).
3. The `covered` theorem recycles those shared facts, uses both original
   proof tails with only local-context duplication removed, and combines
   the exact six + one original clause groups via a checked finite membership
   partition. No clause is added, dropped, or searched for.
4. H1 and H2 are exactly two disjoint nonvacuous subsets of the remaining
   four original packed clauses. The main theorem combines these with
   covered's seven clauses. The union is exactly the original 11 packed
   code values; no helper proposition is accepted as an assumption.
5. A smaller V1 (474,393 bytes) exposes covered only. V3 (522,144 bytes)
   additionally exposes the 388 shared root facts, thus enabling actual
   ancestor reuse. Both passed the unchanged pinned full Python lint.
   **Choose V3 for one kernel attempt only**; no duplicate attempt on V1
   absent a concrete failure.

## Exact verification state

V3 candidate: commit 31fe961435ee51be3609af01d95ee53129bd2fd1,
SHA-256 f86c309e8774154aee7e9fec772e4765552c51397826b52eba72435f329a893b,
522,144 UTF-8 bytes, 2,144 bytes headroom under the 512 KiB cap.

Pinned official lint: 26b4f6bc54ca49aa93a9f51111849daac01d9519,
tools/lint.py SHA-256 70e3658c0e428ed840c2f5e7a595307d78a85611e0a955880504933cd3c2bc22. Full lint accepted with exact target, immediate
prerequisite and H counts 2, no errors; complete staged source pin audit
checks ordered 11 proposed ancestors and the pinned upstream statement
ancestry. No kernel or actual statement guard run yet.

## Dedicated verifier

`hf-common411-r2.sh` at 382ad3d830adda53260a746bca86c148c189af83,
SHA-256 0696b2262283b52ed1532afd70a70ebc074a22eee6944e77e4327590eb18a359.
It fetches only public immutable source and pinned checker/FC dependencies,
generates a one-case staging manifest, and runs the unchanged official
kernel/checker. The historical repository **staging wrapper** validate.py
hard-coded R1; its exact single-line adapter changes just that filename
check to R2. Official tools and target checks are unchanged. All fetched
source hashes, exact candidate bytes, ordered ancestry and adapted package
manifest passed the stage-only check. No runtime or job dispatch here.

    bash hf-common411-r2.sh --plan
    bash hf-common411-r2.sh --verify-only
    bash hf-common411-r2.sh --run

The final command is for an explicitly authorized independent verifier.
The runner emits exact source/target receipt files and only counts
`accepted` with the actual kernel statement guard and permitted axioms.
The proof is not counted until that happens, and H1/H2 remain genuine
unproved residuals. No original 40-ledger credit is claimed.
