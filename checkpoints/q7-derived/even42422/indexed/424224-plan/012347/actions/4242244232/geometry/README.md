# Donor 012347, conditional transport at 424224423

This is a source-only audit. Neither this directory nor its conditional theorem is an OMA submission or a new receipt.

The common reduction SHA-256 is `825c60f0a6d3792bb8f67b2a9269b283082abcf8fdb491a076320ba8576d9c2d`. Its four hypotheses split on the following occupancy slots using the layer of the first vertex as layer zero.

|Child|Additional conditions|
|---|---|
|1|¬16, ¬64|
|2|¬16, 64|
|3|16, ¬78|
|4|16, 78|

## Whole-branch implication

Use the involution T on the six low bits which swaps bits 4 and 5 and XORs 48. Its effect on 0,42,44,48 is 48,42,44,0. Leave the Boolean layer and witness indices unchanged. All pairwise distances in the seven-cube are preserved, so the exact adjacency biconditional and injectivity transfer. The five lengths and layer pattern remain unchanged. The unordered set of the four projected crossings is preserved since T permutes that set. In the transformed witness, slot 16 equals original slot 64, and slot 78 equals original slot 126. Therefore every H2 witness contradicts H3 when the latter bit is absent and H4 when present. No path reversal or choice of crossing order is needed. In fact H3 and H4 together exclude every layer-zero occupancy at slots 16,20,22,64 by the port stabilizer.

`Transport.lean` drafts the conditional implication H3 → H4 → H2 using only the actual immediate parent import and Mathlib. It has not been elaborated. The finite Python test checks all 16,384 ordered vertex pairs for the displayed map, the full eight-element stabilizer, and exact H2/H3/H4 premises. The test does not certify the Lean script.

**Blocking dependency.** The imported reduction declares H3 and H4 as propositions. Its main theorem takes their proofs as arguments. The sealed subtrees [3](https://github.com/patriciomvera/snake_box/commit/c346295bb21980f264ff00837496dac169c38eda) and [4](https://github.com/patriciomvera/snake_box/commit/9acd57d5d50bf69dbd709dd797f7e8947e046fdc) do not provide unconditional H3 and H4 lemmas inside that import. Its inherited resolution helpers also take proof inputs. Using this implication at the common reduction would change the parent source and invalidate ordered descendant pins. No such change was made. A future assembly supporting checked sibling proofs could eliminate the entire residual H2 branch with this one transport. Under the pinned import rule, continue the ordinary child plan. For future unpinned donors, canonicalize before fixing reductions.

## Local cuts

The exact source of 42422442323411 contains Trace.nd, Trace.pairs, Trace.degree, balanceBoth, PoolCut, geometry and Model.port/sep/upper/lower/limit. The projected walk has 24 columns per parity. The layer crossing set forces both copies of each port, and other columns have at most one copy. In the full cube every chosen vertex has degree at most two, and layer one has no endpoints. Endpoints in layer zero have opposite column parity since the walk has 51 edges. PoolCut.outer bounds holes outside each port region by holes in its two common neighbors.

The audit applies the corresponding local necessary conditions to a fixed point without branching. It also rejects a forced cycle or a potential graph lacking a single component of size at least 52 containing all forced vertices. It skips both assigned worker subtrees and checks the remaining 560 statements including 188 reductions. No contradiction arose. No reduction directly implies a disjoint H2 peer reduction's signed premises under a stabilizer after propagation. This is a bounded negative for these specific rules only. The direct and transport fields compare to H3 and its descendants alone, before and after propagation. Peer compares to disjoint H2 reductions. Hits identify a target and a zero-based group index, without conferring a usable import.

## Reproduce

Take the kit directories under `checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/` from the following pins.

* 4242244232/kit at 02bcdef00d61fcde47eacc453a22e82936f52fe9
* 4242244233/kit at c346295bb21980f264ff00837496dac169c38eda

Run `python3 audit.py /path/to/4242244232/kit /path/to/4242244233/kit | cmp - result.json`. The script checks the kit manifests and file bytes before comparing statements. No SAT solver, new paths, external proof banks or additional checker runs are used.
