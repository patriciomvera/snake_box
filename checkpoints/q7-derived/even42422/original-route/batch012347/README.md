# C4.H2.H1 • complete donor 012347 source map

**Held. No dispatch.** This is a conditional source graph. There are no new Lean verdicts. The sole open dependency on the checked outer spine is 4242244. See [original route](../README.md). Its obligations include coverage 42422441, the donor groups under 42422442, 42422443 and 42422444, and the final reduction. In 42422442, 001247 is sealed and both 003356 and 012347 remain required.

## Immediate gate

For 424224423143121 see [preflight143121.json](preflight143121.json). Single-case script at 9a09444ff075b067a91b1c8fc452f9f9431dbdd5 under ../bank3/held.sh, numeric selector 424224423143121. Its pinned source and target, filename, ordered chain, static lint, public and local PLAN_ONLY all match. Fresh physical plan SHA-256 35d52dd93b7e547d4aae626f0a8d9646d2e9a59f0669c0c1ce61fe8f33da32af.

**Hold for missing raw evidence.** The baseline and recursive seals have no standalone guard or axiom verdict for the immediate parent 42422442314312 (SHA-256 6102d165fabce9e3a802a8265948eedd457d3bdecac1c32f0a0614755ebf2496) or seven enclosing reductions through 4242244. A staged input is insufficient for that gate. The three-way case remains the largest individual invocation reduction across these kits. No fresh runtime or allocation is implied. Do a fresh active-claim and raw-evidence reconciliation before any future execution.

## Whole graph and bounded conversion

Run `python3 -I -B verify.py` here. donor.json plus the ten graph files form one connected conditional map. Rows carry source reference, source SHA-256, ordered lineage digest and children. Starting with the recorded outer source order, append the parent source digest at each depth. Each fold hashes two binary digests concatenated in order. Resolve targets by ID in the archived cases.json. The original case targets remain unchanged.

* sealed uses the four existing recursive seals named in ../route.json. Their 1,046 nodes remain byte-identical. No replay was requested.
* joint uses the [inherited bank package](../../indexed/424224-plan/joint-42422442/README.md). held uses the 4242244232 kit at 02bcdef00d61fcde47eacc453a22e82936f52fe9 under ../../indexed/424224-plan/012347/actions/4242244232/kit.
* fusion and bank3 use the earlier disjoint direct proofs in ../direct14424 and ../bank3. batch012347 uses the kit in this folder at 4304cc8acea1921f8e7c57d82112d6cfdaed6472. Each replaces its own entire subtree. Never mix a replaced reduction or child with its direct alternative.

The 4,407-node archived donor has 3,361 open positions before substitutions. All direct alternatives together remove 63 descendant checks if accepted. The conditional map keeps 2,872 open under 4242244231, 425 under 4242244232, and the final donor join. The shortest remaining required child of 4242244232 is [42422442322](../../indexed/424224-plan/012347/actions/4242244232/held21-22/README.md), followed by 42422442321. Reuse the sealed 23 and 24. The other two donor children 3 and 4 are already sealed.

This pass scans the full donor and restricts conversion to child 1. It preserves held child 2, sealed regions and prior direct targets. The candidate family consists of disjoint complete reductions with positive replay counts on every immediate terminal. Order by descending number of children, then aggregate banked source size, then ID. The bounded window selects at most 32 groups with at most 646,000 input child bytes per group. This window controls source processing and makes no assertion about which other proofs might fit. Actual emitted bytes enforce 524,288.

All 27 selected groups passed static checks. The direct sources use 12,706,229 bytes versus 16,618,983 for the corresponding banked subtrees. Their 81 original case checks become 27 conditional checks. The emitter shares the inherited theorem applications (429 down to 216), keeps the occupancy splits inside each parent proof and retains all 889,340 archived resolution instructions. audit.py compares initial stores and ordered nonpadding instructions with the pinned public archive and reconstructs the existing normalized root claims. The public Lean archive and source hashes are the provenance boundary. No private LRAT was uploaded, regenerated or re-certified.

## Reproduction

Use an isolated scratch directory. Invoke all scripts with Python isolation (-I -B). Set up build/42422442/package and the shared materializer as documented in the joint package. Use f9a7c8eb3b70ddf8307c4ad54dbd7913ab89fad8/checkpoints/q7-even-42422-42422442 for the archive. Restore the child 1 rows.json from the joint manifest (SHA-256 738e00f9c88840f42ae5be4a3ea2428b3133dc1f1be54fa5c3879a816e81608d). Use the original-route kit and bank3/kit, direct14424 as fusion, route.json under original-route, and the seal paths relative to the even42422 directory. Copy the held child 2 scope.json to batch012347/sibling.json. Provide a clean pinned OMA checkout at batch012347/oma. Start with empty output directories, retaining published copies separately.

    python3 -I -B batch012347/select.py --fetch
    python3 -I -B batch012347/batch.py
    python3 -I -B batch012347/stage.py
    python3 -I -B batch012347/audit.py
    python3 -I -B batch012347/graph.py

The pinned static linter at 26b4f6bc54ca49aa93a9f51111849daac01d9519 checked every selected target with its actual ancestors. Run `PLAN_ONLY=1 bash plan.sh donor012347 0` in this directory and compare with public.plan. The selector is physically plan-only. Local and remote plans matched SHA-256 ea99d55443fd9d3be22acc74bbd9ff887f4b2c0bd9cc0e14755c8c496f4a67d6. Runtime resource use, kernel, guard and axiom verdicts are pending.
