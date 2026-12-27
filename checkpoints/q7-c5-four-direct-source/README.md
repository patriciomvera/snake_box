# Four exact five-port pure Lean donor sources (candidate complete modular build)

The mathematical assertion for each donor is the exact C5 profile and all of
its five specified port columns, with **no triangle-free premise**. The four
final theorems are P127Exact20.exclude, P1221Exact24.exclude,
P1231Exact20.exclude and P1231Exact36.exclude. FourShared5.exclude combines
exactly those four assertions. The separate F61 case is not part of this
project.

**Status:** all exact input archives/ordered root masks and RUP traces were
independently verified; all packed local RUP programs were independently
replayed in Python to their exact outputs, and all cross-block provider
slot mappings were checked. These are not Lean verdicts. All generated
modules are real ordinary Lean theorem sources (no solver call or private
compiled import). Full kernel compilation of this emitted project remains
pending. The Q7Rup.check_sound and gather_sound engine itself was already
kernel-verified; its archived audit is included. C5Physical is extracted
from an accepted public source-only physical model, with only its parent
import removed. The compiler still checks that module here. No claim of
Left to Solve acceptance or original ledger credit.

## Exact input and source provenance

provenance/ records the three archived used-root subsets and four separately
authorized **new conditioned** certificates. The unchanged pinned root
subset CNF was extended only with 74 physically justified units: all 64
exact crossing-column membership bits and both occupancy bits for the
five actual ports. The target-conditioned LRAT is a replacement proof,
not the historical LRAT SHA. No new combinatorial model/path enumeration
occurred. Every RUP addition in all seven traces was independently validated
to empty; every direct source chunk has exact data from its bound trace.
The 4 x 74 unit audit source proves all such physical assumptions, including
ones omitted by trimming. The root link files use the same original archived
source link expression for each exact used root (plus those unit lemmas).
All original root masks were matched in order to the public root source.
No opaque imported proof bank is necessary for this modular build.

Physical model from public Git commit
423048a028ea262e93d67fce1b4c3bdaa82b5d79, path
checkpoints/q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H1.R1.H1.lean,
prefix before first `namespace Replay`, replacing the first imported
OMA ancestor with the already present `import Mathlib`. Exact archived
root link sources at src/five/Source-{127,1221,1231}/P{...}/P{...}Link.lean.
The direct pure RUP engine and generic B/A source architecture were developed
by the parallel C5 triangle proof task and reused unchanged for this source
delivery. Immutable engine and generic encoder provenance:
patriciomvera/snake_box@793d3329de4f9d681a54eac0cf459ceecd387af4:
checkpoints/q7-derived/c5-triangle/direct-rup/.

## How to verify from source

Use Linux stock Lean 4.33.1, SHA commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. For engine/data/assembly phases
only stock Lean is needed, without Mathlib. Use a new output directory
on persistent storage. The 230 B data modules are mutually independent
after engine; all imports are declared in source. Start with JOBS=1,
increase only after measuring RAM. Default timeout is 1,800 seconds per module.

    sha256sum -c SHA256SUMS
    bash build.sh /new/drop/lean-objects engine
    JOBS=1 bash build.sh /new/drop/lean-objects data
    bash build.sh /new/drop/lean-objects assembly

For the physical/final phases use the exact same pinned Mathlib dependency
environment as Left to Solve checker 26b4f6bc54ca49aa93a9f51111849daac01d9519;
in a warmed copy of that project's Lake environment run:

    lake env bash /path/to/build.sh /new/drop/lean-objects physical
    lake env bash /path/to/build.sh /new/drop/lean-objects final

All inputs are source, no prebuilt contributor objects. The runner creates
local checksum receipts after each successful Lean compilation; a resume
checks the source/object/log hashes. Start with a clean build for independent
official review. The final four theorem and FourShared5 axiom audits must
pass. Engine/data/assembly modules avoid the Mathlib import cost. No
module exceeds 512 KiB. These are multiple explicitly imported source
modules; the current OMA rules do not permit arbitrary support imports or
data definitions. A maintainer-reviewed controlled modular source format
would enable verification without weakening kernel/statement/axiom gates.
No checker changed.

MODULES.json pins every exact source file, each block input/output proof
dependency, conditioned CNF/LRAT hashes, block action and hint counts,
and final theorem names. The source-emission scripts are provided for
repeatability; they expect the exact private archived and conditioned
CNF/LRAT inputs, original physical link source and accepted physical
header. They never call a SAT solver; prepare_conditioned.py constructs
only the already authorized exact root-subset plus port-unit instances.
The source modules themselves are self-contained and need none of the
private input files at verification time beyond their pinned module source.
