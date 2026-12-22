# C2.H3.H1 color and degree cuts

Run bash replay.sh in a Linux Lean 4.33.1 environment with the pinned Mathlib on LEAN_PATH. The recorded audit uses the cached local dependencies. The replay uses the public prelude shared with the 13+13 proofs.

The middle component has 25 edges. Its two ends have opposite colors. The 26 outer vertices therefore alternate in color even across the break between their two segments. Both color classes need 13 vertices. An undecided site cannot be used if adding it would exceed degree two or overfill any already occupied neighbor. The theorem pairedQuota checks the resulting upper and lower counts for either color, given the embedded ordered components, endpoint links, occupancy bounds and per-site degree ceilings.

## Exploratory impact

On 51 candidate supports from the geometric projection, the original two-deficit recurrence visited 2,276,831 nodes. The same inputs with the color and saturation cuts visited 745,843 nodes. Node counts include both decisions and terminals. These measurements do not prove coverage of those supports, verify the refutations or close C2.H3.H1. The next obligations include the witness-to-mask link, exhaustive geometry coverage, and a compact checked recurrence for the residual cases.
