# C2.H3.H1 color and degree cuts

Run bash replay.sh in a Linux Lean 4.33.1 environment with the pinned Mathlib on LEAN_PATH. The recorded audit uses the cached local dependencies. The replay uses the public prelude shared with the 13+13 proofs.

The middle component has 25 edges. Its two ends have opposite colors. The 26 outer vertices therefore alternate in color even across the break between their two segments. Both color classes need 13 vertices. An undecided site cannot be used if adding it would exceed degree two or overfill any already occupied neighbor. The theorem pairedQuota checks the resulting upper and lower counts for either color, given the embedded ordered components, endpoint links, occupancy bounds and per-site degree ceilings.

## Exploratory impact

On 51 candidate supports from the geometric projection, the original two-deficit recurrence visited 2,276,831 nodes. The same inputs with the color and saturation cuts visited 745,843 nodes. Node counts include both decisions and terminals. These measurements do not prove coverage of those supports, verify the refutations or close C2.H3.H1. The next obligations include the witness-to-mask link, exhaustive geometry coverage, and a compact checked recurrence for the residual cases.

## Forced choices

Outer and Force package the exact endpoint deficit bounds for two separated outer segments covering 26 vertices. The first and last outer vertices have opposite colors even if a segment has length zero. For a fixed color, only one selected vertex can have fewer possible neighbors than its degree budget. Once one such vertex is known, every candidate neighbor of any different selected vertex of that color with exactly its required number of candidates is mandatory. A color with only 13 candidates must use all of them. After 13 are selected no more can be added.

The local theorem fromRuns takes an embedded ordered middle component, two embedded outer segments and their two port links. It supplies the hypotheses of these cuts. Link now derives these hypotheses and the admissible pool directly from the public witness for any faithful labeling of the cube and exact host and pin masks. Exhaustive coverage and refutation remain open. The exploratory occupancy calculation with these propagation rules visited 81,741 nodes on the same inputs. No path generation entered this measurement.

## Kernel certificate

Sweep computes all 64 degree bounds in parallel with six bit permutations. Debt derives the forced sites from the one-deficit rule for each color. Round25 proves that a valid outer pair survives one application of these rules. Run25 checks a tree encoded with six bits per binary choice. Forced steps consume no bits. A successful check proves Refuted for the specified host and pins. Out25_00 is the first checked support. The list of supports still needs exhaustive middle-component coverage. Run replay.sh for the local kernel audit.

## Projection and replay

Cover25.lean proves that any induced 25-edge middle run, given the Q5 bound, admits a minimum-axis chart from the sixteen listed double-column sets. For one through four crossings the respective hole counts by color are (3,4) in either order, (4,4), (4,5) in either order, and (5,5). Each double has three or four neighboring holes. The menu covers every admissible hole assignment. It still needs a proof that all compatible layer assignments map to excluded hosts.

The second replay stage uses the same public Common13 prelude as the first. The local audits used the corresponding split modules from the pinned build. Pop25 proves the equality of the packed counting calculation with the original list count. FastRun uses the faster formula for the remaining supports. Each Out25 module proves its own explicit host and pin exclusion. See more.txt for the current list after Out25_00. Run25 and FastRun are independent alternatives with matching declaration names, so import just one in each file.

## Checked list and missing coverage

All25 combines the 51 exclusions under the faster checker. First25 uses the exact same certificate as Out25_00 so that the combined theorem imports just one implementation. No path searches are needed. Applied25 connects the table to the C2.H3.H1 witness. End25 proves that every faithful labeling onto a listed support automatically carries both endpoint pins correctly, in either order. PPhysical proves the layer occupancy identity and the isometry used for chart coordinates.

The first missing theorem is the following host classification for an induced middle run x with 25 edges, under the public Q5 bound. Use the Word and Iso definitions in Q6TwoAxis.Pair26 and hosts25 from Cert26.L.Pair25.

```lean
∀ x : Fin 26 → Word, Function.Injective x →
  (∀ i j, edge6 (x i) (x j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
  ∃ f : Word → Nat, Iso f ∧ ∃ t ∈ hosts25,
    ∀ a, t.1.testBit a = true ↔ ∃ j, f (x j) = a
```

The saved exploratory layer trees contain 879,906 splits across 16,818 chart masks. A fixed-width stream using five bits per choice alone would require 549,942 bytes before adding Lean code or coverage. This rules out that encoding at 512 KiB. These counts have no role as Lean premises. No public reduction has been added and the official ledger is unchanged.

## Antipodal middle chart

The kernel checked Q6TwoAxis.Mid25.excludeA for D = 2147483649, the two opposite projected ports 0 and 31. AntiBase proves the two 105-element color pools and validates the 240 maps. Block0 through Block6 cover all 11,025 combinations in seven disjoint chunks. Ant0 through Ant3 verify the trees for the 76 retained masks. ExcludeA joins the coverage, predicate transport and empty result banks with layerRoot. It excludes any ordered middle component with this chart and its menu premises. This closes one of the sixteen chart types.

Layer25 proves that the same capacity checker is sound for a single 25-edge middle run with a zero pin mask. Match25 propagates each forced placement to the opposite layer. Tree25 verifies packed five-bit binary choices. The resulting exploratory tree stream has 84,245 choices over all sixteen charts and reproduces the archived set of 464 layer assignments exactly, including their chart labels.

The fifteen other charts are pending. The file layer-input.txt contains only unverified certificate inputs for these charts. Each line gives the double mask, hole mask, initial lower-layer column, hexadecimal choice stream with the earliest choice in the low five bits, then the surviving occupancy masks if any. The layer check is passes D (H,i,stream,bank). The missing steps are to certify the chart stabilizer maps, check the streams and reconcile surviving masks with connectivity, minimum direction counts and hosts25. The antipodal chart is absent from the pending file. No other chart is credited by the input file.

## Final support bank

Bank25 proves lands25 for the 464 entries of bank25. Of these, 255 have a certified separation, 15 have degree two everywhere and cannot carry a path endpoint, and 194 have checked isometries onto hosts25. The isometries check both adjacency directions, inverse maps and all occupied bits. This route no longer needs another minimum-axis comparison after the chart is chosen.

Routed25.fromMenu combines a checked menu certificate and a checked layer table with that bank. The pending step for the fifteen remaining charts is to supply those two certificates per chart. The 464 bank entries have been handled, but no completeness claim about the pending streams follows from that fact. Only the chart covered by excludeA is fully excluded.

## Second routed chart

Total25 checks both the layer refutation and membership of any surviving masks in bank25. Seal278 proves route278 with the full chart coverage, mapping all 2,376 hole assignments through 136 masks. This makes two charts complete. The layer input now includes the sealed 278 block for reproducibility. Do not replay it when resuming. The other fourteen charts have 16,606 unverified layer rows. Their finite menu sizes from the emitter are exploratory until their Lean coverage checks.

Run python3 chart25.py D from a copy of this directory to emit the four modules for one pending double mask D. The order is InputD, then MapD and CheckD independently, then SealD. The generator reads only the existing layer inputs and enumerates the symmetries of the five-coordinate projection. Large map proofs need to be split before kernel checking. The monolithic representation for all the layer and symmetry tables is too large for official submission.

## Third routed chart and packed symmetry indices

GridEnd proves route2415919113. The two pools have 90 entries each. The ten GridK modules each cover 810 combinations. They decode the compressed stabilizer indices and verify membership of the image for every row. Check2415919113 checks the layer pass and bank membership for all 229 retained masks. This leaves thirteen charts open. The pending input file still includes both sealed blocks 278 and 2415919113 for reproduction.

To regenerate the third chart in a scratch copy run python3 chart25.py 2415919113 then python3 grid.py. Run replay.sh for the self-contained modular checks with pinned Mathlib. For other pending D, chart25.py D and compress25.py D emit both ordinary and compressed coverage candidates. Use grid.py as the splitting example for oversized checks. Do not import a generated Map and its Packed variant together.

compression.txt measures only index expressions for the fourteen charts remaining just before this third chart was sealed. Encoding and decoding were compared in Python. Only the GridK blocks are credited here as Lean-verified compressed coverage. No source-size waiver is assumed.
Chart 105 is also sealed. Q6TwoAxis.Mid25.D105.route105 covers the 792 by 12 pool product and checks all 274 retained layer masks. The replay order and audit are in more.txt and more.log. Twelve charts are still open.
Chart 16777238 is sealed. D16777238.route16777238 covers 23 × 320 choices with 705 layer representatives. Eleven charts remain.
D24585.route24585 seals chart 24585 with all 8100 choices and 615 layer representatives. Six of the sixteen charts have passed. This does not change the official ledger.

For the two new four-site charts the kernel checks chunks of up to 55 entries and combines them with List.all_append. The two independent checks are the layer test (C files and Check) and the grid (G files). Use replay.sh for the sealed sources. In a separate scratch copy to regenerate, run python3 chart25.py 16777238 24585 then python3 periodic.py 16777238 1 and python3 periodic.py 24585 2. The width is measured in left rows. For the two-site variant in progress use python3 chart25.py 9 and python3 double.py 9 2. No chart is credited from a generation script.

The two chart layer passes pass9 and pass32790 are complete. Pieces credited individually in more.log are partial until the matching route theorem checks. JoinGrid combines ordered segments. JoinRight combines complementary right blocks for a singleton left row. RouteUnion specializes the impossible antipodal site and connects cover25 to HasChart once the Q5 cap and all chart proofs are supplied. These are internal proof steps and do not create public reductions.

For chart 32790 run python3 chart25.py 32790, python3 periodic.py 32790 1, then python3 combine.py 32790. Preserve checked grid pieces 0, 1 and 10. In a scratch build with these objects available run python3 rightsplit.py 32790 and python3 stitch.py. Check JoinGrid and JoinRight before those new grid pieces. For odd site counts the staging scripts are python3 chart25.py D, python3 odd.py D 240, python3 combine.py D. The odd generator targets both menu summands and is not a Lean verdict. Run generators only on fresh scratch inputs, never over a sealed source tree.

ExactAssembly25 checks the local application of applied25 to chartUnion against the exact expression from obligations.json for C2.H3.H1. It imports the definition slice from middle26 under the name Spec25. Only the Q5 bridge from Close is needed here. The theorem takes the bound LongestSnakeInTheBox 5 ≤ 13 and all chart routes as arguments. Neither a complete submission nor a new reduction has been produced.
D32790.route32790 now seals all 7360 pairs and all 1384 layer representatives. Seven of sixteen charts have passed. Chart 9 has a sealed layer pass and an unfinished grid.

Chart 129 uses python3 chart25.py 129 then python3 pair16.py 129 2 and python3 combine.py 129 on a fresh copy. These commands generate the layers in groups of at most 16 and a 105 by 105 grid. more.txt is the replay order. Each C module checks one chunk. Check combines them. G_Start checks the pools and transforms. The G_K modules validate the recorded pieces. G_End is required to seal the chart. Missing modules can be calculated as the difference between generated names and more.txt. Do not load an unchunked Input for a chunked replay.
Run python3 inventory.py before replay to check the staged import order and measure source size including the shared definitions. This test does not invoke the Lean kernel. Chart 129 now has pass129 for all 559 layer representatives.
D9.route9 seals 501 checked grid pieces and 464 layer representatives over the entire 1001 by 9 pool product. Eight charts have passed.
Chart 129 now has route129 over all 11025 choices. The theorem twoSites covers every d in charts 2 by route9, route129 and excludedSite. Nine of sixteen charts are sealed. The chart 2105353 layer pass checks all 1092 representatives. Generate this chart with python3 chart25.py 2105353, python3 periodic.py 2105353 2 and python3 combine.py 2105353.

## Remaining grids on a persistent volume

Use the prefix compiled by replay.sh only if you do not have the matching checked modules already. Set PREFIX to the absolute directory containing the compiled quota25 prefix and MATH_ROOT to the pinned Mathlib directory. Keep this prefix unchanged across resumes. In this directory run

    export LEAN_PATH="$PREFIX:$MATH_ROOT"
    bash resume-grid.sh 268435465 /persistent/q7/268435465 --prepare-only
    bash resume-grid.sh 268435465 /persistent/q7/268435465

Use separate fresh output directories for different IDs. Repeat the second command after an interruption to verify and skip sealed modules. A manifest pins the generated source files and an individual seal records the log and object of each successful compilation. Reuse only seals produced with the same toolchain and prefix. This script is for stock Lean, not the OMA client. The preparation test matched all 145 generated Lean files for 268435465 against the working tree. Its proofs remain pending. The six unsealed grids after 2105353 are 1, 22, 8201, 268435465, 134217750 and 268443657. The odd cases have two menu summands. The wider right pools may need further splitting if a kernel step exceeds the available RAM.

## Current checked application

D2105353.route2105353 has passed all 8100 choices. ChartApplication.lean imports the ten sealed charts and checks the exact C2.H3.H1 expression given LongestSnakeInTheBox 5 ≤ 13 and precisely six RoutedChart arguments. Their pairs (mask, number of sites) are (1,1), (22,3), (8201,3), (268435465,3), (134217750,4), (268443657,4). Only the internal conditional application is proved. No new public reduction or official verdict is credited.

The six grids together have 11284 retained layer representatives. Observed Input object sizes across eight compiled charts ranged from 3381 to 5917 bytes per representative, before grid and replay files. Use a persistent filesystem with room for both sources and objects. The all-source submission still needs a compact representation.

Seal D134217750.route134217750 with the indexed grid. 11 of 16 charts checked locally.

Seal D268443657.route268443657 using 29 original pieces and 16 checked indexed pieces. 12 of 16 charts checked locally.

Seal D268435465.route268435465 across all 64 pieces. 13 of 16 charts checked locally.

# 16 of 16 charts checked with Linux Lean 4.33.1

Q6TwoAxis.Mid25.completedCharts applies chartApplication with the six missing routes, in order 1, 22, 8201, 268435465, 134217750, 268443657. Its sole explicit premise is SnakeInBox.LongestSnakeInTheBox 5 ≤ 13. Its conclusion is OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H1. See quota25/CompletedCharts.lean and the last line of quota25/more.log.

The 268443657 chart includes 29 previously checked pieces and 16 pieces using a checked binary lookup hint. The 8201 chart proves the index equality by composing smaller blocks. No failed module or partial derivation is used. For chart 22 the large right pools are joined using the one-left-row condition. No path searches were run. These charts do not require the C2 source archive for replay.

Official status remains 17/40. This archive supplies a local proof with a premise and a source replay, not an official verdict.
