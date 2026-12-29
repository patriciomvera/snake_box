# C4.H2.H1 · 012347 direct parents · held

The only missing branch below the checked outer spine is **4242244**. See [route.json](../route.json). These separate complete case splits belong to 42422442 → 424224423 → 4242244231. They do not overlap direct14424, the sealed donor siblings or the held 21/22 groups. They leave the other obligations in [the original route](../README.md) open.

**No runtime allocated.** The selector admits a single exact proof per ID. Check active and accepted claims for the parent and all superseded children before any allocation. Never select the old reductions together with these replacements. Do not promote this shape to other cases before a kernel verdict.

|Selector|Original split|Archived resolutions|Prior bank bytes|Direct bytes|
|---|---|---:|---:|---:|
|424224423143121|110 then 106|32,249|768,454|492,495|
|4242244231132223|80|23,200|528,871|382,900|
|424224423123123|70|18,350|542,087|353,691|

Start with **424224423143121** for the largest individual saving. Its entire three-way partition and parent would require one verdict instead of four. No additional hypotheses. For all three the potential change is ten invocations to three, 1,839,412 to 1,229,086 candidate bytes excluding unchanged inputs, and 53 to 24 applications of inherited C4Bank theorems. The program still contains all 73,799 resolutions. Consolidation avoids repeated setup inside each proof, with higher potential peak memory. At 192.8 seconds per previous mixed warm target, ten checks would budget about 32 minutes excluding worker setup. No verified timing for the combined candidates exists.

## Pinned evidence

Source kit at d93ab1b366bff133e3b4420a98121ce3fd3df387 in this directory. SHA256SUMS digest 8d1389dda395375f241a4935e4a67cbcb76be896628130d0db61eaf2de786f7b. kit/scope.json records exact targets, sources, ordered ancestor digests and folded lineages. kit/cases.json lists paths in order. *.lint.json are static pinned lint results only. *.plan are public selector outputs compared byte for byte with the local package. Runtime guard, axiom audit and Lean remain pending.

Run `PLAN_ONLY=1 bash held.sh SELECTOR 0` with one numeric ID. Keep PLAN_ONLY set. The three physical plans include no descendants or joins. No active workflow is added.

## Static reproduction

Use a scratch copy of original-route with its existing kit. Restore the old package as build/42422442/package per [joint-42422442](../../indexed/424224-plan/joint-42422442/README.md) and its public materialize.py and banks.jsonl in the scratch root. The materializer SHA-256 is 3cee081c4eb5ce5619bca3dddb35ed9893817274094da807807589f21c5a1c9c. The bank index SHA-256 is 16c6ffe18aecf58493c0c70a8be1705bcf29fe759382a86a041c6eda588d20cd. Use an isolated OMA checkout 26b4f6bc54ca49aa93a9f51111849daac01d9519 at bank3/oma. Work with a fresh output bank3/kit, retaining the published copy separately.

    for suffix in 143121 1132223 123123
    do
      python3 -B materialize.py banks.jsonl build ready$suffix 424224423 424224423$suffix --emit
    done
    python3 -B bank3/emit.py
    python3 -B bank3/stage.py
    python3 -B bank3/audit.py | cmp - bank3/audit.json

The independent static audit compares decoded initial stores and ordered non-padding instructions directly with the original archived bytes. It expands aliases and checks each existing inherited Claims4 expression against the respective branch. This is source evidence only. The checker is unchanged.
