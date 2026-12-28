# C4.H2.H1 verification overlay

Use [the immutable original graph](https://github.com/patriciomvera/snake_box/blob/5ebcbcf387547f64d9e92dc2ada2778443b5b7b8/checkpoints/q7-derived/even42422/index.json) and join closure.json by numeric key, stripping even4_delivery. Key 0 is the original. Each key has the ordered children formed by appending 1 through subgoals (drop the initial 0). The graph commits to each source and ordered ancestry. The overlay verifies all graph rows against source manifests before reporting closure. A node closes only when its own evidence and every child's evidence are present.

Reproduce from a snake_box checkout with both source_pin and supplement commits fetched, using normal Python 3.11+.

```sh
d=checkpoints/q7-derived/even42422/warm
python3 "$d/reconcile.py" 5ebcbcf387547f64d9e92dc2ada2778443b5b7b8 | cmp - "$d/closure.json"
```

## Verified result

The **4242231 subtree is closed at 165/165**. There are no unresolved descendants. [One standard job](https://github.com/patriciomvera/snake_box/actions/runs/52204401816/job/161433438304) accepted all four final replacements under the unchanged checker. Do not rerun them. The root C4.H2.H1 still has separate obligations.

* recursive-4242231.json SHA-256 `dbc04f68a7ea503809f4bbc7257ca0d1f8bbd90726bd34b2dcb571ff380ff869`
* 161433438304.json SHA-256 `c00339f2fd3f8e14efc52a3f0ad04438c547f08bcd9a14b7b56405bb5767f9ff`

All 165 raw verdicts passed the guard and axiom audit. 114 use propext, Classical.choice and Quot.sound. The other 51 use propext and Quot.sound. The earlier snapshot and preparation notes below document provenance only. The recursive audit supersedes those counts.

## Evidence

* registered uses the delivery17 receipt paths and SHA-256 plus raw verdict, target, guard and axiom audit at source_pin.
* job records run and job IDs from the 001256 and 112256 public closure audits under checkpoints/q7-derived at supplement. Each successful checker step is tied to matching source and ordered ancestor blobs. This tier has no independent raw verdict here.
* followup and native use actual verdicts under c4-001256-closure-audit and c4-001256-native-checks at supplement.
* emergency uses the six raw compressed public verdicts in emergency.json from run 52062104402 at emergency_pin. Each row contains the job ID, pairs of group and base64 gzip verdict, and retrieved job log length. Its q7-even-emergency tree matches the original graph.
* Absent evidence means unconfirmed in this overlay. Check for live or accepted work before scheduling. unresolved_frontier lists the first unconfirmed obligation along every open path.

## Verification scope

[Run 52179742838](https://github.com/patriciomvera/snake_box/actions/runs/52179742838) uses exactly plan.json across four standard Ubuntu jobs. Each job warms FC once under a 12 GiB memory limit and checks its complete independent subtree. Ordered inputs and every candidate are SHA-256 pinned. The checker is unchanged. The plan itself carries no verdict. C4.H2.H1 remains open.

## Per-target recovery

Numbered job JSON files retain the public Q7_LINEAGE and Q7_HF receipt fields. The lineage array begins with the candidate hash followed by every ancestor in import order. Each f entry contains byte length, SHA-256, ordered gzip/base64 chunks and chunk count. Join chunks before base64 decoding. The reconciler checks every available file and requires the complete eight-file set plus the acceptance marker, exact verdict, guard, allowed axioms, merged lint and successful client exit for warm evidence. A planned lineage alone earns no credit.

Job 161354086855 exited 137 after starting 42422313112. Its earlier four verdicts remain valid. The accepted 42422313112.lean candidate separates two definitional checks using the source's existing splice4 theorem. The first segment ends immediately before a load, and its 1,044 live changed slots are checked by fits4. The second uses carry4 with the same table. The destination theorem, antecedents and all 38,169 resolution operations stay unchanged. Pinned lint passed for SHA-256 b13509b1505ad90026e09133edb6422193153769f3c6e80fb124d4e86def01ac. The resumed job accepted it after 433.31 s Lean and 588.87 s total. The replacement is recorded in the overlay, leaving the base graph untouched. Reproduce from the original candidate given by cases.json.

```sh
python3 splice.py "$original" 12475e91d4439f204f4d009e5137a294f214a907d6ca8a3f6aa2c3ecf9a8c985 regenerated.lean
cmp regenerated.lean 42422313112.lean
```

[Job 161354087011](https://github.com/patriciomvera/snake_box/actions/runs/52179742838/job/161354087011) completed the whole 42422312 subtree. All sixteen raw receipt sets validate against the pinned graph.

[Run 52190714157](https://github.com/patriciomvera/snake_box/actions/runs/52190714157) uses resume.sh at 53b5bc9f0fc47900caa58cd53df1c7832fd3cf8d. It excludes every accepted sibling. The resume field binds the alternative terminal and its recomputed ordered chain to the base graph. Only an actual matching receipt can move this key into evidence.

[Job 161354086961](https://github.com/patriciomvera/snake_box/actions/runs/52179742838/job/161354086961) passed all 42422314 obligations except 42422314112 and 42422314121. Both hit the 1,800 second Lean timeout. The two exact alternative source files below passed static target lint. Both subsequently passed the final recovery run. They use the same splice.py method. For the larger proof, the generator also removes redundant root-term parentheses and whitespace.

| Key | Original SHA-256 | Alternative SHA-256 |
|---|---|---|
| 42422314112 | 88124d6c8a81ac17b37f5894b24f129046e82c87e5062a0c698e3d05a848a2df | 922e87fcfc722da7510e92f25f177dec7d8d431dd46548e4cc4b98532ed28710 |
| 42422314121 | 282ed0acf8cfc57a86deb0200cec4d22d883fd977c895e99102c546a15b21135 | d76376955b53b4bdf5786a3153f081406f19e8ba35e9afa273c18283fa0a6b1c |

[Job 161389519265](https://github.com/patriciomvera/snake_box/actions/runs/52190714157/job/161389519265) returned ten accepted verdicts including the exact splice4 pilot. It closed 4242231311, 4242231322 and their dependencies. The two remaining 42422313 terminals were killed with exit 137. Their replacements subsequently passed the final recovery run. For 42422313121 the emitter additionally inlines single-use proof terms and locally aliases model projections to fit the cap.

| Key | Original SHA-256 | Alternative SHA-256 |
|---|---|---|
| 42422313121 | 108b96441cfb6da4153d769e69420690bb0bb2038aa7eff5ae44ce95f06bad99 | 78624719ffec448088476fa137d7cef2bb1cb1caa53278763de1948caff1f535 |
| 42422313213 | 5eb2e533cb0f5b261e52bef53ea1465dbd858214bf212034d9e940dade544e32 | f621c31947a962f227a05ab3502bbfef3d3cbf5f07f54207aace260a092c1dbf |

## Historical 4242231 recovery command

final-four.sh SHA-256 dbdecc07d452314c3a727bdf40c20c7fb6b3ce1796c804cb1b51fe7a089e91fb selects only the four unresolved terminal keys under 4242231. Run with no arguments. The public preparation check `VERIFY_ONLY=1 bash final-four.sh` passed, including comparison against the exact ordered ancestors of all four previous jobs. The worker must be a standard Linux runner under the same 12 GiB cap. Preparation does not establish acceptance. Never dispatch without rechecking current evidence for overlap.

## Earlier parent snapshot

parent-4242231.json includes the exact raw public verdict bytes for all 43 warm acceptances under 4242231. Decode rawVerdictBase64 and verify verdictSHA256. It also binds the four exact unresolved terminal source alternatives and ordered chain hashes to the earlier rejection records. Of the 165 obligations, 161 have matching evidence. The largest closed child is 42422311, with 117 nodes including 85 audited successful checker jobs. The largest new subtree with all raw verdicts from this run is 42422312, with 16 of 16 accepted. The full 424221 chain is separately reconciled in closure.json with evidence tiers explicit. The sibling 4242234 has a separate live job and is outside 4242231.

## Recursive 4242231 audit

[Run 52204401816](https://github.com/patriciomvera/snake_box/actions/runs/52204401816) is the one-worker check of the four replacements. The final field of closure.json records the exact source overlay. The previous parent snapshot stays immutable for comparison.

The 85 earlier checker verdicts from run 51948786863 are now recovered in 51948786863-verdicts.json. Each row contains the exact job ID, group and gzip/base64 raw PUBLIC_VERDICT. The job evidence tier in closure.json retains the original references. The stronger audit in recursive-4242231.json verifies the raw verdict bytes for each supported node in the parent, including these 85, and records the exact source and ordered chain hashes. Each internal node requires its own accepted verdict and all children recursively.

```sh
d=checkpoints/q7-derived/even42422/warm
python3 "$d/seal.py" 5ebcbcf387547f64d9e92dc2ada2778443b5b7b8 | cmp - "$d/recursive-4242231.json"
```
