# C4.H2.H1 verification overlay

Use [the immutable original graph](https://github.com/patriciomvera/snake_box/blob/5ebcbcf387547f64d9e92dc2ada2778443b5b7b8/checkpoints/q7-derived/even42422/index.json) and join closure.json by numeric key, stripping even4_delivery. Key 0 is the original. Each key has the ordered children formed by appending 1 through subgoals (drop the initial 0). The graph commits to each source and ordered ancestry. The overlay verifies all graph rows against source manifests before reporting closure. A node closes only when its own evidence and every child's evidence are present.

Reproduce from a snake_box checkout with both source_pin and supplement commits fetched, using normal Python 3.11+.

```sh
d=checkpoints/q7-derived/even42422/warm
python3 "$d/reconcile.py" 5ebcbcf387547f64d9e92dc2ada2778443b5b7b8 | cmp - "$d/closure.json"
```

## Evidence

* registered uses the delivery17 receipt paths and SHA-256 plus raw verdict, target, guard and axiom audit at source_pin.
* job records run and job IDs from the 001256 and 112256 public closure audits under checkpoints/q7-derived at supplement. Each successful checker step is tied to matching source and ordered ancestor blobs. This tier has no independent raw verdict here.
* followup and native use actual verdicts under c4-001256-closure-audit and c4-001256-native-checks at supplement.
* emergency uses the six raw compressed public verdicts in emergency.json from run 52062104402 at emergency_pin. Each row contains the job ID, pairs of group and base64 gzip verdict, and retrieved job log length. Its q7-even-emergency tree matches the original graph.
* Absent evidence means unconfirmed in this overlay. Check for live or accepted work before scheduling. unresolved_frontier lists the first unconfirmed obligation along every open path.

## Verification scope

[Run 52179742838](https://github.com/patriciomvera/snake_box/actions/runs/52179742838) uses exactly plan.json across four standard Ubuntu jobs. Each job warms FC once under a 12 GiB memory limit and checks its complete independent subtree. Ordered inputs and every candidate are SHA-256 pinned. The checker is unchanged. The plan itself carries no verdict. C4.H2.H1 remains open.
