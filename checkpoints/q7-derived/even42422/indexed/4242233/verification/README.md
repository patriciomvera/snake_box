# C4 even 424223 recursive verification

**424223 is recursively closed at 260/260.** Every required node has an accepted verdict, a matching source and ordered chain, and a successful guard. The audit records 168 uses of propext, Classical.choice and Quot.sound and 92 uses of propext and Quot.sound. No descendants are open. The full C4.H2.H1 still requires separate branches.

The result.json SHA-256 is `14e5e61acf4d81913a2da868a651a1cf8915e7b8db6b3eae1e64a98e1e3a73d3`. No further checker jobs are needed for 424223.

The [original parent reduction](https://github.com/patriciomvera/snake_box/actions/runs/51681983077/job/159759393698) was accepted with four hypotheses, OMA guard OK, propext and Quot.sound. Its original receipt and verdict are preserved byte for byte from 5ebcbcf387547f64d9e92dc2ada2778443b5b7b8 under checkpoints/q7-derived/delivery17. Its source hash and ordered chain match this graph. No parent recheck is needed.

The audit reuses the sealed 165-node 4242231 result and the 40-node and 24-node results for 4242232 and 4242234 at c2d24e2372995d07c247ee127a9688f44c6b76b4. The [remaining run 52228697158](https://github.com/patriciomvera/snake_box/actions/runs/52228697158) selected exactly the 30 previously unverified 4242233 nodes. Each child subtree runs in postorder. Job 161511262466 passed all 13 left targets. Job 161511262818 passed the 16 right descendants, recorded Q7_LEFT_OK 161511262466 and then passed the root reduction. The exact root verdict SHA-256 is 5f2980fd171dadd86350f651c752ca6c296e30f9e172d2891a31cc9d11f66db1.

The source-only runner is pinned at 5b40a9ac5973228cd55c2d4a538f3235d4470f64. The two preflight commands `VERIFY_ONLY=1 bash indexed.sh left 0` and `VERIFY_ONLY=1 bash indexed.sh right 0` verify the published inputs and selectors. The indexed claims use the required parent chain. Twelve large terminal proofs use the bounded splice of the same archived replay. No accepted source is changed.

From this directory reproduce the evidence check without running Lean.

```sh
python3 verify.py ../../.. | cmp - result.json
```

The job JSON records preserve exact raw bytes. Concatenate the chunk array in each f entry, base64 decode, then gzip decompress. Verify the byte length and SHA-256 in that entry. The script checks target, source, ordered ancestry, lint, client exit, guard and axioms before joining the four branches.
