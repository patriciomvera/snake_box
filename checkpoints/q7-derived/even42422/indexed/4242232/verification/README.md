# C4 even 4242232 verification

**4242232 is recursively closed, 40/40.** All 18 left and 21 right obligations passed, followed by the root. The right worker recorded Q7_LEFT_OK 161450426052 before checking the root. Its exact accepted verdict SHA-256 is 648cbb1c721eeabb6af3e7f176a8165e0f673679a3a7074df77c44abb5765b6c. The root guard passed with propext and Quot.sound. All raw evidence is in 161450426052.json and 161450426451.json. Do not rerun this scope.

This scope contains just the two required children of 4242232 and the parent. The separate sealed 4242231, unstarted 4242233 and independent 4242234 are excluded. The root reduction retains its original H definitions and main proof. Its indexed collection is generated from f4377998a9b9e48ad489b19138b8dd70a47b56ad and instantiated via the required ancestor imports. Bounded variants use the accepted splice4 method on ten replay programs with at least 30,000 archived resolutions. No trace or theorem assumption is added.

The runner verifies the public source manifest, rebuilds the indexed overlay, then checks out/scope.json against SHA-256 501fe48b3901cfc9f3be41c7b87a7c24c04d7313af8c73f2dd617f201aaebdfb. The plan visits every child before its reduction. A failed child blocks its parent. The right worker checks the root only after its own subtree and the complete left job succeed. Each worker uses one warm FC and the unchanged official checker. No verdict is implied by input validation.

Use `VERIFY_ONLY=1 bash indexed.sh left 0` or `VERIFY_ONLY=1 bash indexed.sh right 0` for source staging only. The runner SHA-256 is 87f52a7617d78eeddee36278fd1e6e898e0b9c27c8c7a5c8d1a399b4db394ba5.

[Indexed verification run 52209681300](https://github.com/patriciomvera/snake_box/actions/runs/52209681300) uses the pinned two-worker plan. Numbered JSON files contain the original Q7_HF receipt fields compressed as in the warm directory. Run `python3 verify.py ../../..` from this directory and compare stdout to result.json. The sealed sibling 4242231 is reused by exact digest.

## Separate sibling 4242234

[Job 161354086607](https://github.com/patriciomvera/snake_box/actions/runs/52179742838/job/161354086607) returned 17 accepted cases. Seven terminals exceeded 30 minutes. The job evidence in this directory is independent of the indexed 4242232 selection. [Run 52218301554](https://github.com/patriciomvera/snake_box/actions/runs/52218301554) selected exactly those seven corrected terminals after the other 17 verdicts verified.

recovery/timeouts.json contains precisely the seven original source pins, replacement hashes, ordered chain hashes and static lints. To regenerate each alternative, use the public original at 5ebcbcf387547f64d9e92dc2ada2778443b5b7b8 under checkpoints/q7-even-42422-membership and the following command with the indicated file and previous fields. The emitter is pinned at 0be1b574937a595540cd33d44f0065204b6909db. The accepted siblings and shared ancestors remain unchanged. Each alternative requires a new kernel verdict.

```sh
python3 ../../../warm/splice.py "$pkg/$file" "$previous" "$key.lean"
```
