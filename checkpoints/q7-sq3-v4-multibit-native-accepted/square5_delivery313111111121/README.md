# Nine-literal C5 representative: native time limit only

Candidate group square5_delivery313111111121. Exact original V4 commit dc91bafac59e23dd16c4b63dc756612edd34c31c, original source SHA 2b2e8d203d3136c60326de9998087eb67dd37d440df5f4a5e8beba361c938152. Corrected source SHA 92019fd8625991cad2c1ab89a9f524d5d652b08f2907ad7c763051a6be017ea5. Only explicit bitwise-or proof body repair; 4096 packed replay steps and exact statement/payload preserved. Native unchanged checker 26b4f6bc, Lean 4.33.1, lint passed and warm ancestry compiled; terminal rejected at natural 30-minute timeout (1811.71s Lean, 1886.57s total). 24.8GB private process memory was observed with paging. This is not accepted or a mathematical rejection. No original credit.

For a dedicated 32GB worker, after ensuring the exact candidate is not active or already accepted, clone/fetch this commit plus immutable V4 parent. Run:
```
python3 prepare-hf.py /path/to/clone /path/to/new-package
cd /path/to/new-package
GROUP=square5_delivery313111111121 bash check-leaves.sh check /path/to/dedicated-prewarmed-work
```
The package copies byte-identical pinned helper scripts from V4 and reconstructs manifest hashes for the one candidate. Use pinned probe and cache warm first only if needed; fail fast if Mathlib is unavailable; no checker modifications.

SHA256
f8d410e88780de5031e705cf895a04464cafa4da6e01840b0a7c0899518b464d  candidate.txt
187e09071f411d63e1dbc8816c127b371e2350e3d9e795b63b3da50cad93c914  input-manifest.json
d858cc3710ec3bf2e52e2d1aa0fc06c8aa008f32d16012a86c970c2f2cc14391  lineage-paths.txt
a30a86b6898f4df22af22c6d85dcbb32b4da38d9bdd4cb27f7774f0a7b61b53f  lint.json
167aa845f118a284308f0dd43e575c65e89cd106d7f407b8d5d593b6347c6ddd  verdict.json
c1ddafdff77763fd76e5f98f379eed11a210a0735ed48303c8e0cc9d22ae3e16  check.log
436502e0b01936d4f71cb5e19596e43aeb9dbb9b23df4af5703b821a5d9d0e36  repair.patch
92019fd8625991cad2c1ab89a9f524d5d652b08f2907ad7c763051a6be017ea5  candidate-fixed.lean
