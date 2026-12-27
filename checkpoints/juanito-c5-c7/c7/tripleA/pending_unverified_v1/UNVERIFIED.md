# TripleA pending leaves: UNVERIFIED candidate sources

Nothing in this folder has been accepted by the kernel. These are exact emitter_v1_1 outputs, including the t356u splits of leaf[119] and leaf[208], packed at local commit 1173ca54. No banks, no credentials.
- leaves/ has 239 candidate sources; reductions/ has 139 ancestor reductions (6 base + 133 TripleA, all locally kernel-accepted); manifest.json holds lineage, live_steps, SHA-256 and the 20 shards balanced by live_steps.
- runner/verify_tripleA_shard.py reproduces verify_tripleA_leaf.py against the unchanged checker 26b4f6bc (oma-objects.txt lists its 15 SHA-256). runner/verify-tripleA.yml.inactive is a reference workflow and is NOT activated.
- LOCAL_CLAIMS.json lists the accepted leaves and the leaves the local box checker has active or reserved. Do not run those; take any other leaf that is not in accepted. It is updated on every acceptance.
