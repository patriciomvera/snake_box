# C4 odd 42221 verification

Source pin e6dd0073a79e1cb07f4d33272a1172ffce902d09. Runner SHA-256 fd74ba6b4d06fb4347ee5ca3160c374ce7e45f206640d57e73a697a6a7026f6e. No automatic dispatch. Each worker runs exactly one shard. The separate 422124.tsv is a planning file only. Numeric IDs in the tables have the prefix odd4_delivery in cases.json. Each table records the exact ordered source ancestry after the four upstream OMA reductions.

    PLAN_ONLY=1 bash run.sh A
    VERIFY_ONLY=1 bash run.sh A
    bash run.sh A

Replace A with B, C or D for the other workers. Exclude every already accepted or active assignment before launch. To resume, append only explicitly outstanding keys within that shard, for example `bash run.sh A 42221`. A key outside its shard, or a repeated key, is rejected. The four lists partition a parent-first traversal by estimated resolution cost. Ancestors in another shard are imported as exact staged Lean sources, never separately checked as candidates by that worker.

Each run uses a new private temporary directory. It verifies the pinned public manifest and SHA-256 of every downloaded source, warms one FC, fetches the pinned OMA checkout once, then copies a clean checkout per candidate. It retains generated FC files separately between cases and keeps the build cache. Q7_HF_HASH gives the original byte count and SHA-256. For each group and file, concatenate the numbered Q7_HF_RECEIPT fields in order, base64-decode and gzip-decompress. Check the raw byte count and hash, checked.sha256 and the actual verdict. A Q7_HF_UNVERIFIED record is not a pass. Nonzero final exit indicates at least one incomplete candidate.

No branch closure is implied by a shard finishing. Reconcile every expected key, ordered input hash, guard, axiom report and candidate hash before credit.
