# Q7 gate handoff contract (source integrity → preflight → actual → closure)

Each exact gate and group use immutable source references and an explicit owner. An accepted node is keyed by **(exact target, SHA-256 of current candidate source, checker pin)**, never a display label or historical receipt. Group status is not an original-proposition verdict.

## Required gate fields
- `group_id`: stable whole logical subtree/transition; `original_target`: one of the fixed originals; `group_root`: exact target and expected recursive closure.
- `key`, `kind`, `target`, `candidate_file`, `source_ref`, `source_path`, `source_sha256`, `source_bytes`, `subgoal_count` and exact ordered child targets (empty for terminal proof).
- `checker_pin`, `toolchain`, `checker_blob_pins`; exact provider runner/validator/stager SHA.
- `ordered_ancestors`: ordered array of { exact target or reduction module, file, SHA-256, source_ref, actual status, receipt_ref, verdict_sha256, raw_sha256 map }; explicitly distinguish official pinned ancestors from proposed verified ancestors. Same-group predecessor may be pending only when the runner fail-stops before its dependent.
- `source_inventory`: complete group expected node keys, expected edges, coverage/partition manifest, exact digest; child/parent imports audited against source and declared node relation. Never infer acceptance from source or from the completeness of a file list.
- `claim`: named owner, immutable reservation/exclusion evidence, exclusion applied status, exact exclusive node-key set, any externally owned prerequisite, fresh timestamp, dedup result against accepted/live/reserved targets. Held if any missing dependency or unconfirmed ownership.
- `preflight`: static lint exact source/target/ordered inputs, exact selector and provider physical PLAN_ONLY, runner SHA and resource envelope. Independent replay/source transformation audit where applicable; no theorem credit.
- `allocation`: exact gate keys and provider, maximum workers and resource cap, authorization evidence; no admission of unallocated scopes.
- `actual`: provider run/job/attempt, artifact ID/digest, exact raw file hashes, target/source lineage, guard, allowed axioms, check exit, verdict, elapsed, peak RSS; no credit unless actual unchanged checker accepted for current source. Preserve failures and never repeat accepted.
- `closure`: reference-only recursive audit with complete expected source node/edge set, exact accepted current-source receipts, zero dangling child dependencies, remote immutable readback. Original credit only when full original closure verified.

## Roles
Source integrity specialist owns claims, dedup, exact ordered lineage/raw prerequisites and immutable source+graph handoff. Preflight specialist verifies exact transport/runner/selector and produces a held execution package. Allocation specialist reserves only fresh disjoint capacity. Reconciliation specialist audits actual raw target/source/order/guard/axioms and publishes recursive closure, then updates claim/dedup ledger. Every transition must carry immutable references; no private certificate material or credentials.

## Current example
ZH5.H2 137 exclusive reservation: source audit `3b9484af813300cb99a39d5af3a2d1794febb61c`, owner Kai and Juanito exclusion confirmed issue comment8189630301. Shared ancestors queue697/837 remain Juanito-owned until both exact actual receipts; held scopes 53/58/26. Do not run any reserved descendant before required ancestor and clean claim. Existing U19 actual scopes are not new-dispatch candidates.
