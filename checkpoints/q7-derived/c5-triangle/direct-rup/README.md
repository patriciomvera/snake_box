# Direct RUP source-only proof generation

The verified Lean core `Q7Rup.check_sound` checks positive ordered LRAT RUP clauses directly. It needs exact input clause words, local references, and exact output clauses. Its independent theorem uses only propext, Classical.choice, Quot.sound; the cross-block `gather_sound` mapping uses only propext, Quot.sound. The encoder takes the SHA-verified exact archived CNF and recovered LRAT, never invokes a solver, and emits source-only modules for actual RUP checking and exact source-to-source dependency mapping.

P40331 (one of the 13 exact triangle subgroup certificates) has an entire generated path: 127,410 reachable RUP additions and 3,635,789 hints, 91 independent proof blocks and matching assembly modules, maximum block source 418,164 bytes. The initial 39,986-hint actual packet was killed exit 137 after 78.9s in shared 9.7 GiB cloud RAM. No complete packet or subgroup acceptance is claimed for this direct engine yet; lower-memory direct per-clause checking is under development. Exact certificate-bearing generated source and raw traces are retained privately pending whole kernel replay. No false result or upstream submission.

`gen_root_links.py` recovers exact archived physical proof terms in the original root order and `gen_group_assembly.py` creates exact physical path subgroup assembly. These are generation scripts, not proof verdicts.

The adjacent verify-hf.sh is public-only, downloads/checks the exact R2 source/ancestor package at be1eb6b94cc459b1416bf130e152140ddee8309d, provisions the pinned Lean/FC dependencies, prewarms the actual imported parent once, and runs the unchanged checker. It is not an autonomous service or a paid job launch.
