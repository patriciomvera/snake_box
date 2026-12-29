# C4.H2.H1 • 4242244 reduction accepted

[Single standard GitHub Actions job 162736511732](https://github.com/patriciomvera/snake_box/actions/runs/52592259683/job/162736511732) succeeded at 9787379ed45ad8d6228dfc81fe5d45c0c1a7663c. The physical plan selected only even4_delivery4242244 at 85217898b45c7dd782bebd33eb1814746c4f9e7f. Artifact ID 18176435253. No dependent case ran.

The official OMA guard passed. The kernel reported propext, Classical.choice and Quot.sound. The exact accepted source SHA-256 is 84483a5497dd929d3f7d67d9ffa9143bd6d64f3fbed3beca0a5d74ac035ea949. The raw verdict SHA-256 is 951acc99bf82b31fcdb232b5d95ab587bab5fa311c4caddd635cdfcfe4728372.

Reproduce the evidence audit with `python3 -I -B verify.py | cmp - reduction.json` from this directory. markers.txt preserves the plan and receipt lines from the job log without timestamp prefixes. The verifier decodes all eight raw files, checks their lengths, hashes and internal manifest, and verifies the staged input order, exact target, hypotheses, guard and axiom audit. It also checks the nine earlier raw verdicts in ../raw.json. No Lean execution is needed to audit the record.

This evidence supersedes the pending status of 4242244 in the frozen source preflight. Only the implication is accepted. Recursive closure still requires 42422441, 42422442, 42422443 and 42422444. The next reduction on the donor 012347 path is 42422442. Do not rerun this accepted reduction.
