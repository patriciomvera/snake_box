# C4 even 001247 checker receipts

Run [52323842949](https://github.com/patriciomvera/snake_box/actions/runs/52323842949) used workflow commit 79518c404a19a819ad0ff85420e4666529bb577f. Each numeric JSON file contains the original Q7 lineage and raw receipt chunks by candidate from that worker. Under each f key the fields are byte count, SHA-256, ordered gzip/base64 chunks and chunk count. Only audited accepted entries contribute to the seal. The roots list gives maximal complete subtrees.

Use Python 3.11 or later. Run python3 audit.py /path/to/kit [0-9]*.json and compare stdout with seal.json. Use kit from 5ac365ead0363807c43388f33e3ecba97e803861 under checkpoints/q7-derived/even42422/indexed/424224-plan/001247/hf/kit/. This seal covers only the listed subtree within C4 even.
