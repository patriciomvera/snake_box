# C4 even 012347 branch 42422442342 checker receipts

Run [52343147937](https://github.com/patriciomvera/snake_box/actions/runs/52343147937) used workflow commit 48f74af675d70cde342de93e381b1a4047e1a49f. The original second worker stopped before checker setup. Run 52354771530 supplied the second group. The audit records supplementary run pins. Each numeric JSON file contains the original Q7 lineage and raw receipt chunks by candidate from that worker. Under each f key the fields are byte count, SHA-256, ordered gzip/base64 chunks and chunk count. Only audited accepted entries contribute to the seal. The roots list gives maximal complete subtrees.

Use Python 3.11 or later. Run python3 audit.py /path/to/kit [0-9]*.json and compare stdout with seal.json. Use kit from 0f504d1d68e66b954542fdfe536a4e7080ea6246 under checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/42422442342/kit/. This seal covers only the listed subtree within C4 even.
