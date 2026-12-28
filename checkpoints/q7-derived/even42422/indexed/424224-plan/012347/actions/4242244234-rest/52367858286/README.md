# C4 even 012347 H4 siblings checker receipts

Run [52367858286](https://github.com/patriciomvera/snake_box/actions/runs/52367858286) used workflow commit e0ae8361137dfe6461dcd4b4a403ca825211a4dc. Each numeric JSON file contains the original Q7 lineage and raw receipt chunks by candidate from that worker. Under each f key the fields are byte count, SHA-256, ordered gzip/base64 chunks and chunk count. Only audited accepted entries contribute to the seal. The roots list gives maximal complete subtrees.

Use Python 3.11 or later. Run python3 audit.py /path/to/kit [0-9]*.json and compare stdout with seal.json. Use kit from fe66cb6e2c9f599b599df21a967383320bf58728 under checkpoints/q7-derived/even42422/indexed/424224-plan/012347/actions/4242244234-rest/kit/. This seal covers only the listed subtree within C4 even.
