# Original Q7 LRAT/CNF certificates — restore recipe

Archive folder: `checkpoints/juanito-c5-c7/original_certificates_archive_2026-12-29/`
on branch `checkpoint/juanito-c5-c7` of `patriciomvera/snake_box`.

Contents
- `original_packages/`: byte-identical copies of the original checked packages
  `F61-checked.zip`, `Higher-5.zip`, `Five-checked.zip`, `TripleA-inputs.zip`,
  `TripleB-checked.zip`, plus the two split parts `TripleB-checked.zip.001` and `.002`.
- `h4_lrat/`: the 28 LRAT certificates from `c5_h2_h1_work/h4_proofs/`, stored as
  `<id>.lrat.gz` (gzip -9 -n), together with their `<id>.cnf` and `<id>.meta.json`.
- `SHA256SUMS`: SHA-256 of every stored file in this folder (except the manifests themselves).
- `CONTENTS.tsv`: stored file -> origin path, and for gzip files the SHA-256 and size of the
  original uncompressed file.
- `ORIGINAL_PACKAGES_MEMBERS.sha256`: SHA-256 and size of every member inside the original zips.
- `LRAT_INVENTORY.tsv`: the unique original LRAT certificates, their SHA-256, sizes, local copies,
  and where each is archived.

Restore
```bash
git clone --branch checkpoint/juanito-c5-c7 --single-branch https://github.com/patriciomvera/snake_box.git snake_box
cd snake_box/checkpoints/juanito-c5-c7/original_certificates_archive_2026-12-29
sha256sum -c SHA256SUMS                      # every stored file

# h4 LRAT certificates: decompress and check against CONTENTS.tsv
mkdir -p restored && for f in h4_lrat/*.lrat.gz; do gzip -dc "$f" > restored/"$(basename "${f%.gz}")"; done
awk -F'\t' '$3 ~ /\.lrat\.gz$/ {sub(/^h4_lrat\//,"",$3); sub(/\.gz$/,"",$3); print $5"  restored/"$3}' CONTENTS.tsv | sha256sum -c -

# original packages: extract
for z in original_packages/*.zip; do unzip -q "$z" -d restored/"$(basename "$z" .zip)"; done

# split archive: TripleB-checked.zip = part .001 followed by part .002
cat original_packages/TripleB-checked.zip.001 original_packages/TripleB-checked.zip.002 > restored/TripleB-rejoined.zip
cmp restored/TripleB-rejoined.zip original_packages/TripleB-checked.zip && echo split-archive-ok
```

This archive stores the original certificates only. It does not re-run any checker or LRAT verification.
