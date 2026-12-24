# Local checks of the last C3.H2.H2 leaf components

In a scratch copy run the first two commands for SoloAtlas and SoloLink in ZERO25.md, then run

    for k in VCheck ValidateOdd17 SmallOdd20; do
      /usr/bin/time -v lean -j1 -s65536 -o "$k.olean" "$k.lean" || exit 1
    done

VCheck tests the validator parametrically with the table lookup as an explicit premise. The public files discharge this premise using the actual tables. ValidateOdd17 checks the extra one-flip chart. The extra three-flip diagnostic initially timed out after 150 seconds at 10,822,576 KiB peak RSS. SmallOdd20 uses the same list order and references with one left row per lemma in the seven large products. Groups contain 286 or 99 entries. The proof combines the checks by flatMap_append and zip_append. The resulting local test finished in 326.205 seconds at 5,413,296 KiB. Timings in block-tests.json cover only these local components. They do not authorize credit without the full official receipts.
