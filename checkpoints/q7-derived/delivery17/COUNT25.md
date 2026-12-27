# C2.H3.H1 size exception, pending

This alternative packages the sixteen archived charts and the locally audited closedChartTarget with the count argument from closed25/LocalClosed.lean. It does not access private upstream declarations. The exact target and pinned ancestor hashes are recorded in closed25. From delivery17 run

    dest=$(mktemp -d)
    python3 count25.py "$dest" | diff count25.txt -
    (cd "$dest" && sha256sum *.lean)

The generated replacement is 2,575,712 bytes (2516 KiB rounded up). The standard client cap is 524,288 bytes. Do not run it as an official submission until permission for the exact file and applicable upstream limit are confirmed. The prior official size rejection applies to the earlier export. The new file has a reproducible digest only. Its flattened elaboration and resource cost are unverified. The local audit in closed25/exact.log covers the imported assembly. No official credit.
