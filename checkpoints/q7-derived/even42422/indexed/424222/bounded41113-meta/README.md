# Held single-target public runner

No job dispatched. Coordinator must check active work and fresh receipts before any allocation. Prefer free capacity for the new six-block source. Only one worker may own this target.

The original unused alias was fixed before job 161685149850. That corrected source was killed with exit 137. This separate candidate repacks the indexed trace as six consecutive parts with at most 11,038 resolutions per part. See bounded.json for the exact token digest and carry sizes. Memory use and kernel verdict are unknown.

Source package at 6bf4f61c69442041fa57caa8ceaf06898c74ea00. Runner SHA-256 4e6498a7112b1dbfd0f80b92a7de7ad5d6134ec9071a7783d6e4318da31f52a0. Verify this digest before use. From the 424222 folder the dry check is

    VERIFY_ONLY=1 bash hf41113.sh bounded 0

For an allocated worker only, launch with a numeric allocation ID as the second argument. Use a clean amd64 Linux image with git, curl, Python 3, tar, gzip, gh and CA certificates. No secrets. Public downloads are required. Set the provider timeout to 90 minutes including setup. With the observed HF Jobs cpu-upgrade rate of USD 0.0005/min, 8 vCPUs and 32 GB, this caps compute at USD 0.045 at that rate. Recheck the live rate first. Use pipefail and preserve stdout and stderr in full.

    set -o pipefail
    bash hf41113.sh bounded "$ALLOCATION_ID" 2>&1 | tee hf41113.log

Capture Q7_LINEAGE, Q7_HF_HASH, Q7_HF_RECEIPT and final status. Require all eight files, the exact accepted target, input lineage, OMA guard and allowed axioms. No ledger change on timeout or a missing receipt.
