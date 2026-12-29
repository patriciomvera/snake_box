# Held C4 even replacement lanes

Source c3f144c0126c4ff34c2690180e81fc43e211dadc. Both provider selectors fetched pinned public bytes, checked the prior run 52602606599 raw receipts and static audit, and materialized a fresh package excluding the rejected steps and accepted ancestors from the schedule.

Reproduce with PLAN_ONLY=1 bash run.sh 012347 0 or PLAN_ONLY=1 bash run.sh 333356 0. Compare stdout byte for byte with the corresponding .plan. No Lean execution in planning mode.

Pending fresh allocation and live deduplication. Use one independent free standard worker per lane, no matrix cancellation between lanes. Warm once per lane. Each lane gates children on the accepted reduction, stops at the first failure and reports measured GNU time and peak RSS. Do not restart a partially accepted schedule.

* 012347 uses 4242244232223 then H3, H1, H2.
* 333356 uses 4242244423233 then H3, H2, H1.

The OMA checker remains pinned at 802f9f5af5322212e4719d7f482b750c29cf6ea6. No replacement verdict or original closure is claimed.
