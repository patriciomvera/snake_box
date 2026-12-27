# Exact C4 odd 4213 residual manifest — no dispatch

4213 is source-complete with 369 exact required nodes. 23 actual successful named official-client jobs are already accepted and must not be repeated. 346 exact residuals are identified by original run/job ID: run A51971111868 has 211 (210 cancelled before checker, one cache-probe setup failure whose checker was skipped); run B51972248303 has 135 cancelled before checker. No canceled job has a successful checker step. All369 run/current case mappings and 375 distinct candidate/ancestor Git blobs match exactly, no source mismatch. Exact ordered source hashes, recursive chain digest, target, original job IDs and statuses in residual manifest.

Both original workflow matrices have independent standard ubuntu-24.04 verify jobs; no dependent accepted jobs to rerun. Public standard compute is free per GitHub billing documentation, while artifact/cache storage is separate. Failed-only rerun excludes previously successful jobs, but official documentation does not explicitly guarantee canceled jobs included. Try run A first and inspect actual attempt2 scheduled keys before B; if canceled jobs not retried, prepare a new exact residual matrix. Do not re-run all jobs or launch 346 individual retries (50 attempts per run limit).

Official references:
- https://docs.github.com/en/actions/how-tos/manage-workflow-runs/re-run-workflows-and-jobs
- https://docs.github.com/en/rest/actions/workflow-runs
- https://docs.github.com/en/billing/concepts/product-billing/github-actions

No new Lean checks, Actions dispatch, other branch change or original-proposition credit.
