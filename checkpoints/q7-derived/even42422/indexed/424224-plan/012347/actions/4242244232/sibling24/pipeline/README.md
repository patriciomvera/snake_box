# C4 even donor 012347 — sibling 42422442324

Held for capacity allocation. No new checker verdicts or dispatches. Only the four child postorders are selectable. Each selected worker uses one pinned environment, audits dependencies before a reduction and stops on a failed verdict. The common parent is absent from every selector.

|Selector|Nodes|Estimated minutes|Observed-rate range, minutes|
|---|---:|---:|---:|
|424224423241|30|98|86–129|
|424224423242|32|104|91–137|
|424224423243|14|49|43–65|
|424224423244|21|71|62–93|

With four slots the estimated critical path is 104 minutes before the separately gated parent. With three, run 241 and 242 concurrently with 244 then 243 on the third slot, approximately 120 minutes. Estimates exclude queue time. The previous standalone parent took 12.6 minutes including setup. Each estimate uses the mean setup of four prior groups (406 seconds) plus their total time from first begin to last acceptance divided by 94 (182.8 seconds per target). Ranges apply each observed group's setup and rate separately. They are illustrative, not timeout bounds. See timing.json for actual GitHub log timestamps and summed checker time.

## Verification

The immutable runner, source kit, selectors and exact file map are in pipeline.json. For any node concatenate common_ordered_ancestors and its tail in that order. Append the source hash and fold pairwise SHA-256 over the raw digest bytes starting with the first hash. The result must equal chain. All paths are relative to the kit. The 13 common ancestor hashes are identical to the sealed 42422442323 root's ordered imports. Its receipt cannot be used as a sibling import.

The public selector outputs use the pinned remote sources. Before actual allocation refresh the active and accepted sets, excluding any overlap. At the provider require the pinned runner digest, PLAN_ONLY=1 with the selector and numeric run ID, one exact Q7_PLAN line matching the corresponding public plan and PLAN_ONLY_OK. Use one warm worker per group with unchanged OMA checker, Lean 4.33.1 and the 12 GiB limit. Never rerun a group after partial acceptance. The next residual selector must first remove accepted targets. Recorded lint SHA-256 values refer to the pinned static lint outputs. Actual guard, axiom and kernel checks are pending for this sibling.

## Receipt ingestion

accepted23.json indexes only the sealed sibling's 95 actual receipts. Each entry identifies a job, exact source, ordered chain, target, checksum and verdict. Its raw map gives the immutable public JSON URL and SHA-256 per job. Stage only new 42422442324 accepted raw records separately in numeric JOB_ID.json files using the same format. Run python3 audit98.py KIT JOB_ID.json ... to validate the raw evidence and compute recursively sealed roots. With no files the expected result is empty and 98 outstanding. After all four groups, require exactly 97 accepted and only 42422442324 remaining before preparing its single join. Full closure requires exactly 98 accepted and that one root. No credit accrues to the original proposition at either intermediate gate.
