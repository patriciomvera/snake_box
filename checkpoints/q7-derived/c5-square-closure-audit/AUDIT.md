# Square5 exact source closure audit

Pinned source revision: `423048a028ea262e93d67fce1b4c3bdaa82b5d79`, cases.json Git blob `d77f54f7b693b4190d0fabea11f4e65b8f0db8ec`, delivery queue Git blob `148b83fd2d22ab37da50380d0906cb6995dcc8a5`. No proof changes, no new checker runs and no downstream original-proposition credit.

Snapshot of completed official check steps and recovered actual PUBLIC_VERDICT records: 18 baseline accepted with receipt/verdict blobs; 577 newly reconciled distinct accepted = 595/1019 registered sources. All exact candidate source SHA-256 values come from the pinned cases table; all candidates and ordered ancestor blob SHA values match the job's head revision via Git tree comparison. The archived checker script/client pin files match the pinned source. For the three artifact-save failures, exact decoded PUBLIC_VERDICT JSON records independently confirm acceptance; other accepted rows require explicit successful OMA checker step and successful job. This is an audit of registered candidate evidence, not a new Lean check or full proof of the original.

| subtree | accepted | registered | missing |
|---|---:|---:|---:|
| root |595|1019|13|
|1|1|1|0|
|2|593|921|0|
|21|0|265|0|
|22|224|285|0|
|23|184|185|0|
|24|184|185|0|
|3|0|96|13|

Branch 23's only unaccepted source is `square5_delivery234424`, existing queued retry job `160960103217`. Branch 24's only unaccepted source is `square5_delivery243223`, single-job retry requested by parent after audit. Subtree 1 is complete; original C5.H2.H2 not complete. Branch3 needs the 13 missing sources; private Juanito replacement package not independently available here.

The 424 remaining registered candidates partition exactly into 421 existing queued/running and 3 setup-only failures. Two of the latter single-job retries were requested by parent after this snapshot; the third awaits run completion. No repeated successful jobs. See pending manifest for exact source and IDs.
