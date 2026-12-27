# Public verification entry point

Run only after reconciling receipts and active assignments. The runner does not dispatch jobs. It accepts one explicit package and one to sixteen distinct suffixes belonging to that package. There is no automatic all mode. It excludes 42221 and 422124 and does not accept any 421 keys.

    PLAN_ONLY=1 bash run-public.sh 42234 42234 422343411111
    VERIFY_ONLY=1 bash run-public.sh 42234 42234 422343411111

The first mode checks selection syntax. The second fetches the immutable public source metadata, verifies the complete package mapping and checks SHA-256 for each selected file and all its ordered imports. Without either variable, use the same arguments only in a dedicated authorized Linux worker. It warms one pinned FC checkout, uses the original checker, saves bounded Q7_HF_RECEIPT records per candidate and refuses unexpected checkout changes. Preserve worker output. The source selection does not detect live jobs in other environments.

Source revision 7d923865ba31ab4b2c13bf9c09027958fac3e0a2. The complete recursive manifest is pinned at 43aaa6075c73a05fd18917c57f669448837bee2d with SHA-256 99e6dac7942addf8969359cb39fea76a0cdb48bfbec700902769515f339b0fad. The runner SHA-256 is f0e6ff3abd130e220870e2bcf2e4d067822ce9682c07fb4f82145921aaefc360.

Source verification passed for the split JSON of 42234 with keys 42234 and 422343411111, and for ordinary JSON of 42233 with key 42233. Duplicate, empty, cross-package and excluded 42221 selections were rejected. No official runner jobs were launched in these tests.
