# Private streaming conversion, public source outputs

This version keeps the quaternary occupancy cuts and resumes after complete subtrees. Local checkpoints under refs/heads/checkpoint/oddGROUP contain only lint-checked Lean sources, a JSON-lines manifest with the ordered SHA-256 chain, and a frontier file. Never publish the scratch directory, its symlinks, or the bare repository wholesale.

Use the verified public source checkout at 877937c839bd3412561f77691e7b629f8b107a85 as ../inputs and the original private Q7-four-A.zip, Q7-four-B.zip and Q7-four-C.zip in the parent directory. Use Python 3.11 or later. Copy ../split.py from the converter alongside these scripts. Create a dedicated bare candidates.git and a dedicated ../lintbase checkout at OMA 26b4f6bc54ca49aa93a9f51111849daac01d9519. Stage the registered parents through 4221, 4222, 4223 and 42241 from the public manifest, under reductions. Run only one conversion per group. Keep the working directory separate from Git.

    git init --bare candidates.git
    bash queue.sh 42213

In another shell after the conversion starts, run

    bash lintqueue.sh 42213
    python3 checkpoint.py 42213

The checkpoint command is repeatable during conversion. A full output requires the end-of-stream check, no missing frontier and later official verdicts. SHA-256 identifies source, not proof. The checker and lint are not modified. The raw generated files are private scratch and do not qualify as the finalized source. Local targets are deliberately separate from the 42221 verification runner.
