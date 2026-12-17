# Four crossings in Q7

Use official Linux x86_64 Lean 4.33.1 at commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The other tools are Bash,
Python 3.12, GNU coreutils, diff, unzip and xz. No SAT solver is needed.

## Replay from the checked baseline

Extract Q7-four-A.zip, Q7-four-B.zip and Q7-four-C.zip into one fresh directory. This places the nine Q7-######.zip
archives named by CERTIFICATES.sha256 beside replay.sh. The combined
script imports Both.olean and its dependencies. It never builds earlier
budgets. The second argument is the directory containing the prior
Both.olean and EndPorts.olean. Put the checked coverage, ledger and
donor object directories after it. The script discovers the previous
twelve Q7-###### object directories within the Both directory or you can
append those absolute directories explicitly. For example

    bash replay.sh /path/to/foundation /path/to/budgets-22-24 \
      /path/to/coverage/build.XXXXXX /path/to/ledger45 \
      /path/to/001247 /path/to/003356 /path/to/012347 /path/to/333356 \
      /path/to/012556 /path/to/033355 /path/to/112466 /path/to/123555 \
      /path/to/112346 /path/to/123355 /path/to/123556

Keep all dependencies on disk. Allow 16 GiB of RAM and 20 GiB of free
working space in addition to the baseline. The command runs the new
proofs serially. Repeat it in the same directory to resume recorded
resolution checkpoints. Use a fresh directory for independent verification.

The external archive hashes are in EXTERNAL.sha256. The prior budget
bundle contains the coverage and ledger sources in prior/ and the prior
twelve certificate ZIPs. It describes the existing object layout and
dependencies. The original foundation and eight initial donors remain
external. The complete 001247 directory also provides a valid foundation.
The standalone foundation ZIP is Q7-cuatro-cruces-base-Lean-verificada.zip
with SHA-256 ec7c659d76728c375ae567ff36670f5a74b55925dbdd4b07fb95098509404888.

To test one new family separately, extract that family ZIP into its
own directory and use bash replay.sh /path/to/foundation there. Add
derive as the second argument for input reconstruction only.

## Proof structure

Census.evenAdmissible isolates the earlier use of b+d = 22 or 24.
The pairParity equalities for the two opposite runs need their length
parities to agree. The other filters are independent of that total.
Census.oldAll combines the eight original donors and their transfers
with Census.batch and Census.last45. They quantify over the budget
predicate. Census.allEven hence excludes all even totals without a
new refutation. No historical budget-21 predicate is assumed.

For an odd total the four port colors split three to one. The three
same-color double columns have at most six occupied neighbors in total.
Their opposite color has exactly eight projected holes. Consequently the
union of their neighborhoods has size at most 14. Lean checks the sorted
six-column enumeration, the independence and color tests, and this union
bound. The 244 ordered candidates reduce to 108. Census.routeOdd verifies
all 108 explicit maps to nine port sets. The map applies the listed bit
permutation to the chronological tuple, then XOR. The target order is
kept until the membership theorem proves that order is irrelevant.

For each target set, count one unit for an odd hole and one unit for
each incidence of an occupied odd vertex with the three even ports.
The sum is at most 14. Every vertex in the neighborhood union costs at
least one unit. Outside holes and occupied shared neighbors consume
extra units. An occupied triple neighbor consumes two extra units.
The four unions of size 14 allow none. The five unions of size 13
allow one. This proves the unit and pair clauses used with the induced
degree constraints. No relaxed solver result is accepted directly.
The certifying model is proved from an actual path. Each dependency
of the empty clause is checked by Lean using binary resolution.
The ordered images, source pins, audit and input checks are included.

Census.remaining_of_nine reduces the precise premise in the previous
bundle. Census.otherBudgets proves it and Census.four_crossings_impossible
applies Census.four_of_other_budgets. The conclusion concerns the
imported SnakeAllCrossings.CaseWitness 4 only.

## Checked result

Census.four_crossings_impossible proves ¬ SnakeAllCrossings.CaseWitness 4.
The final audit is in audit.log. All nine membership audits and the
fresh input reconstruction logs are under verification/. On this 16 GiB
machine the final import took about 23 minutes under memory pressure.
More RAM is advisable for a combined replay. The verification used
existing checked Linux objects for the dependencies and did not re-run
the pre-existing budget proofs.
