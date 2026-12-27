# Alternative per-learned-clause source generation (not yet data-packet verified)

The four exact pure donor assertions and archived inputs are unchanged.
No fresh solver, path search, model, physical clauses, or target were created.
Use only the same three SHA-pinned historical used-root subsets and four
conditioned replacement LRATs bound in MODULES.json and provenance/.
The generic checker soundness theorem Q7Rup.testList_sound was
kernel-verified by the C5 triangle team with the permitted axioms.

The shared 9.7 GiB cloud's actual 40k-hint Store packet ran out of memory
(exit 137). The alternate List implementation also ran out of memory
on its first 480-addition, 3041-hint, 773-input, 400-output packet,
259790 source bytes: exit 137 after 54.1s while approximately 2.6 GiB was
available on that shared executor. Neither run returned a theorem verdict.
Do not mistake a source-ready project or an engine soundness lemma for a
successful final donor theorem.

The complete original Store-based modular source package is preserved
privately; its exact public hashes and deterministic generators are at the
parent checkpoint. We have not generated another hundreds-of-MiB duplicate
List package or rerun the solver. For a dedicated worker, first prove a real
packet under the stock Lean kernel with sufficiently measured memory.
If this alternate engine is suitable, regenerate the exact same four donor
groups using gen_list_project.py. It changes only the emitted B proof
modules to a separate genuine theorem for every learned clause; physical
root link proofs, trimmed ordered antecedents, exact provider dependencies
and final assertions are unchanged. Each local RUP packet is independently
simulated and hashed. The B modules import only RupList5/RupReplay5/Lean;
physical model and final modules still use the exact pinned Mathlib.

Copy this directory's generator and engines alongside the existing
checkpoint's generator and physical model; also extract the exact private
conditioned inputs and original linker sources where expected by the
original generators. From that input directory, run:
 
    python gen_list_project.py
    DONOR_PROJECT=list-project python add_unit_audits_list.py

Use newly generated source checksums and a fresh build output directory.
The original build.sh applies unchanged once the new full source project's
SHA256SUMS and build order are generated. Ensure all four original
physical unit audits and final FourShared5.exclude axiom audits pass.
No claim of current Left to Solve single-file compatibility; this is a
controlled modular source package and needs a maintainer-approved format.
