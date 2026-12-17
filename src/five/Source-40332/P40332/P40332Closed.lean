import P40332Link
import P40332Refutation
theorem Higher.checkedP40332 : Higher.Fifth.Done [0, 40, 48, 33] [7, 11] := by
  apply Higher.KFifth.finish (by decide) rfl (by decide)
  intro p0 d t h0 sub fit
  obtain ⟨p,h,ori⟩ := Q7.KReach.orient h0
  exact P40332.refutes _ (Q7.KReach.P40332Link.linkRoots h ori sub fit)
#print axioms Higher.checkedP40332
