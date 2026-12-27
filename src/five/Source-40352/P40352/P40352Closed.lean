import P40352Link
import P40352Refutation
theorem Higher.checkedP40352 : Higher.Fifth.Done [0, 40, 48, 35] [7, 11, 37] := by
  apply Higher.KFifth.finish (by decide) rfl (by decide)
  intro p0 d t h0 sub fit
  obtain ⟨p,h,ori⟩ := Q7.KReach.orient h0
  exact P40352.refutes _ (Q7.KReach.P40352Link.linkRoots h ori sub fit)
#print axioms Higher.checkedP40352
