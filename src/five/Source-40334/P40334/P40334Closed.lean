import P40334Link
import P40334Refutation
theorem Higher.checkedP40334 : Higher.Fifth.Done [0, 40, 48, 33] [31] := by
  apply Higher.KFifth.finish (by decide) rfl (by decide)
  intro p0 d t h0 sub fit
  obtain ⟨p,h,ori⟩ := Q7.KReach.orient h0
  exact P40334.refutes _ (Q7.KReach.P40334Link.linkRoots h ori sub fit)
#print axioms Higher.checkedP40334
