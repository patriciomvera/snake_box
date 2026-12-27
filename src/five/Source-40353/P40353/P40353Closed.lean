import P40353Link
import P40353Refutation
theorem Higher.checkedP40353 : Higher.Fifth.Done [0, 40, 48, 35] [13, 31] := by
  apply Higher.KFifth.finish (by decide) rfl (by decide)
  intro p0 d t h0 sub fit
  obtain ⟨p,h,ori⟩ := Q7.KReach.orient h0
  exact P40353.refutes _ (Q7.KReach.P40353Link.linkRoots h ori sub fit)
#print axioms Higher.checkedP40353
