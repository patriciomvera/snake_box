import P40351Link
import P40351Refutation
theorem Higher.checkedP40351 : Higher.Fifth.Done [0, 40, 48, 35] [24] := by
  apply Higher.KFifth.finish (by decide) rfl (by decide)
  intro p0 d t h0 sub fit
  obtain ⟨p,h,ori⟩ := Q7.KReach.orient h0
  exact P40351.refutes _ (Q7.KReach.P40351Link.linkRoots h ori sub fit)
#print axioms Higher.checkedP40351
