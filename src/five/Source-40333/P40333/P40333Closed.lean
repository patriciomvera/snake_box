import P40333Link
import P40333Refutation
theorem Higher.checkedP40333 : Higher.Fifth.Done [0, 40, 48, 33] [25, 38] := by
  apply Higher.KFifth.finish (by decide) rfl (by decide)
  intro p0 d t h0 sub fit
  obtain ⟨p,h,ori⟩ := Q7.KReach.orient h0
  exact P40333.refutes _ (Q7.KReach.P40333Link.linkRoots h ori sub fit)
#print axioms Higher.checkedP40333
