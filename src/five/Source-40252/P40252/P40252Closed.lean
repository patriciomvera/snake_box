import P40252Link
import P40252Refutation
theorem Higher.checkedP40252 : Higher.Fifth.Done [0, 40, 48, 25] [7, 14, 35, 38] := by
  apply Higher.KFifth.finish (by decide) rfl (by decide)
  intro p0 d t h0 sub fit
  obtain ⟨p,h,ori⟩ := Q7.KReach.orient h0
  exact P40252.refutes _ (Q7.KReach.P40252Link.linkRoots h ori sub fit)
#print axioms Higher.checkedP40252
