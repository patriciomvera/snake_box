import P40251Link
import P40251Refutation
theorem Higher.checkedP40251 : Higher.Fifth.Done [0, 40, 48, 25] [11, 26, 31] := by
  apply Higher.KFifth.finish (by decide) rfl (by decide)
  intro p0 d t h0 sub fit
  obtain ⟨p,h,ori⟩ := Q7.KReach.orient h0
  exact P40251.refutes _ (Q7.KReach.P40251Link.linkRoots h ori sub fit)
#print axioms Higher.checkedP40251
