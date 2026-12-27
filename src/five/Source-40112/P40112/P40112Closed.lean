import P40112Link
import P40112Refutation
theorem Higher.checkedP40112 : Higher.Fifth.Done [0, 40, 48, 11] [21, 55] := by
  apply Higher.KFifth.finish (by decide) rfl (by decide)
  intro p0 d t h0 sub fit
  obtain ⟨p,h,ori⟩ := Q7.KReach.orient h0
  exact P40112.refutes _ (Q7.KReach.P40112Link.linkRoots h ori sub fit)
#print axioms Higher.checkedP40112
