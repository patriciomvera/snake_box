import P40331Link
import P40331Refutation
theorem Higher.checkedP40331 : Higher.Fifth.Done [0, 40, 48, 33] [34] := by
  apply Higher.KFifth.finish (by decide) rfl (by decide)
  intro p0 d t h0 sub fit
  obtain ⟨p,h,ori⟩ := Q7.KReach.orient h0
  exact P40331.refutes _ (Q7.KReach.P40331Link.linkRoots h ori sub fit)
#print axioms Higher.checkedP40331
