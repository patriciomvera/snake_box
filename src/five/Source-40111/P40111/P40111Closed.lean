import P40111Link
import P40111Refutation
theorem Higher.checkedP40111 : Higher.Fifth.Done [0, 40, 48, 11] [7, 13, 19, 31] := by
  apply Higher.KFifth.finish (by decide) rfl (by decide)
  intro p0 d t h0 sub fit
  obtain ⟨p,h,ori⟩ := Q7.KReach.orient h0
  exact P40111.refutes _ (Q7.KReach.P40111Link.linkRoots h ori sub fit)
#print axioms Higher.checkedP40111
