import P1231Link
import P1231Refutation
theorem Higher.checkedP1231 : Higher.Fifth.Done [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] := by
  apply Higher.Fifth.finish (by decide) rfl (by decide)
  intro p d t h sub fit
  exact P1231.refutes _ (Q7.FiveReach.P1231Link.linkRoots h sub fit)
#print axioms Higher.checkedP1231
