import P1221Link
import P1221Refutation
theorem Higher.checkedP1221 : Higher.Fifth.Done [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] := by
  apply Higher.Fifth.finish (by decide) rfl (by decide)
  intro p d t h sub fit
  exact P1221.refutes _ (Q7.FiveReach.P1221Link.linkRoots h sub fit)
#print axioms Higher.checkedP1221
