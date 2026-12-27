import P127Link
import P127Refutation
theorem Higher.checkedP127 : Higher.Fifth.Done [0, 12, 48, 7] [11, 19, 20] := by
  apply Higher.Fifth.finish (by decide) rfl (by decide)
  intro p d t h sub fit
  exact P127.refutes _ (Q7.FiveReach.P127Link.linkRoots h sub fit)
#print axioms Higher.checkedP127
