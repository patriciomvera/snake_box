import P409Link
import P409Refutation
theorem Higher.checkedP409 : Higher.Fifth.Done [0, 40, 48, 9] [17, 24] := by
  apply Higher.KFifth.finish (by decide) rfl (by decide)
  intro p d t h sub fit
  exact P409.refutes _ (Q7.KReach.P409Link.linkRoots h sub fit)
#print axioms Higher.checkedP409
