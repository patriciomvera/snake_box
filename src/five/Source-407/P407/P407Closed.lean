import P407Link
import P407Refutation
theorem Higher.checkedP407 : Higher.Fifth.Done [0, 40, 48, 7] [24, 31, 47] := by
  apply Higher.KFifth.finish (by decide) rfl (by decide)
  intro p d t h sub fit
  exact P407.refutes _ (Q7.KReach.P407Link.linkRoots h sub fit)
#print axioms Higher.checkedP407
