import V36a33Link
import V36a33Refutation
theorem Higher.checkedV36a33 : Higher.Seven.Done [0, 36, 40, 48, 33] [(31, 34)] := by
  apply Q7.VReach.finish rfl (by decide) (by decide)
  intro p d t h ori sub fit
  exact V36a33.refutes _ (Q7.VReach.V36a33Link.linkRoots h ori sub fit)
#print axioms Higher.checkedV36a33
