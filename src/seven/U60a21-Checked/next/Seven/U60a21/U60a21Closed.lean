import U60a21Link
import U60a21Refutation
theorem Higher.checkedU60a21 : Higher.Seven.Done [0, 60, 12, 48, 21] [(22, 25), (25, 37)] := by
  apply Q7.VReach.finish rfl (by decide) (by decide)
  intro p d t h ori sub fit
  exact U60a21.refutes _ (Q7.VReach.U60a21Link.linkRoots h ori sub fit)
#print axioms Higher.checkedU60a21
