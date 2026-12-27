import U24a11Link
import U24a11Refutation
theorem Higher.checkedU24a11 : Higher.Seven.Done [0, 24, 40, 48, 11] [(13, 14), (13, 19), (19, 35)] := by
  apply Q7.VReach.finish rfl (by decide) (by decide)
  intro p d t h ori sub fit
  exact U24a11.refutes _ (Q7.VReach.U24a11Link.linkRoots h ori sub fit)
#print axioms Higher.checkedU24a11
