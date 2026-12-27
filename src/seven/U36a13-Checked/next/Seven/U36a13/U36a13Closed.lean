import U36a13Link
import U36a13Refutation
theorem Higher.checkedU36a13 : Higher.Seven.Done [0, 36, 40, 48, 13] [(14, 21), (14, 28), (14, 31), (21, 25), (21, 28), (21, 31), (21, 33), (22, 28), (22, 31), (28, 31), (31, 33)] := by
  apply Q7.VReach.finish rfl (by decide) (by decide)
  intro p d t h ori sub fit
  exact U36a13.refutes _ (Q7.VReach.U36a13Link.linkRoots h ori sub fit)
#print axioms Higher.checkedU36a13
