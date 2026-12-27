import U20a13Link
import U20a13Refutation
theorem Higher.checkedU20a13 : Higher.Seven.Done [0, 20, 40, 48, 13] [(14, 25), (14, 31), (14, 60), (14, 61), (19, 25), (19, 31), (25, 26), (25, 31), (25, 37), (25, 47), (25, 60), (25, 61), (26, 31), (26, 60), (31, 47), (31, 61), (31, 62)] := by
  apply Q7.VReach.finish rfl (by decide) (by decide)
  intro p d t h ori sub fit
  exact U20a13.refutes _ (Q7.VReach.U20a13Link.linkRoots h ori sub fit)
#print axioms Higher.checkedU20a13
