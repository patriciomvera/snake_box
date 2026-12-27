import U24a7Link
import U24a7Refutation
theorem Higher.checkedU24a7 : Higher.Seven.Done [0, 24, 40, 48, 7] [(9, 14), (9, 17), (9, 19), (9, 22), (9, 31), (9, 55), (9, 57), (9, 59), (9, 62), (11, 13), (11, 19), (11, 21), (11, 31), (11, 55), (11, 57), (11, 59), (11, 60), (31, 47), (57, 62)] := by
  apply Q7.VReach.finish rfl (by decide) (by decide)
  intro p d t h ori sub fit
  exact U24a7.refutes _ (Q7.VReach.U24a7Link.linkRoots h ori sub fit)
#print axioms Higher.checkedU24a7
