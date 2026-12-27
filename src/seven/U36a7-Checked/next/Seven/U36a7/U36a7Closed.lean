import U36a7Link
import U36a7Refutation
theorem Higher.checkedU36a7 : Higher.Seven.Done [0, 36, 40, 48, 7] [(11, 13), (11, 19), (11, 21), (11, 31), (11, 33), (11, 35), (11, 47), (11, 55), (13, 14), (13, 21), (13, 22), (13, 25), (13, 28), (13, 31), (13, 33), (13, 35), (25, 31), (25, 33), (25, 34), (28, 31), (31, 33), (31, 35), (31, 59), (33, 34), (35, 59)] := by
  apply Q7.VReach.finish rfl (by decide) (by decide)
  intro p d t h ori sub fit
  exact U36a7.refutes _ (Q7.VReach.U36a7Link.linkRoots h ori sub fit)
#print axioms Higher.checkedU36a7
