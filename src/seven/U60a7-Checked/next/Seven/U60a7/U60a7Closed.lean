import U60a7Link
import U60a7Refutation
theorem Higher.checkedU60a7 : Higher.Seven.Done [0, 60, 12, 48, 7] [(11, 19), (11, 21), (11, 55), (19, 21), (19, 25), (19, 31), (19, 47), (21, 22), (21, 25), (21, 37), (21, 38), (21, 55)] := by
  apply Q7.VReach.finish rfl (by decide) (by decide)
  intro p d t h ori sub fit
  exact U60a7.refutes _ (Q7.VReach.U60a7Link.linkRoots h ori sub fit)
#print axioms Higher.checkedU60a7
