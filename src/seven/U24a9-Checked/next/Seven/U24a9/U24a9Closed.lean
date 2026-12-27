import U24a9Link
import U24a9Refutation
theorem Higher.checkedU24a9 : Higher.Seven.Done [0, 24, 40, 48, 9] [(14, 17), (14, 19), (14, 22), (17, 33), (17, 35), (19, 21), (19, 22), (19, 35), (19, 37), (19, 38), (22, 38)] := by
  apply Q7.VReach.finish rfl (by decide) (by decide)
  intro p d t h ori sub fit
  exact U24a9.refutes _ (Q7.VReach.U24a9Link.linkRoots h ori sub fit)
#print axioms Higher.checkedU24a9
