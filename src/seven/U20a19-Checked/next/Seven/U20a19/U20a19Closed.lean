import U20a19Link
import U20a19Refutation
theorem Higher.checkedU20a19 : Higher.Seven.Done [0, 20, 40, 48, 19] [(25, 26), (25, 31), (25, 35), (31, 35), (31, 47)] := by
  apply Q7.VReach.finish rfl (by decide) (by decide)
  intro p d t h ori sub fit
  exact U20a19.refutes _ (Q7.VReach.U20a19Link.linkRoots h ori sub fit)
#print axioms Higher.checkedU20a19
