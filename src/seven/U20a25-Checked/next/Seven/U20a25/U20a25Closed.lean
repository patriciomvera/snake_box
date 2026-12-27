import U20a25Link
import U20a25Refutation
theorem Higher.checkedU20a25 : Higher.Seven.Done [0, 20, 40, 48, 25] [(12, 26), (12, 37), (12, 38), (12, 60), (26, 31), (31, 47)] := by
  apply Q7.VReach.finish rfl (by decide) (by decide)
  intro p d t h ori sub fit
  exact U20a25.refutes _ (Q7.VReach.U20a25Link.linkRoots h ori sub fit)
#print axioms Higher.checkedU20a25
