import G9Bridge
import G9Refutation
theorem Higher.checkedGroup9 : Higher.Family.Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)] :=
  FortyBridge9.of_refutation CertG9.refutes
#print axioms Higher.checkedGroup9
