import G33Bridge
import G33Refutation
theorem Higher.checkedGroup33 : Higher.Family.Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)] :=
  FortyBridge33.of_refutation CertG33.refutes
#print axioms Higher.checkedGroup33
