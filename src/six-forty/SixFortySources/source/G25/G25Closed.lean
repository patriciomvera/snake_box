import G25Bridge
import G25Refutation
theorem Higher.checkedGroup25 : Higher.Family.Done [0, 40, 48, 25] [(26, 28), (31, 33), (33, 38)] :=
  FortyBridge25.of_refutation CertG25.refutes
#print axioms Higher.checkedGroup25
