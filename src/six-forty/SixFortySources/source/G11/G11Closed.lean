import G11Bridge
import G11Refutation
theorem Higher.checkedGroup11 : Higher.Family.Done [0, 40, 48, 11] [(13, 14), (13, 24), (13, 31), (13, 33), (19, 24), (19, 25), (19, 33), (19, 35), (19, 59), (21, 24), (21, 31), (21, 33), (25, 26), (25, 33), (28, 31), (31, 33), (33, 34), (33, 38)] :=
  FortyBridge11.of_refutation CertG11.refutes
#print axioms Higher.checkedGroup11
