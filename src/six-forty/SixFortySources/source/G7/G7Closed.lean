import G7Bridge
import G7Refutation
theorem Higher.checkedGroup7 : Higher.Family.Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)] :=
  FortyBridge7.of_refutation CertG7.refutes
#print axioms Higher.checkedGroup7
