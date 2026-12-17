import R21Bridge
import R21Refutation
theorem Higher.bannedSixR21 : Higher.Banned 6 [0,12,48,21] :=
  Bridge21.of_refutation CertR21.refutes
#print axioms Higher.bannedSixR21
