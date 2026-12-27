import R7Bridge
import R7Refutation
theorem Higher.bannedSixR7 : Higher.Banned 6 [0,12,48,7] :=
  Bridge7.of_refutation CertR7.refutes
#print axioms Higher.bannedSixR7
