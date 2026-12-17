import Full
namespace Higher
open SnakeAllCrossings
def open5 := Left 5 K5.reps [0,12,31,47,48]
def open6 := Left 6 K6.reps [0,31,11,40,12,48]
def remaining7 := Left 7 open7 [0,12,21,31,47,48,51]

theorem reduce5 (done : Banned 5 [0,12,31,47,48]) (rest : open5) : ¬ CaseWitness 5 :=
  K5.reduce (useDonor done rest)
theorem reduce6 (done : Banned 6 [0,31,11,40,12,48]) (rest : open6) : ¬ CaseWitness 6 :=
  K6.reduce (useDonor done rest)
theorem reduce7 (done : Banned 7 [0,12,21,31,47,48,51]) (rest : remaining7) : ¬ CaseWitness 7 :=
  sevenRemaining (useDonor done rest)
#print axioms reduce5
#print axioms reduce6
#print axioms reduce7
