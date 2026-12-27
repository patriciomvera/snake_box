import Assemble
import ThreeClosed
import Q7TwoCrossingsFinal

open SnakeCut SnakeOneCrossing SnakeAllCrossings

theorem noOrdered52_of_four_to_seven
    (four : ¬ CaseWitness 4) (five : ¬ CaseWitness 5)
    (six : ¬ CaseWitness 6) (seven : ¬ CaseWitness 7) :
    ¬ ∃ w : Fin 52 → Word 7, Ordered (@wordAdj 7) w :=
  noOrdered52_of_cases two_crossings_impossible
    Q7Extend.three_crossings_impossible four five six seven

#check noOrdered52_of_four_to_seven
#print axioms noOrdered52_of_four_to_seven
