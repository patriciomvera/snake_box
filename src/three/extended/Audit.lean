import Total26
open SnakeCross3Completion SnakeAllCrossings
example : LowerTotalBlocked 26 := Q7Extend.total26_blocked
example : LowerTotalBlocked 24 → ¬ CaseWitness 3 := Q7Extend.three_of_24
#print axioms Q7Extend.total26_blocked
#print axioms Q7Extend.three_of_24
