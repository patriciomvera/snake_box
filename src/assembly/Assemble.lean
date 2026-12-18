import CertifiedCrossings

open SnakeCut SnakeOneCrossing SnakeAllCrossings

theorem noOrdered52_of_cases
    (c2 : ¬ CaseWitness 2) (c3 : ¬ CaseWitness 3)
    (c4 : ¬ CaseWitness 4) (c5 : ¬ CaseWitness 5)
    (c6 : ¬ CaseWitness 6) (c7 : ¬ CaseWitness 7) :
    ¬ ∃ w : Fin 52 → Word 7, Ordered (@wordAdj 7) w := by
  apply CertifiedCrossings.remaining
  intro k lo hi
  have cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7

#check noOrdered52_of_cases
#print axioms noOrdered52_of_cases
