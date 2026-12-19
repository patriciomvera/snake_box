import FinalFive
import FinishSix
import FinalSeven
open SnakeAllCrossings
theorem checked_five_to_seven : ∀ k, 5 ≤ k → k ≤ 7 → ¬ CaseWitness k := by
  intro k lo hi
  have cases : k=5 ∨ k=6 ∨ k=7 := by omega
  rcases cases with rfl|rfl|rfl
  · exact Higher.five_crossings_impossible
  · exact Higher.six_crossings_impossible
  · exact Higher.seven_crossings_impossible
#print axioms checked_five_to_seven
