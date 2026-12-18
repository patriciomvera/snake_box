import LowClosed
import Rank09Closed
import Rank10Closed
import Rank11Closed
import Rank12Closed

namespace SnakeQ7Assembly
open C3Stem SnakeCross3Completion

theorem all_outside25 (s : Nat) (bound : s ≤ 12) : Outside25 s := by
  by_cases low : s ≤ 8
  · exact C3Low.low_outside low
  have cases : s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact C3Rank09.rank09_outside
  · exact C3Rank10.rank10_outside
  · exact C3Rank11.rank11_outside
  · exact C3Rank12.rank12_outside

theorem crossing3_heavy25_blocked : LowerTotalBlocked 25 :=
  lower25_of_outside all_outside25

theorem crossing3_of_24_and_26 (classify : Partition26) (single : SingletonBlocked)
    (balanced : BalancedBlocked) (heavy24 : LowerTotalBlocked 24) :
    ¬ SnakeAllCrossings.CaseWitness 3 :=
  case3_from_classified_families classify single balanced heavy24 crossing3_heavy25_blocked

end SnakeQ7Assembly
