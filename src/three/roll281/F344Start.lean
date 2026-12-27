import Extra452
namespace C24Bank.F344
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨37,1658872036901262336,9268408172714950795,6⟩,1658836783809696768)
def values : List Nat := [9484919896842474635]
theorem ready9484919896842474635 : Closed 9484919896842474635 := by
  intro r x y z mark
  exact C24Far.donor800 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9484919896842474635 h) ?_
  exact empty
end C24Bank.F344
