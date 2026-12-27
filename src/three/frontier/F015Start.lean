import Extra452
namespace C24Bank.F015
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨56,10299643513077497856,1224979098913231051,6⟩,9867015374361591808)
def values : List Nat := [10487526960753037515]
theorem ready10487526960753037515 : Closed 10487526960753037515 := by
  intro r x y z mark
  exact C24Far.donor928 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready10487526960753037515 h) ?_
  exact empty
end C24Bank.F015
