import Extra452
namespace C24Bank.F307
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨22,228345699072480256,13853072455943356555,6⟩,228345699071169536)
def values : List Nat := [14078567104133764235]
theorem ready14078567104133764235 : Closed 14078567104133764235 := by
  intro r x y z mark
  exact C24Far.donor1222 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready14078567104133764235 h) ?_
  exact empty
end C24Bank.F307
