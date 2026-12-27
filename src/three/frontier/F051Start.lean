import Extra452
namespace C24Bank.F051
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨59,12970295682449547264,576460753578508491,6⟩,3600547861612208128)
def values : List Nat := [11080021890321899723]
theorem ready11080021890321899723 : Closed 11080021890321899723 := by
  intro r x y z mark
  exact C24Far.donor1015 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready11080021890321899723 h) ?_
  exact empty
end C24Bank.F051
