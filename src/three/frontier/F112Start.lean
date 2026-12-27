import Extra452
namespace C24Bank.F112
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨56,13474558378104586240,72057595195605131,6⟩,12177239110933544960)
def values : List Nat := [11640413554945867915, 11640431009692958859]
theorem ready11640413554945867915 : Closed 11640413554945867915 := by
  intro r x y z mark
  exact C24Far.donor1044 mark
theorem ready11640431009692958859 : Closed 11640431009692958859 := by
  intro r x y z mark
  exact C24Far.donor1047 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready11640413554945867915 h) ?_
  refine add (fun h => ready11640431009692958859 h) ?_
  exact empty
end C24Bank.F112
