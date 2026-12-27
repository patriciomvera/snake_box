import Extra452
namespace C24Bank.F169
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨59,15347525859092464640,720575940949745803,6⟩,5833662850179269632)
def values : List Nat := [11143335068285576331]
theorem ready11143335068285576331 : Closed 11143335068285576331 := by
  intro r x y z mark
  have a : Bank [9482510658690109643] := add (fun t => C24Far.donor768 t) empty
  have b := transport (images:=[(11143335068285576331,9482510658690109643,51,[(0, 4), (1, 3), (2, 4)])]) a (by decide +kernel)
  exact b 11143335068285576331 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready11143335068285576331 h) ?_
  exact empty
end C24Bank.F169
