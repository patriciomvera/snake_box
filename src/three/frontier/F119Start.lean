import Extra452
namespace C24Bank.F119
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨52,13812328350338777088,4503600706404491,6⟩,12650118102781001728)
def values : List Nat := [11644670726095552651, 11932892306154242187]
theorem ready11644670726095552651 : Closed 11644670726095552651 := by
  intro r x y z mark
  have a : Bank [9339492766307348683] := add (fun t => C24Far.donor685 t) empty
  have b := transport (images:=[(11644670726095552651,9339492766307348683,56,[(0, 1), (1, 2), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 11644670726095552651 (by decide +kernel) mark
theorem ready11932892306154242187 : Closed 11932892306154242187 := by
  intro r x y z mark
  exact C24Far.donor1063 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready11644670726095552651 h) ?_
  refine add (fun h => ready11932892306154242187 h) ?_
  exact empty
end C24Bank.F119
