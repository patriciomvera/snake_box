import Extra452
namespace C24Bank.F148
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨52,17289124854368568320,4503599896899723,6⟩,17261821712908157952)
def values : List Nat := [13951108553161093259, 13957863901062541451, 14095221542213693579, 14101976890115141771, 16227678113257271435]
theorem ready13951108553161093259 : Closed 13951108553161093259 := by
  intro r x y z mark
  exact C24Far.donor1173 mark
theorem ready13957863901062541451 : Closed 13957863901062541451 := by
  intro r x y z mark
  have a : Bank [9810944747998577803] := add (fun t => C24Far.donor838 t) empty
  have b := transport (images:=[(13957863901062541451,9810944747998577803,22,[(0, 1), (2, 3), (3, 5)])]) a (by decide +kernel)
  exact b 13957863901062541451 (by decide +kernel) mark
theorem ready14095221542213693579 : Closed 14095221542213693579 := by
  intro r x y z mark
  have a : Bank [5270138935145702539] := add (fun t => kai387 t) empty
  have b := transport (images:=[(14095221542213693579,5270138935145702539,20,[(0, 4), (1, 4), (2, 5), (3, 4)])]) a (by decide +kernel)
  exact b 14095221542213693579 (by decide +kernel) mark
theorem ready14101976890115141771 : Closed 14101976890115141771 := by
  intro r x y z mark
  have a : Bank [5272109259865236619] := add (fun t => kai399 t) empty
  have b := transport (images:=[(14101976890115141771,5272109259865236619,20,[(0, 4), (1, 4), (2, 5), (3, 4)])]) a (by decide +kernel)
  exact b 14101976890115141771 (by decide +kernel) mark
theorem ready16227678113257271435 : Closed 16227678113257271435 := by
  intro r x y z mark
  have a : Bank [9810910663138116747] := add (fun t => C24Far.donor836 t) empty
  have b := transport (images:=[(16227678113257271435,9810910663138116747,22,[(0, 1), (2, 3), (3, 5)])]) a (by decide +kernel)
  exact b 16227678113257271435 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready13951108553161093259 h) ?_
  refine add (fun h => ready13957863901062541451 h) ?_
  refine add (fun h => ready14095221542213693579 h) ?_
  refine add (fun h => ready14101976890115141771 h) ?_
  refine add (fun h => ready16227678113257271435 h) ?_
  exact empty
end C24Bank.F148
