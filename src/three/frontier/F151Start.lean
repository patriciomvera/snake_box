import Extra452
namespace C24Bank.F151
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨56,10299538232695849984,1224979098913255563,6⟩,9866910093979943936)
def values : List Nat := [1831288774517372043, 10494880750103736459, 11052691586046801035, 11054654214302381195, 11070986377197040779, 11071330507227968651]
theorem ready1831288774517372043 : Closed 1831288774517372043 := by
  intro r x y z mark
  exact kai256 mark
theorem ready10494880750103736459 : Closed 10494880750103736459 := by
  intro r x y z mark
  exact C24Far.donor951 mark
theorem ready11052691586046801035 : Closed 11052691586046801035 := by
  intro r x y z mark
  have a : Bank [9828919476929733771] := add (fun t => C24Far.donor844 t) empty
  have b := transport (images:=[(11052691586046801035,9828919476929733771,63,[(0, 2), (1, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 11052691586046801035 (by decide +kernel) mark
theorem ready11054654214302381195 : Closed 11054654214302381195 := by
  intro r x y z mark
  have a : Bank [10529025741318013131] := add (fun t => C24Far.donor955 t) empty
  have b := transport (images:=[(11054654214302381195,10529025741318013131,63,[(0, 2), (1, 3), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 11054654214302381195 (by decide +kernel) mark
theorem ready11070986377197040779 : Closed 11070986377197040779 := by
  intro r x y z mark
  exact C24Far.donor1008 mark
theorem ready11071330507227968651 : Closed 11071330507227968651 := by
  intro r x y z mark
  have a : Bank [1252895991441707147] := add (fun t => kai198 t) empty
  have b := transport (images:=[(11071330507227968651,1252895991441707147,21,[(0, 2), (1, 5), (2, 5)])]) a (by decide +kernel)
  exact b 11071330507227968651 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready1831288774517372043 h) ?_
  refine add (fun h => ready10494880750103736459 h) ?_
  refine add (fun h => ready11052691586046801035 h) ?_
  refine add (fun h => ready11054654214302381195 h) ?_
  refine add (fun h => ready11070986377197040779 h) ?_
  refine add (fun h => ready11071330507227968651 h) ?_
  exact empty
end C24Bank.F151
