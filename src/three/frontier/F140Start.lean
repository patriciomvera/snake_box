import Extra452
namespace C24Bank.F140
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨26,12681942435503539200,1409331339,5⟩,12393712059217346560)
def values : List Nat := [9411757206776361099, 9411764903357755531, 9918416700204953739, 11717598016966799499, 11717605713548193931, 12188230912399683723]
theorem ready9411757206776361099 : Closed 9411757206776361099 := by
  intro r x y z mark
  exact C24Direct.donor713 mark
theorem ready9411764903357755531 : Closed 9411764903357755531 := by
  intro r x y z mark
  exact C24Direct.donor714 mark
theorem ready9918416700204953739 : Closed 9918416700204953739 := by
  intro r x y z mark
  have a : Bank [4875152592911773835] := add (fun t => kai355 t) empty
  have b := transport (images:=[(9918416700204953739,4875152592911773835,51,[(0, 3), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 9918416700204953739 (by decide +kernel) mark
theorem ready11717598016966799499 : Closed 11717598016966799499 := by
  intro r x y z mark
  have a : Bank [4880791578127397067] := add (fun t => kai363 t) empty
  have b := transport (images:=[(11717598016966799499,4880791578127397067,36,[(0, 1), (1, 2), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 11717598016966799499 (by decide +kernel) mark
theorem ready11717605713548193931 : Closed 11717605713548193931 := by
  intro r x y z mark
  have a : Bank [5263366923763351691] := add (fun t => kai377 t) empty
  have b := transport (images:=[(11717605713548193931,5263366923763351691,45,[(1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 11717605713548193931 (by decide +kernel) mark
theorem ready12188230912399683723 : Closed 12188230912399683723 := by
  intro r x y z mark
  have a : Bank [4875152592911782027] := add (fun t => kai356 t) empty
  have b := transport (images:=[(12188230912399683723,4875152592911782027,51,[(0, 3), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 12188230912399683723 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9411757206776361099 h) ?_
  refine add (fun h => ready9411764903357755531 h) ?_
  refine add (fun h => ready9918416700204953739 h) ?_
  refine add (fun h => ready11717598016966799499 h) ?_
  refine add (fun h => ready11717605713548193931 h) ?_
  refine add (fun h => ready12188230912399683723 h) ?_
  exact empty
end C24Bank.F140
