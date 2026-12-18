import Extra452
import Far0239
namespace C24Bank.F082
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨52,17289089669996478464,4503599896907915,6⟩,17261786528536068096)
def values : List Nat := [9483504600021782667, 11572605434717327499, 11572613131298721931, 11572886840974561419, 11572894537555955851, 11645232421159620747, 11932889006860193931, 14095181822356148363, 14095181839535755403]
theorem ready9483504600021782667 : Closed 9483504600021782667 := by
  intro r x y z mark
  have a : Bank [9339492646033322187] := add (fun t => C24Far.donor682 t) empty
  have b := transport (images:=[(9483504600021782667,9339492646033322187,27,[(2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 9483504600021782667 (by decide +kernel) mark
theorem ready11572605434717327499 : Closed 11572605434717327499 := by
  intro r x y z mark
  exact C24Far.donor1025 mark
theorem ready11572613131298721931 : Closed 11572613131298721931 := by
  intro r x y z mark
  exact C24Far.donor1026 mark
theorem ready11572886840974561419 : Closed 11572886840974561419 := by
  intro r x y z mark
  have a : Bank [9825208849243619467] := add (fun t => C24Far.donor840 t) empty
  have b := transport (images:=[(11572886840974561419,9825208849243619467,37,[(0, 2), (1, 3), (2, 3)])]) a (by decide +kernel)
  exact b 11572886840974561419 (by decide +kernel) mark
theorem ready11572894537555955851 : Closed 11572894537555955851 := by
  intro r x y z mark
  have a : Bank [9622545835156881547] := add (fun t => C24Far.donor811 t) empty
  have b := transport (images:=[(11572894537555955851,9622545835156881547,41,[(0, 2), (1, 3)])]) a (by decide +kernel)
  exact b 11572894537555955851 (by decide +kernel) mark
theorem ready11645232421159620747 : Closed 11645232421159620747 := by
  intro r x y z mark
  have a : Bank [5849628841865421963] := add (fun t => C24Far.donor453 t) empty
  have b := transport (images:=[(11645232421159620747,5849628841865421963,38,[(0, 1), (2, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 11645232421159620747 (by decide +kernel) mark
theorem ready11932889006860193931 : Closed 11932889006860193931 := by
  intro r x y z mark
  have a : Bank [5957144587311285387] := add (fun t => kai485 t) empty
  have b := transport (images:=[(11932889006860193931,5957144587311285387,10,[(0, 2), (2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 11932889006860193931 (by decide +kernel) mark
theorem ready14095181822356148363 : Closed 14095181822356148363 := by
  intro r x y z mark
  have a : Bank [1759248721662755979] := add (fun t => C24Far.donor239 t) empty
  have b := transport (images:=[(14095181822356148363,1759248721662755979,25,[(0, 1), (1, 4), (2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14095181822356148363 (by decide +kernel) mark
theorem ready14095181839535755403 : Closed 14095181839535755403 := by
  intro r x y z mark
  have a : Bank [5957165355308729483] := add (fun t => C24Far.donor487 t) empty
  have b := transport (images:=[(14095181839535755403,5957165355308729483,43,[(0, 3), (1, 3), (2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14095181839535755403 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9483504600021782667 h) ?_
  refine add (fun h => ready11572605434717327499 h) ?_
  refine add (fun h => ready11572613131298721931 h) ?_
  refine add (fun h => ready11572886840974561419 h) ?_
  refine add (fun h => ready11572894537555955851 h) ?_
  refine add (fun h => ready11645232421159620747 h) ?_
  refine add (fun h => ready11932889006860193931 h) ?_
  refine add (fun h => ready14095181822356148363 h) ?_
  refine add (fun h => ready14095181839535755403 h) ?_
  exact empty
end C24Bank.F082
