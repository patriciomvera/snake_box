import Extra452
namespace C24Bank.F009
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨26,17221676140245286912,352342219,5⟩,16933445763959095296)
def values : List Nat := [9267043765172850891, 9267051461754245323]
theorem ready9267043765172850891 : Closed 9267043765172850891 := by
  intro r x y z mark
  have a : Bank [7505841777435526283] := add (fun t => C24Far.donor565 t) empty
  have b := transport (images:=[(9267043765172850891,7505841777435526283,34,[(0, 3), (2, 3)])]) a (by decide +kernel)
  exact b 9267043765172850891 (by decide +kernel) mark
theorem ready9267051461754245323 : Closed 9267051461754245323 := by
  intro r x y z mark
  have a : Bank [7505854971172409483] := add (fun t => C24Far.donor566 t) empty
  have b := transport (images:=[(9267051461754245323,7505854971172409483,36,[(0, 3), (1, 3), (2, 3)])]) a (by decide +kernel)
  exact b 9267051461754245323 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9267043765172850891 h) ?_
  refine add (fun h => ready9267051461754245323 h) ?_
  exact empty
end C24Bank.F009
