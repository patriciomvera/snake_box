import Extra452
import Far0164
namespace C24Bank.F345
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨21,1658872036901262336,9268408035278094475,6⟩,1658872036900213760)
def values : List Nat := [9341941517573719179, 9412838044579696779, 9413963927554135179, 9486019322568807563, 9486100686395708555, 10565759549186539659, 10566885432160978059]
theorem ready9341941517573719179 : Closed 9341941517573719179 := by
  intro r x y z mark
  exact C24Direct.donor700 mark
theorem ready9412838044579696779 : Closed 9412838044579696779 := by
  intro r x y z mark
  have a : Bank [269188228044596363] := add (fun t => kai111 t) empty
  have b := transport (images:=[(9412838044579696779,269188228044596363,10,[(0, 5), (1, 3), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 9412838044579696779 (by decide +kernel) mark
theorem ready9413963927554135179 : Closed 9413963927554135179 := by
  intro r x y z mark
  exact C24Far.donor721 mark
theorem ready9486019322568807563 : Closed 9486019322568807563 := by
  intro r x y z mark
  exact C24Far.donor803 mark
theorem ready9486100686395708555 : Closed 9486100686395708555 := by
  intro r x y z mark
  have a : Bank [669693036102456459] := add (fun t => C24Far.donor164 t) empty
  have b := transport (images:=[(9486100686395708555,669693036102456459,12,[(0, 1), (1, 3), (3, 5)])]) a (by decide +kernel)
  exact b 9486100686395708555 (by decide +kernel) mark
theorem ready10565759549186539659 : Closed 10565759549186539659 := by
  intro r x y z mark
  have a : Bank [9922654028189443211] := add (fun t => C24Far.donor901 t) empty
  have b := transport (images:=[(10565759549186539659,9922654028189443211,43,[(0, 4), (1, 3), (2, 3)])]) a (by decide +kernel)
  exact b 10565759549186539659 (by decide +kernel) mark
theorem ready10566885432160978059 : Closed 10566885432160978059 := by
  intro r x y z mark
  have a : Bank [9479046098748219531] := add (fun t => C24Far.donor757 t) empty
  have b := transport (images:=[(10566885432160978059,9479046098748219531,41,[(0, 1), (1, 3), (2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 10566885432160978059 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9341941517573719179 h) ?_
  refine add (fun h => ready9412838044579696779 h) ?_
  refine add (fun h => ready9413963927554135179 h) ?_
  refine add (fun h => ready9486019322568807563 h) ?_
  refine add (fun h => ready9486100686395708555 h) ?_
  refine add (fun h => ready10565759549186539659 h) ?_
  refine add (fun h => ready10566885432160978059 h) ?_
  exact empty
end C24Bank.F345
