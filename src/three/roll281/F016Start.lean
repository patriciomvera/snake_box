import Extra452
import Far0351
namespace C24Bank.F016
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨52,10299643513077497856,1157425104502673611,6⟩,10272340371617087488)
def values : List Nat := [10529034624181489867, 10562811619304558795, 10563937519211401419, 10817264983153332427, 10852028259502149835, 10852166795853320395, 10852167878185078987]
theorem ready10529034624181489867 : Closed 10529034624181489867 := by
  intro r x y z mark
  have a : Bank [7501632847053377675] := add (fun t => C24Far.donor563 t) empty
  have b := transport (images:=[(10529034624181489867,7501632847053377675,18,[(0, 1), (1, 3), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 10529034624181489867 (by decide +kernel) mark
theorem ready10562811619304558795 : Closed 10562811619304558795 := by
  intro r x y z mark
  have a : Bank [4856724488349577419] := add (fun t => C24Far.donor351 t) empty
  have b := transport (images:=[(10562811619304558795,4856724488349577419,62,[(0, 3), (1, 4), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 10562811619304558795 (by decide +kernel) mark
theorem ready10563937519211401419 : Closed 10563937519211401419 := by
  intro r x y z mark
  exact C24Far.donor959 mark
theorem ready10817264983153332427 : Closed 10817264983153332427 := by
  intro r x y z mark
  have a : Bank [7504997352635155595] := add (fun t => C24Far.donor564 t) empty
  have b := transport (images:=[(10817264983153332427,7504997352635155595,20,[(0, 1), (1, 4), (2, 3), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 10817264983153332427 (by decide +kernel) mark
theorem ready10852028259502149835 : Closed 10852028259502149835 := by
  intro r x y z mark
  have a : Bank [4876587028200854667] := add (fun t => kai360 t) empty
  have b := transport (images:=[(10852028259502149835,4876587028200854667,36,[(0, 3), (1, 4), (2, 5), (4, 5)])]) a (by decide +kernel)
  exact b 10852028259502149835 (by decide +kernel) mark
theorem ready10852166795853320395 : Closed 10852166795853320395 := by
  intro r x y z mark
  have a : Bank [4876587165637710987] := add (fun t => kai361 t) empty
  have b := transport (images:=[(10852166795853320395,4876587165637710987,20,[(0, 3), (1, 4), (2, 5)])]) a (by decide +kernel)
  exact b 10852166795853320395 (by decide +kernel) mark
theorem ready10852167878185078987 : Closed 10852167878185078987 := by
  intro r x y z mark
  have a : Bank [7576474541972571275] := add (fun t => C24Far.donor574 t) empty
  have b := transport (images:=[(10852167878185078987,7576474541972571275,20,[(0, 1), (1, 4), (2, 5), (3, 4)])]) a (by decide +kernel)
  exact b 10852167878185078987 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready10529034624181489867 h) ?_
  refine add (fun h => ready10562811619304558795 h) ?_
  refine add (fun h => ready10563937519211401419 h) ?_
  refine add (fun h => ready10817264983153332427 h) ?_
  refine add (fun h => ready10852028259502149835 h) ?_
  refine add (fun h => ready10852166795853320395 h) ?_
  refine add (fun h => ready10852167878185078987 h) ?_
  exact empty
end C24Bank.F016
