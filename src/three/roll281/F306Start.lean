import Extra452
import Far0196
namespace C24Bank.F306
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨38,228345699072480256,13853072730817069195,6⟩,228345613173134336)
def values : List Nat := [13935015003447137419, 13935041340186596491, 13935050136027959435, 13935050136279617675, 13935050187819222155, 14078549786822481035, 14078567241569571979, 14078576123561940107, 14078593578309031051]
theorem ready13935015003447137419 : Closed 13935015003447137419 := by
  intro r x y z mark
  exact C24Far.donor1135 mark
theorem ready13935041340186596491 : Closed 13935041340186596491 := by
  intro r x y z mark
  have a : Bank [10490162488279331019] := add (fun t => C24Far.donor942 t) empty
  have b := transport (images:=[(13935041340186596491,10490162488279331019,34,[(0, 3), (1, 4), (2, 5), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 13935041340186596491 (by decide +kernel) mark
theorem ready13935050136027959435 : Closed 13935050136027959435 := by
  intro r x y z mark
  have a : Bank [1345765056877470859] := add (fun t => kai235 t) empty
  have b := transport (images:=[(13935050136027959435,1345765056877470859,20,[(0, 5), (1, 5), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 13935050136027959435 (by decide +kernel) mark
theorem ready13935050136279617675 : Closed 13935050136279617675 := by
  intro r x y z mark
  exact C24Far.donor1138 mark
theorem ready13935050187819222155 : Closed 13935050187819222155 := by
  intro r x y z mark
  have a : Bank [10503289817015813259] := add (fun t => C24Far.donor953 t) empty
  have b := transport (images:=[(13935050187819222155,10503289817015813259,18,[(0, 3), (1, 4), (2, 5)])]) a (by decide +kernel)
  exact b 13935050187819222155 (by decide +kernel) mark
theorem ready14078549786822481035 : Closed 14078549786822481035 := by
  intro r x y z mark
  have a : Bank [1246153786409403531] := add (fun t => C24Far.donor196 t) empty
  have b := transport (images:=[(14078549786822481035,1246153786409403531,34,[(0, 4), (1, 3), (2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14078549786822481035 (by decide +kernel) mark
theorem ready14078567241569571979 : Closed 14078567241569571979 := by
  intro r x y z mark
  exact C24Far.donor1223 mark
theorem ready14078576123561940107 : Closed 14078576123561940107 := by
  intro r x y z mark
  exact C24Far.donor1224 mark
theorem ready14078593578309031051 : Closed 14078593578309031051 := by
  intro r x y z mark
  have a : Bank [10494666087906701515] := add (fun t => C24Far.donor950 t) empty
  have b := transport (images:=[(14078593578309031051,10494666087906701515,34,[(0, 3), (1, 4), (2, 5), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14078593578309031051 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready13935015003447137419 h) ?_
  refine add (fun h => ready13935041340186596491 h) ?_
  refine add (fun h => ready13935050136027959435 h) ?_
  refine add (fun h => ready13935050136279617675 h) ?_
  refine add (fun h => ready13935050187819222155 h) ?_
  refine add (fun h => ready14078549786822481035 h) ?_
  refine add (fun h => ready14078567241569571979 h) ?_
  refine add (fun h => ready14078576123561940107 h) ?_
  refine add (fun h => ready14078593578309031051 h) ?_
  exact empty
end C24Bank.F306
