import Extra452
import Far0280
import Far0308
namespace C24Bank.F077
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨25,17221535675491549184,318820491,5⟩,17077420487281475584)
def values : List Nat := [2889946828076535947, 3198443385371545739, 9827742122760261771, 12111067065117626507, 14439427866309742731, 14439428141183455371]
theorem ready2889946828076535947 : Closed 2889946828076535947 := by
  intro r x y z mark
  exact C24Far.donor280 mark
theorem ready3198443385371545739 : Closed 3198443385371545739 := by
  intro r x y z mark
  exact C24Far.donor308 mark
theorem ready9827742122760261771 : Closed 9827742122760261771 := by
  intro r x y z mark
  have a : Bank [9483504601231835275] := add (fun t => kai782 t) empty
  have b := transport (images:=[(9827742122760261771,9483504601231835275,63,[(0, 2), (1, 5), (2, 5), (3, 5)])]) a (by decide +kernel)
  exact b 9827742122760261771 (by decide +kernel) mark
theorem ready12111067065117626507 : Closed 12111067065117626507 := by
  intro r x y z mark
  exact C24Far.donor1065 mark
theorem ready14439427866309742731 : Closed 14439427866309742731 := by
  intro r x y z mark
  exact C24Far.donor1252 mark
theorem ready14439428141183455371 : Closed 14439428141183455371 := by
  intro r x y z mark
  have a : Bank [14024568986601304203] := add (fun t => C24Far.donor1197 t) empty
  have b := transport (images:=[(14439428141183455371,14024568986601304203,36,[(1, 2), (2, 4)])]) a (by decide +kernel)
  exact b 14439428141183455371 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready2889946828076535947 h) ?_
  refine add (fun h => ready3198443385371545739 h) ?_
  refine add (fun h => ready9827742122760261771 h) ?_
  refine add (fun h => ready12111067065117626507 h) ?_
  refine add (fun h => ready14439427866309742731 h) ?_
  refine add (fun h => ready14439428141183455371 h) ?_
  exact empty
end C24Bank.F077
