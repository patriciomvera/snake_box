import Extra452
import Far0348
import Far0324
namespace C24Bank.F054
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨50,13545630534879682560,1125901047972043,6⟩,13525082844399935488)
def values : List Nat := [9405659177985261771, 9409890115908813003, 9423392101518033099, 9448144307248980171, 9481947572474241227, 9481947709913186507, 9483504601229713611, 9483504601231802571, 9483610154314522827, 9483610154345980107, 10529025741318013131, 10564491588383555787, 10629792769368146123, 10632042352945160395, 10632044552001962187, 10638799968620789963, 10647804951640957131, 10647807150697758923, 11080030669101097163]
theorem ready9405659177985261771 : Closed 9405659177985261771 := by
  intro r x y z mark
  exact C24Far.donor708 mark
theorem ready9409890115908813003 : Closed 9409890115908813003 := by
  intro r x y z mark
  have a : Bank [4856161536016928971] := add (fun t => C24Far.donor348 t) empty
  have b := transport (images:=[(9409890115908813003,4856161536016928971,62,[(0, 3), (1, 4), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 9409890115908813003 (by decide +kernel) mark
theorem ready9423392101518033099 : Closed 9423392101518033099 := by
  intro r x y z mark
  exact C24Far.donor726 mark
theorem ready9448144307248980171 : Closed 9448144307248980171 := by
  intro r x y z mark
  exact C24Far.donor739 mark
theorem ready9481947572474241227 : Closed 9481947572474241227 := by
  intro r x y z mark
  exact C24Far.donor766 mark
theorem ready9481947709913186507 : Closed 9481947709913186507 := by
  intro r x y z mark
  exact C24Far.donor767 mark
theorem ready9483504601229713611 : Closed 9483504601229713611 := by
  intro r x y z mark
  exact C24Far.donor780 mark
theorem ready9483504601231802571 : Closed 9483504601231802571 := by
  intro r x y z mark
  exact C24Far.donor781 mark
theorem ready9483610154314522827 : Closed 9483610154314522827 := by
  intro r x y z mark
  exact C24Far.donor790 mark
theorem ready9483610154345980107 : Closed 9483610154345980107 := by
  intro r x y z mark
  exact C24Far.donor791 mark
theorem ready10529025741318013131 : Closed 10529025741318013131 := by
  intro r x y z mark
  exact C24Far.donor955 mark
theorem ready10564491588383555787 : Closed 10564491588383555787 := by
  intro r x y z mark
  have a : Bank [9918397887432148107] := add (fun t => C24Far.donor893 t) empty
  have b := transport (images:=[(10564491588383555787,9918397887432148107,29,[(0, 5), (1, 2), (2, 3), (3, 5)])]) a (by decide +kernel)
  exact b 10564491588383555787 (by decide +kernel) mark
theorem ready10629792769368146123 : Closed 10629792769368146123 := by
  intro r x y z mark
  have a : Bank [4711660368358068363] := add (fun t => C24Far.donor324 t) empty
  have b := transport (images:=[(10629792769368146123,4711660368358068363,62,[(0, 3), (1, 4), (4, 5)])]) a (by decide +kernel)
  exact b 10629792769368146123 (by decide +kernel) mark
theorem ready10632042352945160395 : Closed 10632042352945160395 := by
  intro r x y z mark
  exact C24Far.donor976 mark
theorem ready10632044552001962187 : Closed 10632044552001962187 := by
  intro r x y z mark
  exact C24Far.donor977 mark
theorem ready10638799968620789963 : Closed 10638799968620789963 := by
  intro r x y z mark
  exact C24Far.donor980 mark
theorem ready10647804951640957131 : Closed 10647804951640957131 := by
  intro r x y z mark
  exact C24Far.donor982 mark
theorem ready10647807150697758923 : Closed 10647807150697758923 := by
  intro r x y z mark
  exact C24Far.donor983 mark
theorem ready11080030669101097163 : Closed 11080030669101097163 := by
  intro r x y z mark
  exact C24Far.donor1016 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9405659177985261771 h) ?_
  refine add (fun h => ready9409890115908813003 h) ?_
  refine add (fun h => ready9423392101518033099 h) ?_
  refine add (fun h => ready9448144307248980171 h) ?_
  refine add (fun h => ready9481947572474241227 h) ?_
  refine add (fun h => ready9481947709913186507 h) ?_
  refine add (fun h => ready9483504601229713611 h) ?_
  refine add (fun h => ready9483504601231802571 h) ?_
  refine add (fun h => ready9483610154314522827 h) ?_
  refine add (fun h => ready9483610154345980107 h) ?_
  refine add (fun h => ready10529025741318013131 h) ?_
  refine add (fun h => ready10564491588383555787 h) ?_
  refine add (fun h => ready10629792769368146123 h) ?_
  refine add (fun h => ready10632042352945160395 h) ?_
  refine add (fun h => ready10632044552001962187 h) ?_
  refine add (fun h => ready10638799968620789963 h) ?_
  refine add (fun h => ready10647804951640957131 h) ?_
  refine add (fun h => ready10647807150697758923 h) ?_
  refine add (fun h => ready11080030669101097163 h) ?_
  exact empty
end C24Bank.F054
