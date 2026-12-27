import Extra452
namespace C24Bank.F008
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨25,17221676140245286912,318787787,5⟩,17077560952035213312)
def values : List Nat := [9267043765137461451, 9267043765139296459, 9267051461718855883, 9267051461720690891, 9555274124109304011, 9555274124111139019, 9555281820690698443, 9555281820692533451, 14130931345517727947, 14130931345519562955, 14130939042099122379, 14130939042100957387]
theorem ready9267043765137461451 : Closed 9267043765137461451 := by
  intro r x y z mark
  have a : Bank [2929903081050391691] := add (fun t => kai284 t) empty
  have b := transport (images:=[(9267043765137461451,2929903081050391691,34,[(0, 3), (2, 3)])]) a (by decide +kernel)
  exact b 9267043765137461451 (by decide +kernel) mark
theorem ready9267043765139296459 : Closed 9267043765139296459 := by
  intro r x y z mark
  have a : Bank [7541307624501068939] := add (fun t => C24Far.donor567 t) empty
  have b := transport (images:=[(9267043765139296459,7541307624501068939,34,[(0, 3), (2, 3)])]) a (by decide +kernel)
  exact b 9267043765139296459 (by decide +kernel) mark
theorem ready9267051461718855883 : Closed 9267051461718855883 := by
  intro r x y z mark
  have a : Bank [2929916274787274891] := add (fun t => kai285 t) empty
  have b := transport (images:=[(9267051461718855883,2929916274787274891,36,[(0, 3), (1, 3), (2, 3)])]) a (by decide +kernel)
  exact b 9267051461718855883 (by decide +kernel) mark
theorem ready9267051461720690891 : Closed 9267051461720690891 := by
  intro r x y z mark
  have a : Bank [7541320818237952139] := add (fun t => C24Far.donor568 t) empty
  have b := transport (images:=[(9267051461720690891,7541320818237952139,36,[(0, 3), (1, 3), (2, 3)])]) a (by decide +kernel)
  exact b 9267051461720690891 (by decide +kernel) mark
theorem ready9555274124109304011 : Closed 9555274124109304011 := by
  intro r x y z mark
  have a : Bank [2497560817102524555] := add (fun t => kai274 t) empty
  have b := transport (images:=[(9555274124109304011,2497560817102524555,51,[(0, 4), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 9555274124109304011 (by decide +kernel) mark
theorem ready9555274124111139019 : Closed 9555274124111139019 := by
  intro r x y z mark
  have a : Bank [7108965360553201803] := add (fun t => C24Far.donor562 t) empty
  have b := transport (images:=[(9555274124111139019,7108965360553201803,51,[(0, 4), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 9555274124111139019 (by decide +kernel) mark
theorem ready9555281820690698443 : Closed 9555281820690698443 := by
  intro r x y z mark
  have a : Bank [768204948873970827] := add (fun t => kai180 t) empty
  have b := transport (images:=[(9555281820690698443,768204948873970827,53,[(0, 4), (1, 4), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 9555281820690698443 (by decide +kernel) mark
theorem ready9555281820692533451 : Closed 9555281820692533451 := by
  intro r x y z mark
  have a : Bank [5379609492324648075] := add (fun t => kai439 t) empty
  have b := transport (images:=[(9555281820692533451,5379609492324648075,53,[(0, 4), (1, 4), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 9555281820692533451 (by decide +kernel) mark
theorem ready14130931345517727947 : Closed 14130931345517727947 := by
  intro r x y z mark
  have a : Bank [13878786750187610251] := add (fun t => C24Far.donor1111 t) empty
  have b := transport (images:=[(14130931345517727947,13878786750187610251,43,[(0, 1), (3, 4)])]) a (by decide +kernel)
  exact b 14130931345517727947 (by decide +kernel) mark
theorem ready14130931345519562955 : Closed 14130931345519562955 := by
  intro r x y z mark
  have a : Bank [13878786870446694539] := add (fun t => C24Far.donor1113 t) empty
  have b := transport (images:=[(14130931345519562955,13878786870446694539,43,[(0, 1), (3, 4)])]) a (by decide +kernel)
  exact b 14130931345519562955 (by decide +kernel) mark
theorem ready14130939042099122379 : Closed 14130939042099122379 := by
  intro r x y z mark
  have a : Bank [13878786750070169739] := add (fun t => C24Far.donor1110 t) empty
  have b := transport (images:=[(14130939042099122379,13878786750070169739,43,[(0, 1), (3, 4)])]) a (by decide +kernel)
  exact b 14130939042099122379 (by decide +kernel) mark
theorem ready14130939042100957387 : Closed 14130939042100957387 := by
  intro r x y z mark
  have a : Bank [13878786870329254027] := add (fun t => C24Far.donor1112 t) empty
  have b := transport (images:=[(14130939042100957387,13878786870329254027,43,[(0, 1), (3, 4)])]) a (by decide +kernel)
  exact b 14130939042100957387 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9267043765137461451 h) ?_
  refine add (fun h => ready9267043765139296459 h) ?_
  refine add (fun h => ready9267051461718855883 h) ?_
  refine add (fun h => ready9267051461720690891 h) ?_
  refine add (fun h => ready9555274124109304011 h) ?_
  refine add (fun h => ready9555274124111139019 h) ?_
  refine add (fun h => ready9555281820690698443 h) ?_
  refine add (fun h => ready9555281820692533451 h) ?_
  refine add (fun h => ready14130931345517727947 h) ?_
  refine add (fun h => ready14130931345519562955 h) ?_
  refine add (fun h => ready14130939042099122379 h) ?_
  refine add (fun h => ready14130939042100957387 h) ?_
  exact empty
end C24Bank.F008
