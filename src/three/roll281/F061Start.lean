import Extra452
namespace C24Bank.F061
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨55,233975198942240768,13871086853374886091,6⟩,222716199873814528)
def values : List Nat := [13946291473620156619, 13946308928367247563, 13951066652216942795, 13951075431530913995, 13951075431533002955, 13951076531044630731, 13951076547821584587, 13951076548341678283, 13951093985791721675, 13951094002568675531, 13951094003088769227, 13953627277359071435, 14095156551894458571, 14095174006641549515, 14095181840276021451, 14095190619589992651, 14095190619592081611]
theorem ready13946291473620156619 : Closed 13946291473620156619 := by
  intro r x y z mark
  exact C24Far.donor1158 mark
theorem ready13946308928367247563 : Closed 13946308928367247563 := by
  intro r x y z mark
  exact C24Far.donor1163 mark
theorem ready13951066652216942795 : Closed 13951066652216942795 := by
  intro r x y z mark
  have a : Bank [11932892306154242187] := add (fun t => C24Far.donor1063 t) empty
  have b := transport (images:=[(13951066652216942795,11932892306154242187,27,[(0, 1), (2, 5), (3, 4)])]) a (by decide +kernel)
  exact b 13951066652216942795 (by decide +kernel) mark
theorem ready13951075431530913995 : Closed 13951075431530913995 := by
  intro r x y z mark
  have a : Bank [9483504601231835275] := add (fun t => kai782 t) empty
  have b := transport (images:=[(13951075431530913995,9483504601231835275,43,[(2, 4), (3, 5)])]) a (by decide +kernel)
  exact b 13951075431530913995 (by decide +kernel) mark
theorem ready13951075431533002955 : Closed 13951075431533002955 := by
  intro r x y z mark
  have a : Bank [9414009142891557003] := add (fun t => C24Far.donor723 t) empty
  have b := transport (images:=[(13951075431533002955,9414009142891557003,48,[(0, 5), (1, 5)])]) a (by decide +kernel)
  exact b 13951075431533002955 (by decide +kernel) mark
theorem ready13951076531044630731 : Closed 13951076531044630731 := by
  intro r x y z mark
  have a : Bank [9846354707119124619] := add (fun t => C24Far.donor860 t) empty
  have b := transport (images:=[(13951076531044630731,9846354707119124619,48,[(0, 5), (1, 5)])]) a (by decide +kernel)
  exact b 13951076531044630731 (by decide +kernel) mark
theorem ready13951076547821584587 : Closed 13951076547821584587 := by
  intro r x y z mark
  exact C24Far.donor1170 mark
theorem ready13951076548341678283 : Closed 13951076548341678283 := by
  intro r x y z mark
  have a : Bank [10487586591983568011] := add (fun t => C24Far.donor931 t) empty
  have b := transport (images:=[(13951076548341678283,10487586591983568011,45,[(0, 1), (1, 2), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 13951076548341678283 (by decide +kernel) mark
theorem ready13951093985791721675 : Closed 13951093985791721675 := by
  intro r x y z mark
  have a : Bank [12116168919313854603] := add (fun t => C24Far.donor1066 t) empty
  have b := transport (images:=[(13951093985791721675,12116168919313854603,25,[(0, 5), (1, 5)])]) a (by decide +kernel)
  exact b 13951093985791721675 (by decide +kernel) mark
theorem ready13951094002568675531 : Closed 13951094002568675531 := by
  intro r x y z mark
  have a : Bank [13951076547821617291] := add (fun t => C24Far.donor1171 t) empty
  have b := transport (images:=[(13951094002568675531,13951076547821617291,21,[(1, 5), (2, 4)])]) a (by decide +kernel)
  exact b 13951094002568675531 (by decide +kernel) mark
theorem ready13951094003088769227 : Closed 13951094003088769227 := by
  intro r x y z mark
  have a : Bank [11028018547268027531] := add (fun t => C24Far.donor988 t) empty
  have b := transport (images:=[(13951094003088769227,11028018547268027531,45,[(0, 1), (1, 2), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 13951094003088769227 (by decide +kernel) mark
theorem ready13953627277359071435 : Closed 13953627277359071435 := by
  intro r x y z mark
  have a : Bank [9414009005517615243] := add (fun t => C24Far.donor722 t) empty
  have b := transport (images:=[(13953627277359071435,9414009005517615243,36,[(0, 3), (1, 3)])]) a (by decide +kernel)
  exact b 13953627277359071435 (by decide +kernel) mark
theorem ready14095156551894458571 : Closed 14095156551894458571 := by
  intro r x y z mark
  have a : Bank [6388104577103732875] := add (fun t => C24Far.donor521 t) empty
  have b := transport (images:=[(14095156551894458571,6388104577103732875,20,[(0, 5), (1, 5), (2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14095156551894458571 (by decide +kernel) mark
theorem ready14095174006641549515 : Closed 14095174006641549515 := by
  intro r x y z mark
  have a : Bank [6352075917523722379] := add (fun t => C24Far.donor505 t) empty
  have b := transport (images:=[(14095174006641549515,6352075917523722379,20,[(0, 5), (1, 5), (2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14095174006641549515 (by decide +kernel) mark
theorem ready14095181840276021451 : Closed 14095181840276021451 := by
  intro r x y z mark
  have a : Bank [11071565683681968267] := add (fun t => C24Far.donor1012 t) empty
  have b := transport (images:=[(14095181840276021451,11071565683681968267,29,[(0, 1), (1, 5), (2, 5), (3, 4)])]) a (by decide +kernel)
  exact b 14095181840276021451 (by decide +kernel) mark
theorem ready14095190619589992651 : Closed 14095190619589992651 := by
  intro r x y z mark
  have a : Bank [9483504601231802571] := add (fun t => C24Far.donor781 t) empty
  have b := transport (images:=[(14095190619589992651,9483504601231802571,43,[(2, 4), (3, 5)])]) a (by decide +kernel)
  exact b 14095190619589992651 (by decide +kernel) mark
theorem ready14095190619592081611 : Closed 14095190619592081611 := by
  intro r x y z mark
  have a : Bank [9414016839472951435] := add (fun t => C24Far.donor725 t) empty
  have b := transport (images:=[(14095190619592081611,9414016839472951435,27,[(0, 3), (1, 3), (2, 4), (3, 5)])]) a (by decide +kernel)
  exact b 14095190619592081611 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready13946291473620156619 h) ?_
  refine add (fun h => ready13946308928367247563 h) ?_
  refine add (fun h => ready13951066652216942795 h) ?_
  refine add (fun h => ready13951075431530913995 h) ?_
  refine add (fun h => ready13951075431533002955 h) ?_
  refine add (fun h => ready13951076531044630731 h) ?_
  refine add (fun h => ready13951076547821584587 h) ?_
  refine add (fun h => ready13951076548341678283 h) ?_
  refine add (fun h => ready13951093985791721675 h) ?_
  refine add (fun h => ready13951094002568675531 h) ?_
  refine add (fun h => ready13951094003088769227 h) ?_
  refine add (fun h => ready13953627277359071435 h) ?_
  refine add (fun h => ready14095156551894458571 h) ?_
  refine add (fun h => ready14095174006641549515 h) ?_
  refine add (fun h => ready14095181840276021451 h) ?_
  refine add (fun h => ready14095190619589992651 h) ?_
  refine add (fun h => ready14095190619592081611 h) ?_
  exact empty
end C24Bank.F061
