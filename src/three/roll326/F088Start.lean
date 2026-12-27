import Extra452
import Far0283
import Far0299
import Far0383
import Far0382
import Far0427
import Far0378
namespace C24Bank.F088
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨59,17581836840492597248,576460752504800395,6⟩,8212089019655258112)
def values : List Nat := [623497122017232011, 623531206877693067, 694974311354647691, 2928777181277504651, 3000817183129388171, 6414579922709300363, 6416542550964880523, 7504997352635155595, 7576474541972571275, 9846860362778985611, 9846894447639446667, 9918337552116401291, 9918372667769013387, 9918388060931802251, 15566449618625545355, 15566449618627642507, 15566449619161367691, 15575456680441332875, 15575456680977155211, 15575456749162906763, 15637662788005971083, 15637943163471053963]
theorem ready623497122017232011 : Closed 623497122017232011 := by
  intro r x y z mark
  exact kai146 mark
theorem ready623531206877693067 : Closed 623531206877693067 := by
  intro r x y z mark
  exact kai147 mark
theorem ready694974311354647691 : Closed 694974311354647691 := by
  intro r x y z mark
  exact kai170 mark
theorem ready2928777181277504651 : Closed 2928777181277504651 := by
  intro r x y z mark
  exact C24Far.donor283 mark
theorem ready3000817183129388171 : Closed 3000817183129388171 := by
  intro r x y z mark
  exact C24Far.donor299 mark
theorem ready6414579922709300363 : Closed 6414579922709300363 := by
  intro r x y z mark
  exact C24Far.donor525 mark
theorem ready6416542550964880523 : Closed 6416542550964880523 := by
  intro r x y z mark
  exact C24Far.donor533 mark
theorem ready7504997352635155595 : Closed 7504997352635155595 := by
  intro r x y z mark
  exact C24Far.donor564 mark
theorem ready7576474541972571275 : Closed 7576474541972571275 := by
  intro r x y z mark
  exact C24Far.donor574 mark
theorem ready9846860362778985611 : Closed 9846860362778985611 := by
  intro r x y z mark
  have a : Bank [9479054877661372555] := add (fun t => C24Far.donor758 t) empty
  have b := transport (images:=[(9846860362778985611,9479054877661372555,37,[(1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 9846860362778985611 (by decide +kernel) mark
theorem ready9846894447639446667 : Closed 9846894447639446667 := by
  intro r x y z mark
  have a : Bank [9622572068817125515] := add (fun t => C24Far.donor814 t) empty
  have b := transport (images:=[(9846894447639446667,9622572068817125515,38,[(0, 2), (1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 9846894447639446667 (by decide +kernel) mark
theorem ready9918337552116401291 : Closed 9918337552116401291 := by
  intro r x y z mark
  exact C24Far.donor889 mark
theorem ready9918372667769013387 : Closed 9918372667769013387 := by
  intro r x y z mark
  have a : Bank [5270138882834604171] := add (fun t => C24Far.donor383 t) empty
  have b := transport (images:=[(9918372667769013387,5270138882834604171,37,[(0, 2), (1, 4), (2, 4)])]) a (by decide +kernel)
  exact b 9918372667769013387 (by decide +kernel) mark
theorem ready9918388060931802251 : Closed 9918388060931802251 := by
  intro r x y z mark
  have a : Bank [5270138882297737355] := add (fun t => C24Far.donor382 t) empty
  have b := transport (images:=[(9918388060931802251,5270138882297737355,37,[(0, 2), (1, 4), (2, 4)])]) a (by decide +kernel)
  exact b 9918388060931802251 (by decide +kernel) mark
theorem ready15566449618625545355 : Closed 15566449618625545355 := by
  intro r x y z mark
  have a : Bank [3009298936888344715] := add (fun t => kai307 t) empty
  have b := transport (images:=[(15566449618625545355,3009298936888344715,49,[(1, 3), (2, 5), (4, 5)])]) a (by decide +kernel)
  exact b 15566449618625545355 (by decide +kernel) mark
theorem ready15566449618627642507 : Closed 15566449618627642507 := by
  intro r x y z mark
  have a : Bank [9481947709913186507] := add (fun t => C24Far.donor767 t) empty
  have b := transport (images:=[(15566449618627642507,9481947709913186507,49,[(0, 1), (1, 3), (2, 5), (4, 5)])]) a (by decide +kernel)
  exact b 15566449618627642507 (by decide +kernel) mark
theorem ready15566449619161367691 : Closed 15566449619161367691 := by
  intro r x y z mark
  have a : Bank [5306730682118086795] := add (fun t => C24Far.donor427 t) empty
  have b := transport (images:=[(15566449619161367691,5306730682118086795,50,[(0, 3), (1, 3), (2, 5), (4, 5)])]) a (by decide +kernel)
  exact b 15566449619161367691 (by decide +kernel) mark
theorem ready15575456680441332875 : Closed 15575456680441332875 := by
  intro r x y z mark
  have a : Bank [9411016014605603019] := add (fun t => C24Direct.donor712 t) empty
  have b := transport (images:=[(15575456680441332875,9411016014605603019,18,[(0, 1), (1, 2), (2, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15575456680441332875 (by decide +kernel) mark
theorem ready15575456680977155211 : Closed 15575456680977155211 := by
  intro r x y z mark
  have a : Bank [10563937519211401419] := add (fun t => C24Far.donor959 t) empty
  have b := transport (images:=[(15575456680977155211,10563937519211401419,18,[(0, 1), (1, 2), (2, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15575456680977155211 (by decide +kernel) mark
theorem ready15575456749162906763 : Closed 15575456749162906763 := by
  intro r x y z mark
  have a : Bank [9481947572474241227] := add (fun t => C24Far.donor766 t) empty
  have b := transport (images:=[(15575456749162906763,9481947572474241227,49,[(0, 1), (1, 3), (2, 5), (4, 5)])]) a (by decide +kernel)
  exact b 15575456749162906763 (by decide +kernel) mark
theorem ready15637662788005971083 : Closed 15637662788005971083 := by
  intro r x y z mark
  have a : Bank [5263417570017706123] := add (fun t => C24Far.donor378 t) empty
  have b := transport (images:=[(15637662788005971083,5263417570017706123,37,[(0, 4), (1, 2), (3, 4)])]) a (by decide +kernel)
  exact b 15637662788005971083 (by decide +kernel) mark
theorem ready15637943163471053963 : Closed 15637943163471053963 := by
  intro r x y z mark
  have a : Bank [10487263145732653195] := add (fun t => C24Far.donor919 t) empty
  have b := transport (images:=[(15637943163471053963,10487263145732653195,38,[(0, 2), (1, 3)])]) a (by decide +kernel)
  exact b 15637943163471053963 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready623497122017232011 h) ?_
  refine add (fun h => ready623531206877693067 h) ?_
  refine add (fun h => ready694974311354647691 h) ?_
  refine add (fun h => ready2928777181277504651 h) ?_
  refine add (fun h => ready3000817183129388171 h) ?_
  refine add (fun h => ready6414579922709300363 h) ?_
  refine add (fun h => ready6416542550964880523 h) ?_
  refine add (fun h => ready7504997352635155595 h) ?_
  refine add (fun h => ready7576474541972571275 h) ?_
  refine add (fun h => ready9846860362778985611 h) ?_
  refine add (fun h => ready9846894447639446667 h) ?_
  refine add (fun h => ready9918337552116401291 h) ?_
  refine add (fun h => ready9918372667769013387 h) ?_
  refine add (fun h => ready9918388060931802251 h) ?_
  refine add (fun h => ready15566449618625545355 h) ?_
  refine add (fun h => ready15566449618627642507 h) ?_
  refine add (fun h => ready15566449619161367691 h) ?_
  refine add (fun h => ready15575456680441332875 h) ?_
  refine add (fun h => ready15575456680977155211 h) ?_
  refine add (fun h => ready15575456749162906763 h) ?_
  refine add (fun h => ready15637662788005971083 h) ?_
  refine add (fun h => ready15637943163471053963 h) ?_
  exact empty
end C24Bank.F088
