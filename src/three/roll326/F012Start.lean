import Extra452
import Far0079
import Far0083
import Far0278
import Far0255
namespace C24Bank.F012
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨52,17289230134754410496,4503599896875211,6⟩,17261926993294000128)
def values : List Nat := [259710352815837387, 260273302735704267, 260273302769258699, 277724682605842635, 2565975574494597323, 4835930522063753419, 4836493471983620299, 4844937652599017675, 4880966312179028171, 9409890114698760395, 9411016014605603019, 9447044813738496203, 9448038755070136523, 9481806973362262219, 9481947708703133899, 9482510658690109643, 9482932873269104843, 9482941652182257867, 9483073608609976523, 9483504600021749963, 9483504602102124747, 11609766576207974603, 11645232421159588043, 13985547336107184331, 13987799135920607435, 14057464194770686155, 14057604930111557835, 14059293762825507019, 14059293780005114059, 14059715977404502219, 14059856712745373899, 14068300893360771275, 14068300910540378315, 14095181822356115659, 14095181839535722699]
theorem ready259710352815837387 : Closed 259710352815837387 := by
  intro r x y z mark
  exact C24Far.donor79 mark
theorem ready260273302735704267 : Closed 260273302735704267 := by
  intro r x y z mark
  exact C24Far.donor83 mark
theorem ready260273302769258699 : Closed 260273302769258699 := by
  intro r x y z mark
  exact kai84 mark
theorem ready277724682605842635 : Closed 277724682605842635 := by
  intro r x y z mark
  exact kai126 mark
theorem ready2565975574494597323 : Closed 2565975574494597323 := by
  intro r x y z mark
  exact C24Far.donor278 mark
theorem ready4835930522063753419 : Closed 4835930522063753419 := by
  intro r x y z mark
  exact kai342 mark
theorem ready4836493471983620299 : Closed 4836493471983620299 := by
  intro r x y z mark
  exact kai343 mark
theorem ready4844937652599017675 : Closed 4844937652599017675 := by
  intro r x y z mark
  exact kai345 mark
theorem ready4880966312179028171 : Closed 4880966312179028171 := by
  intro r x y z mark
  exact kai364 mark
theorem ready9409890114698760395 : Closed 9409890114698760395 := by
  intro r x y z mark
  have a : Bank [4856724488618004683] := add (fun t => kai352 t) empty
  have b := transport (images:=[(9409890114698760395,4856724488618004683,62,[(0, 3), (1, 4), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 9409890114698760395 (by decide +kernel) mark
theorem ready9411016014605603019 : Closed 9411016014605603019 := by
  intro r x y z mark
  exact C24Direct.donor712 mark
theorem ready9447044813738496203 : Closed 9447044813738496203 := by
  intro r x y z mark
  exact C24Far.donor731 mark
theorem ready9448038755070136523 : Closed 9448038755070136523 := by
  intro r x y z mark
  exact C24Far.donor732 mark
theorem ready9481806973362262219 : Closed 9481806973362262219 := by
  intro r x y z mark
  have a : Bank [7584955882614870155] := add (fun t => C24Far.donor577 t) empty
  have b := transport (images:=[(9481806973362262219,7584955882614870155,62,[(0, 3), (1, 5)])]) a (by decide +kernel)
  exact b 9481806973362262219 (by decide +kernel) mark
theorem ready9481947708703133899 : Closed 9481947708703133899 := by
  intro r x y z mark
  have a : Bank [4847752473735352523] := add (fun t => kai346 t) empty
  have b := transport (images:=[(9481947708703133899,4847752473735352523,62,[(0, 3), (1, 4), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 9481947708703133899 (by decide +kernel) mark
theorem ready9482510658690109643 : Closed 9482510658690109643 := by
  intro r x y z mark
  exact C24Far.donor768 mark
theorem ready9482932873269104843 : Closed 9482932873269104843 := by
  intro r x y z mark
  have a : Bank [2435080929803554955] := add (fun t => kai270 t) empty
  have b := transport (images:=[(9482932873269104843,2435080929803554955,34,[(0, 3), (2, 4)])]) a (by decide +kernel)
  exact b 9482932873269104843 (by decide +kernel) mark
theorem ready9482941652182257867 : Closed 9482941652182257867 := by
  intro r x y z mark
  exact C24Far.donor769 mark
theorem ready9483073608609976523 : Closed 9483073608609976523 := by
  intro r x y z mark
  have a : Bank [129237920623415435] := add (fun t => kai40 t) empty
  have b := transport (images:=[(9483073608609976523,129237920623415435,34,[(0, 3), (2, 4)])]) a (by decide +kernel)
  exact b 9483073608609976523 (by decide +kernel) mark
theorem ready9483504600021749963 : Closed 9483504600021749963 := by
  intro r x y z mark
  exact C24Far.donor779 mark
theorem ready9483504602102124747 : Closed 9483504602102124747 := by
  intro r x y z mark
  exact C24Far.donor783 mark
theorem ready11609766576207974603 : Closed 11609766576207974603 := by
  intro r x y z mark
  exact C24Far.donor1028 mark
theorem ready11645232421159588043 : Closed 11645232421159588043 := by
  intro r x y z mark
  have a : Bank [5885094688930964619] := add (fun t => C24Far.donor474 t) empty
  have b := transport (images:=[(11645232421159588043,5885094688930964619,38,[(0, 1), (2, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 11645232421159588043 (by decide +kernel) mark
theorem ready13985547336107184331 : Closed 13985547336107184331 := by
  intro r x y z mark
  exact C24Far.donor1185 mark
theorem ready13987799135920607435 : Closed 13987799135920607435 := by
  intro r x y z mark
  exact C24Far.donor1186 mark
theorem ready14057464194770686155 : Closed 14057464194770686155 := by
  intro r x y z mark
  exact C24Far.donor1205 mark
theorem ready14057604930111557835 : Closed 14057604930111557835 := by
  intro r x y z mark
  exact C24Far.donor1206 mark
theorem ready14059293762825507019 : Closed 14059293762825507019 := by
  intro r x y z mark
  exact C24Far.donor1207 mark
theorem ready14059293780005114059 : Closed 14059293780005114059 := by
  intro r x y z mark
  exact C24Far.donor1208 mark
theorem ready14059715977404502219 : Closed 14059715977404502219 := by
  intro r x y z mark
  have a : Bank [1822597084097070219] := add (fun t => kai250 t) empty
  have b := transport (images:=[(14059715977404502219,1822597084097070219,25,[(0, 1), (1, 4), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 14059715977404502219 (by decide +kernel) mark
theorem ready14059856712745373899 : Closed 14059856712745373899 := by
  intro r x y z mark
  exact C24Far.donor1209 mark
theorem ready14068300893360771275 : Closed 14068300893360771275 := by
  intro r x y z mark
  exact C24Far.donor1217 mark
theorem ready14068300910540378315 : Closed 14068300910540378315 := by
  intro r x y z mark
  exact C24Far.donor1218 mark
theorem ready14095181822356115659 : Closed 14095181822356115659 := by
  intro r x y z mark
  have a : Bank [1831288723514639499] := add (fun t => C24Far.donor255 t) empty
  have b := transport (images:=[(14095181822356115659,1831288723514639499,25,[(0, 1), (1, 4), (2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14095181822356115659 (by decide +kernel) mark
theorem ready14095181839535722699 : Closed 14095181839535722699 := by
  intro r x y z mark
  have a : Bank [5957165355426169995] := add (fun t => C24Far.donor488 t) empty
  have b := transport (images:=[(14095181839535722699,5957165355426169995,43,[(0, 3), (1, 3), (2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14095181839535722699 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready259710352815837387 h) ?_
  refine add (fun h => ready260273302735704267 h) ?_
  refine add (fun h => ready260273302769258699 h) ?_
  refine add (fun h => ready277724682605842635 h) ?_
  refine add (fun h => ready2565975574494597323 h) ?_
  refine add (fun h => ready4835930522063753419 h) ?_
  refine add (fun h => ready4836493471983620299 h) ?_
  refine add (fun h => ready4844937652599017675 h) ?_
  refine add (fun h => ready4880966312179028171 h) ?_
  refine add (fun h => ready9409890114698760395 h) ?_
  refine add (fun h => ready9411016014605603019 h) ?_
  refine add (fun h => ready9447044813738496203 h) ?_
  refine add (fun h => ready9448038755070136523 h) ?_
  refine add (fun h => ready9481806973362262219 h) ?_
  refine add (fun h => ready9481947708703133899 h) ?_
  refine add (fun h => ready9482510658690109643 h) ?_
  refine add (fun h => ready9482932873269104843 h) ?_
  refine add (fun h => ready9482941652182257867 h) ?_
  refine add (fun h => ready9483073608609976523 h) ?_
  refine add (fun h => ready9483504600021749963 h) ?_
  refine add (fun h => ready9483504602102124747 h) ?_
  refine add (fun h => ready11609766576207974603 h) ?_
  refine add (fun h => ready11645232421159588043 h) ?_
  refine add (fun h => ready13985547336107184331 h) ?_
  refine add (fun h => ready13987799135920607435 h) ?_
  refine add (fun h => ready14057464194770686155 h) ?_
  refine add (fun h => ready14057604930111557835 h) ?_
  refine add (fun h => ready14059293762825507019 h) ?_
  refine add (fun h => ready14059293780005114059 h) ?_
  refine add (fun h => ready14059715977404502219 h) ?_
  refine add (fun h => ready14059856712745373899 h) ?_
  refine add (fun h => ready14068300893360771275 h) ?_
  refine add (fun h => ready14068300910540378315 h) ?_
  refine add (fun h => ready14095181822356115659 h) ?_
  refine add (fun h => ready14095181839535722699 h) ?_
  exact empty
end C24Bank.F012
