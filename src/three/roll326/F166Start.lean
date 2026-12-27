import Extra452
import Far0192
import Far0199
import Far0075
import Far0076
import Far0207
import Far0208
import Far0210
import Far0215
import Far0216
import Far0217
import Far0448
import Far0325
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨26,15420148602039960576,771793035,5⟩,15131918224814243840)
def values : List Nat := [120835711268069515, 120839009802952843, 120856327111090315, 1237960158111375499, 1255974538367247499, 1264137467310940299, 1264137468384419979, 1270892866751996043, 1270892867825475723, 1271455680339943563, 1273426005176918155, 1273758315386544267, 1273777762998460555, 1282151711201338507, 1282151728380420235, 1282151729453899915, 4732521729691263115, 5846532633413329035, 5848570011279728779, 5849695911182377099, 5884035858345271435, 5885161758247919755, 9240923834877517963, 9267101006638129291, 9267101007711608971, 9270408407407435915, 9270478707432136843, 9341885596744851595, 10487507305142460555, 10487507306215940235, 10492343989147050123, 10494262704583516299, 10494262705656995979, 10494825518171463819, 13878769432879472779, 13878786750187610251, 13878786870446694539, 13882094425830629515, 13917050218690683019, 13946246667634516107, 13946314820175569035, 13946323427290030219, 13946323478829637771, 13950264076963979403, 13950545603480297611, 13953078826731085963, 13953078878270693515, 13953571615168045195, 15026856453578465419, 15027135729531920523, 15033611853019521163, 15033891128972976267, 15069902471244849291, 15071865099500429451, 15098886697264652427, 15105085743822053515, 15105089042356936843, 15105368318310391947, 15106211643724701835]
theorem ready120835711268069515 : Closed 120835711268069515 := by
  intro r x y z mark
  exact kai33 mark
theorem ready120839009802952843 : Closed 120839009802952843 := by
  intro r x y z mark
  exact kai34 mark
theorem ready120856327111090315 : Closed 120856327111090315 := by
  intro r x y z mark
  exact kai35 mark
theorem ready1237960158111375499 : Closed 1237960158111375499 := by
  intro r x y z mark
  exact C24Far.donor192 mark
theorem ready1255974538367247499 : Closed 1255974538367247499 := by
  intro r x y z mark
  exact C24Far.donor199 mark
theorem ready1264137467310940299 : Closed 1264137467310940299 := by
  intro r x y z mark
  have a : Bank [399464052309409931] := add (fun t => kai136 t) empty
  have b := transport (images:=[(1264137467310940299,399464052309409931,55,[(0, 2)])]) a (by decide +kernel)
  exact b 1264137467310940299 (by decide +kernel) mark
theorem ready1264137468384419979 : Closed 1264137468384419979 := by
  intro r x y z mark
  have a : Bank [399481507056500875] := add (fun t => kai138 t) empty
  have b := transport (images:=[(1264137468384419979,399481507056500875,55,[(0, 2)])]) a (by decide +kernel)
  exact b 1264137468384419979 (by decide +kernel) mark
theorem ready1270892866751996043 : Closed 1270892866751996043 := by
  intro r x y z mark
  have a : Bank [255946998592610443] := add (fun t => C24Far.donor75 t) empty
  have b := transport (images:=[(1270892866751996043,255946998592610443,55,[(0, 1), (1, 2)])]) a (by decide +kernel)
  exact b 1270892866751996043 (by decide +kernel) mark
theorem ready1270892867825475723 : Closed 1270892867825475723 := by
  intro r x y z mark
  have a : Bank [255964315900747915] := add (fun t => C24Far.donor76 t) empty
  have b := transport (images:=[(1270892867825475723,255964315900747915,55,[(0, 1), (1, 2)])]) a (by decide +kernel)
  exact b 1270892867825475723 (by decide +kernel) mark
theorem ready1271455680339943563 : Closed 1271455680339943563 := by
  intro r x y z mark
  exact C24Far.donor207 mark
theorem ready1273426005176918155 : Closed 1273426005176918155 := by
  intro r x y z mark
  exact C24Far.donor208 mark
theorem ready1273758315386544267 : Closed 1273758315386544267 := by
  intro r x y z mark
  exact kai209 mark
theorem ready1273777762998460555 : Closed 1273777762998460555 := by
  intro r x y z mark
  exact C24Far.donor210 mark
theorem ready1282151711201338507 : Closed 1282151711201338507 := by
  intro r x y z mark
  exact C24Far.donor215 mark
theorem ready1282151728380420235 : Closed 1282151728380420235 := by
  intro r x y z mark
  exact C24Far.donor216 mark
theorem ready1282151729453899915 : Closed 1282151729453899915 := by
  intro r x y z mark
  exact C24Far.donor217 mark
theorem ready4732521729691263115 : Closed 4732521729691263115 := by
  intro r x y z mark
  exact kai327 mark
theorem ready5846532633413329035 : Closed 5846532633413329035 := by
  intro r x y z mark
  exact C24Far.donor448 mark
theorem ready5848570011279728779 : Closed 5848570011279728779 := by
  intro r x y z mark
  have a : Bank [129246975218466955] := add (fun t => kai43 t) empty
  have b := transport (images:=[(5848570011279728779,129246975218466955,45,[(0, 1), (1, 2), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 5848570011279728779 (by decide +kernel) mark
theorem ready5849695911182377099 : Closed 5849695911182377099 := by
  intro r x y z mark
  exact C24Far.donor454 mark
theorem ready5884035858345271435 : Closed 5884035858345271435 := by
  intro r x y z mark
  have a : Bank [120835711268069515] := add (fun t => kai33 t) empty
  have b := transport (images:=[(5884035858345271435,120835711268069515,46,[(0, 2), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 5884035858345271435 (by decide +kernel) mark
theorem ready5885161758247919755 : Closed 5885161758247919755 := by
  intro r x y z mark
  exact C24Far.donor475 mark
theorem ready9240923834877517963 : Closed 9240923834877517963 := by
  intro r x y z mark
  exact C24Far.donor585 mark
theorem ready9267101006638129291 : Closed 9267101006638129291 := by
  intro r x y z mark
  exact C24Far.donor612 mark
theorem ready9267101007711608971 : Closed 9267101007711608971 := by
  intro r x y z mark
  have a : Bank [9267101006520688779] := add (fun t => C24Far.donor611 t) empty
  have b := transport (images:=[(9267101007711608971,9267101006520688779,63,[(0, 3), (1, 2), (4, 5)])]) a (by decide +kernel)
  exact b 9267101007711608971 (by decide +kernel) mark
theorem ready9270408407407435915 : Closed 9270408407407435915 := by
  intro r x y z mark
  exact C24Far.donor618 mark
theorem ready9270478707432136843 : Closed 9270478707432136843 := by
  intro r x y z mark
  have a : Bank [9270408407289995403] := add (fun t => C24Far.donor617 t) empty
  have b := transport (images:=[(9270478707432136843,9270408407289995403,63,[(0, 3)])]) a (by decide +kernel)
  exact b 9270478707432136843 (by decide +kernel) mark
theorem ready9341885596744851595 : Closed 9341885596744851595 := by
  intro r x y z mark
  exact C24Far.donor696 mark
theorem ready10487507305142460555 : Closed 10487507305142460555 := by
  intro r x y z mark
  have a : Bank [9267051597597560971] := add (fun t => C24Far.donor603 t) empty
  have b := transport (images:=[(10487507305142460555,9267051597597560971,63,[(0, 3), (1, 2)])]) a (by decide +kernel)
  exact b 10487507305142460555 (by decide +kernel) mark
theorem ready10487507306215940235 : Closed 10487507306215940235 := by
  intro r x y z mark
  have a : Bank [9267043901016166539] := add (fun t => C24Far.donor597 t) empty
  have b := transport (images:=[(10487507306215940235,9267043901016166539,63,[(0, 3), (1, 2)])]) a (by decide +kernel)
  exact b 10487507306215940235 (by decide +kernel) mark
theorem ready10492343989147050123 : Closed 10492343989147050123 := by
  intro r x y z mark
  exact C24Far.donor947 mark
theorem ready10494262704583516299 : Closed 10494262704583516299 := by
  intro r x y z mark
  have a : Bank [9267043901016166539] := add (fun t => C24Far.donor597 t) empty
  have b := transport (images:=[(10494262704583516299,9267043901016166539,18,[(0, 1), (1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 10494262704583516299 (by decide +kernel) mark
theorem ready10494262705656995979 : Closed 10494262705656995979 := by
  intro r x y z mark
  have a : Bank [9270408406597944459] := add (fun t => C24Far.donor616 t) empty
  have b := transport (images:=[(10494262705656995979,9270408406597944459,63,[(0, 3)])]) a (by decide +kernel)
  exact b 10494262705656995979 (by decide +kernel) mark
theorem ready10494825518171463819 : Closed 10494825518171463819 := by
  intro r x y z mark
  have a : Bank [9341885595935360139] := add (fun t => C24Far.donor695 t) empty
  have b := transport (images:=[(10494825518171463819,9341885595935360139,63,[(0, 3), (2, 4)])]) a (by decide +kernel)
  exact b 10494825518171463819 (by decide +kernel) mark
theorem ready13878769432879472779 : Closed 13878769432879472779 := by
  intro r x y z mark
  exact C24Far.donor1109 mark
theorem ready13878786750187610251 : Closed 13878786750187610251 := by
  intro r x y z mark
  exact C24Far.donor1111 mark
theorem ready13878786870446694539 : Closed 13878786870446694539 := by
  intro r x y z mark
  exact C24Far.donor1113 mark
theorem ready13882094425830629515 : Closed 13882094425830629515 := by
  intro r x y z mark
  have a : Bank [9252393853473834123] := add (fun t => C24Far.donor588 t) empty
  have b := transport (images:=[(13882094425830629515,9252393853473834123,43,[(0, 1)])]) a (by decide +kernel)
  exact b 13882094425830629515 (by decide +kernel) mark
theorem ready13917050218690683019 : Closed 13917050218690683019 := by
  intro r x y z mark
  exact C24Far.donor1118 mark
theorem ready13946246667634516107 : Closed 13946246667634516107 := by
  intro r x y z mark
  have a : Bank [129248022382301323] := add (fun t => kai47 t) empty
  have b := transport (images:=[(13946246667634516107,129248022382301323,18,[(0, 1), (1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 13946246667634516107 (by decide +kernel) mark
theorem ready13946314820175569035 : Closed 13946314820175569035 := by
  intro r x y z mark
  have a : Bank [4711660643231781003] := add (fun t => C24Far.donor325 t) empty
  have b := transport (images:=[(13946314820175569035,4711660643231781003,18,[(0, 1), (1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 13946314820175569035 (by decide +kernel) mark
theorem ready13946323427290030219 : Closed 13946323427290030219 := by
  intro r x y z mark
  have a : Bank [13864945410885603467] := add (fun t => C24Far.donor1096 t) empty
  have b := transport (images:=[(13946323427290030219,13864945410885603467,18,[(0, 1), (1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 13946323427290030219 (by decide +kernel) mark
theorem ready13946323478829637771 : Closed 13946323478829637771 := by
  intro r x y z mark
  have a : Bank [13862975086048628875] := add (fun t => C24Far.donor1089 t) empty
  have b := transport (images:=[(13946323478829637771,13862975086048628875,18,[(0, 1), (1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 13946323478829637771 (by decide +kernel) mark
theorem ready13950264076963979403 : Closed 13950264076963979403 := by
  intro r x y z mark
  have a : Bank [13917050220401955979] := add (fun t => C24Far.donor1119 t) empty
  have b := transport (images:=[(13950264076963979403,13917050220401955979,43,[(0, 1), (2, 4)])]) a (by decide +kernel)
  exact b 13950264076963979403 (by decide +kernel) mark
theorem ready13950545603480297611 : Closed 13950545603480297611 := by
  intro r x y z mark
  have a : Bank [129248075501835403] := add (fun t => kai51 t) empty
  have b := transport (images:=[(13950545603480297611,129248075501835403,56,[(0, 1), (1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 13950545603480297611 (by decide +kernel) mark
theorem ready13953078826731085963 : Closed 13953078826731085963 := by
  intro r x y z mark
  have a : Bank [13864937714304209035] := add (fun t => C24Far.donor1094 t) empty
  have b := transport (images:=[(13953078826731085963,13864937714304209035,18,[(0, 1), (1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 13953078826731085963 (by decide +kernel) mark
theorem ready13953078878270693515 : Closed 13953078878270693515 := by
  intro r x y z mark
  have a : Bank [13862967389467234443] := add (fun t => C24Far.donor1087 t) empty
  have b := transport (images:=[(13953078878270693515,13862967389467234443,18,[(0, 1), (1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 13953078878270693515 (by decide +kernel) mark
theorem ready13953571615168045195 : Closed 13953571615168045195 := by
  intro r x y z mark
  have a : Bank [9323308230296781963] := add (fun t => C24Far.donor636 t) empty
  have b := transport (images:=[(13953571615168045195,9323308230296781963,43,[(0, 1), (2, 4)])]) a (by decide +kernel)
  exact b 13953571615168045195 (by decide +kernel) mark
theorem ready15026856453578465419 : Closed 15026856453578465419 := by
  intro r x y z mark
  have a : Bank [129248074730094731] := add (fun t => kai50 t) empty
  have b := transport (images:=[(15026856453578465419,129248074730094731,56,[(0, 1), (1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 15026856453578465419 (by decide +kernel) mark
theorem ready15027135729531920523 : Closed 15027135729531920523 := by
  intro r x y z mark
  have a : Bank [9267051460158607499] := add (fun t => C24Far.donor602 t) empty
  have b := transport (images:=[(15027135729531920523,9267051460158607499,18,[(0, 1), (1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 15027135729531920523 (by decide +kernel) mark
theorem ready15033611853019521163 : Closed 15033611853019521163 := by
  intro r x y z mark
  have a : Bank [120839009802952843] := add (fun t => kai34 t) empty
  have b := transport (images:=[(15033611853019521163,120839009802952843,56,[(0, 2), (2, 3)])]) a (by decide +kernel)
  exact b 15033611853019521163 (by decide +kernel) mark
theorem ready15033891128972976267 : Closed 15033891128972976267 := by
  intro r x y z mark
  have a : Bank [9267043763577213067] := add (fun t => C24Far.donor596 t) empty
  have b := transport (images:=[(15033891128972976267,9267043763577213067,18,[(0, 1), (1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 15033891128972976267 (by decide +kernel) mark
theorem ready15069902471244849291 : Closed 15069902471244849291 := by
  intro r x y z mark
  have a : Bank [9334595833842421899] := add (fun t => C24Far.donor652 t) empty
  have b := transport (images:=[(15069902471244849291,9334595833842421899,18,[(0, 1), (1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 15069902471244849291 (by decide +kernel) mark
theorem ready15071865099500429451 : Closed 15071865099500429451 := by
  intro r x y z mark
  have a : Bank [129246974410281099] := add (fun t => kai42 t) empty
  have b := transport (images:=[(15071865099500429451,129246974410281099,45,[(0, 1), (1, 2), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 15071865099500429451 (by decide +kernel) mark
theorem ready15098886697264652427 : Closed 15098886697264652427 := by
  intro r x y z mark
  have a : Bank [129248073921908875] := add (fun t => kai49 t) empty
  have b := transport (images:=[(15098886697264652427,129248073921908875,56,[(0, 1), (1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 15098886697264652427 (by decide +kernel) mark
theorem ready15105085743822053515 : Closed 15105085743822053515 := by
  intro r x y z mark
  have a : Bank [13928265237557203083] := add (fun t => C24Far.donor1130 t) empty
  have b := transport (images:=[(15105085743822053515,13928265237557203083,51,[(0, 1), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 15105085743822053515 (by decide +kernel) mark
theorem ready15105089042356936843 : Closed 15105089042356936843 := by
  intro r x y z mark
  have a : Bank [13946279636066685067] := add (fun t => C24Far.donor1155 t) empty
  have b := transport (images:=[(15105089042356936843,13946279636066685067,38,[(0, 1), (2, 3)])]) a (by decide +kernel)
  exact b 15105089042356936843 (by decide +kernel) mark
theorem ready15105368318310391947 : Closed 15105368318310391947 := by
  intro r x y z mark
  have a : Bank [9334593634819166347] := add (fun t => C24Far.donor649 t) empty
  have b := transport (images:=[(15105368318310391947,9334593634819166347,18,[(0, 1), (1, 2), (2, 3)])]) a (by decide +kernel)
  exact b 15105368318310391947 (by decide +kernel) mark
theorem ready15106211643724701835 : Closed 15106211643724701835 := by
  intro r x y z mark
  have a : Bank [9316579219134009483] := add (fun t => C24Far.donor635 t) empty
  have b := transport (images:=[(15106211643724701835,9316579219134009483,51,[(0, 1), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 15106211643724701835 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready120835711268069515 h) ?_
  refine add (fun h => ready120839009802952843 h) ?_
  refine add (fun h => ready120856327111090315 h) ?_
  refine add (fun h => ready1237960158111375499 h) ?_
  refine add (fun h => ready1255974538367247499 h) ?_
  refine add (fun h => ready1264137467310940299 h) ?_
  refine add (fun h => ready1264137468384419979 h) ?_
  refine add (fun h => ready1270892866751996043 h) ?_
  refine add (fun h => ready1270892867825475723 h) ?_
  refine add (fun h => ready1271455680339943563 h) ?_
  refine add (fun h => ready1273426005176918155 h) ?_
  refine add (fun h => ready1273758315386544267 h) ?_
  refine add (fun h => ready1273777762998460555 h) ?_
  refine add (fun h => ready1282151711201338507 h) ?_
  refine add (fun h => ready1282151728380420235 h) ?_
  refine add (fun h => ready1282151729453899915 h) ?_
  refine add (fun h => ready4732521729691263115 h) ?_
  refine add (fun h => ready5846532633413329035 h) ?_
  refine add (fun h => ready5848570011279728779 h) ?_
  refine add (fun h => ready5849695911182377099 h) ?_
  refine add (fun h => ready5884035858345271435 h) ?_
  refine add (fun h => ready5885161758247919755 h) ?_
  refine add (fun h => ready9240923834877517963 h) ?_
  refine add (fun h => ready9267101006638129291 h) ?_
  refine add (fun h => ready9267101007711608971 h) ?_
  refine add (fun h => ready9270408407407435915 h) ?_
  refine add (fun h => ready9270478707432136843 h) ?_
  refine add (fun h => ready9341885596744851595 h) ?_
  refine add (fun h => ready10487507305142460555 h) ?_
  refine add (fun h => ready10487507306215940235 h) ?_
  refine add (fun h => ready10492343989147050123 h) ?_
  refine add (fun h => ready10494262704583516299 h) ?_
  refine add (fun h => ready10494262705656995979 h) ?_
  refine add (fun h => ready10494825518171463819 h) ?_
  refine add (fun h => ready13878769432879472779 h) ?_
  refine add (fun h => ready13878786750187610251 h) ?_
  refine add (fun h => ready13878786870446694539 h) ?_
  refine add (fun h => ready13882094425830629515 h) ?_
  refine add (fun h => ready13917050218690683019 h) ?_
  refine add (fun h => ready13946246667634516107 h) ?_
  refine add (fun h => ready13946314820175569035 h) ?_
  refine add (fun h => ready13946323427290030219 h) ?_
  refine add (fun h => ready13946323478829637771 h) ?_
  refine add (fun h => ready13950264076963979403 h) ?_
  refine add (fun h => ready13950545603480297611 h) ?_
  refine add (fun h => ready13953078826731085963 h) ?_
  refine add (fun h => ready13953078878270693515 h) ?_
  refine add (fun h => ready13953571615168045195 h) ?_
  refine add (fun h => ready15026856453578465419 h) ?_
  refine add (fun h => ready15027135729531920523 h) ?_
  refine add (fun h => ready15033611853019521163 h) ?_
  refine add (fun h => ready15033891128972976267 h) ?_
  refine add (fun h => ready15069902471244849291 h) ?_
  refine add (fun h => ready15071865099500429451 h) ?_
  refine add (fun h => ready15098886697264652427 h) ?_
  refine add (fun h => ready15105085743822053515 h) ?_
  refine add (fun h => ready15105089042356936843 h) ?_
  refine add (fun h => ready15105368318310391947 h) ?_
  refine add (fun h => ready15106211643724701835 h) ?_
  exact empty
end C24Bank.F166
