import Extra452
import Far0109
import Far0113
import Far0320
import Far0319
import Far0388
import Far0385
import Far0384
import Far0298
import Far0278
import Far0182
import Far0297
import Far0299
import Far0110
import Far0106
import Far0420
namespace C24Bank.F018
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨31,17581977303098859520,2348827851,5⟩,8358605265707212800)
def values : List Nat := [224803075107341515, 224803075373679819, 265037487189017803, 269293507721577675, 277737756756559051, 277737757022897355, 280800085884814539, 281115456743425227, 4640848574644503755, 4642818899481478347, 5928876968294499531, 5930847293131474123, 5965750190243595467, 9450128943856239819, 9452380726490055883, 9468143325185852619, 10387441509655930059, 10389411834492904651, 10405455890985542859, 10407426215822517451, 10460889092549788875, 10461451836344788171, 10461451905064256715, 10461452042501113035, 10461478293343323339, 10476651691245585611, 10478903473879401675, 10479466217674400971, 10479466286393869515, 10479466423830725835, 10479492674672936139, 10522548605123839179, 10524518929960813771, 10540562986453451979, 10542533311290426571, 10549288590472398027, 10549288727909254347, 10576451045984060619, 10605003181114016971, 10605020773031625931, 10620765779809813707, 10620783371727422667, 10623017562443629771, 10623035154361238731, 14079688606124885195, 14079995180890481867]
theorem ready224803075107341515 : Closed 224803075107341515 := by
  intro r x y z mark
  exact kai72 mark
theorem ready224803075373679819 : Closed 224803075373679819 := by
  intro r x y z mark
  exact kai73 mark
theorem ready265037487189017803 : Closed 265037487189017803 := by
  intro r x y z mark
  exact C24Far.donor109 mark
theorem ready269293507721577675 : Closed 269293507721577675 := by
  intro r x y z mark
  exact C24Far.donor113 mark
theorem ready277737756756559051 : Closed 277737756756559051 := by
  intro r x y z mark
  exact kai128 mark
theorem ready277737757022897355 : Closed 277737757022897355 := by
  intro r x y z mark
  exact kai129 mark
theorem ready280800085884814539 : Closed 280800085884814539 := by
  intro r x y z mark
  exact kai132 mark
theorem ready281115456743425227 : Closed 281115456743425227 := by
  intro r x y z mark
  exact kai134 mark
theorem ready4640848574644503755 : Closed 4640848574644503755 := by
  intro r x y z mark
  exact C24Far.donor320 mark
theorem ready4642818899481478347 : Closed 4642818899481478347 := by
  intro r x y z mark
  have a : Bank [4640848572530574539] := add (fun t => C24Far.donor319 t) empty
  have b := transport (images:=[(4642818899481478347,4640848572530574539,47,[(0, 2)])]) a (by decide +kernel)
  exact b 4642818899481478347 (by decide +kernel) mark
theorem ready5928876968294499531 : Closed 5928876968294499531 := by
  intro r x y z mark
  have a : Bank [5270138936387470475] := add (fun t => C24Far.donor388 t) empty
  have b := transport (images:=[(5928876968294499531,5270138936387470475,59,[(0, 2), (2, 4)])]) a (by decide +kernel)
  exact b 5928876968294499531 (by decide +kernel) mark
theorem ready5930847293131474123 : Closed 5930847293131474123 := by
  intro r x y z mark
  have a : Bank [5270138934239995019] := add (fun t => C24Far.donor385 t) empty
  have b := transport (images:=[(5930847293131474123,5270138934239995019,59,[(0, 2), (2, 4)])]) a (by decide +kernel)
  exact b 5930847293131474123 (by decide +kernel) mark
theorem ready5965750190243595467 : Closed 5965750190243595467 := by
  intro r x y z mark
  have a : Bank [5270138933703128203] := add (fun t => C24Far.donor384 t) empty
  have b := transport (images:=[(5965750190243595467,5270138933703128203,59,[(0, 2), (2, 4)])]) a (by decide +kernel)
  exact b 5965750190243595467 (by decide +kernel) mark
theorem ready9450128943856239819 : Closed 9450128943856239819 := by
  intro r x y z mark
  have a : Bank [2997467933271445643] := add (fun t => C24Far.donor298 t) empty
  have b := transport (images:=[(9450128943856239819,2997467933271445643,34,[(0, 4), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 9450128943856239819 (by decide +kernel) mark
theorem ready9452380726490055883 : Closed 9452380726490055883 := by
  intro r x y z mark
  have a : Bank [2565975574494597323] := add (fun t => C24Far.donor278 t) empty
  have b := transport (images:=[(9452380726490055883,2565975574494597323,43,[(2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 9452380726490055883 (by decide +kernel) mark
theorem ready9468143325185852619 : Closed 9468143325185852619 := by
  intro r x y z mark
  have a : Bank [808735215215481995] := add (fun t => C24Far.donor182 t) empty
  have b := transport (images:=[(9468143325185852619,808735215215481995,51,[(0, 2), (2, 3)])]) a (by decide +kernel)
  exact b 9468143325185852619 (by decide +kernel) mark
theorem ready10387441509655930059 : Closed 10387441509655930059 := by
  intro r x y z mark
  have a : Bank [7575965332214677643] := add (fun t => kai573 t) empty
  have b := transport (images:=[(10387441509655930059,7575965332214677643,18,[(0, 4), (2, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 10387441509655930059 (by decide +kernel) mark
theorem ready10389411834492904651 : Closed 10389411834492904651 := by
  intro r x y z mark
  have a : Bank [7569209932974948491] := add (fun t => kai571 t) empty
  have b := transport (images:=[(10389411834492904651,7569209932974948491,20,[(0, 4), (1, 4), (2, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 10389411834492904651 (by decide +kernel) mark
theorem ready10405455890985542859 : Closed 10405455890985542859 := by
  intro r x y z mark
  have a : Bank [4880979506721211595] := add (fun t => kai365 t) empty
  have b := transport (images:=[(10405455890985542859,4880979506721211595,43,[(0, 2), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 10405455890985542859 (by decide +kernel) mark
theorem ready10407426215822517451 : Closed 10407426215822517451 := by
  intro r x y z mark
  have a : Bank [4880966312179028171] := add (fun t => kai364 t) empty
  have b := transport (images:=[(10407426215822517451,4880966312179028171,45,[(0, 2), (1, 2), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 10407426215822517451 (by decide +kernel) mark
theorem ready10460889092549788875 : Closed 10460889092549788875 := by
  intro r x y z mark
  exact C24Far.donor908 mark
theorem ready10461451836344788171 : Closed 10461451836344788171 := by
  intro r x y z mark
  have a : Bank [7569192478227857547] := add (fun t => kai570 t) empty
  have b := transport (images:=[(10461451836344788171,7569192478227857547,20,[(0, 4), (1, 4), (2, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 10461451836344788171 (by decide +kernel) mark
theorem ready10461451905064256715 : Closed 10461451905064256715 := by
  intro r x y z mark
  have a : Bank [2957506459800473739] := add (fun t => kai288 t) empty
  have b := transport (images:=[(10461451905064256715,2957506459800473739,20,[(0, 4), (1, 4), (2, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 10461451905064256715 (by decide +kernel) mark
theorem ready10461452042501113035 : Closed 10461452042501113035 := by
  intro r x y z mark
  exact C24Far.donor910 mark
theorem ready10461478293343323339 : Closed 10461478293343323339 := by
  intro r x y z mark
  have a : Bank [2957576811364782219] := add (fun t => kai289 t) empty
  have b := transport (images:=[(10461478293343323339,2957576811364782219,20,[(0, 4), (1, 4), (2, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 10461478293343323339 (by decide +kernel) mark
theorem ready10476651691245585611 : Closed 10476651691245585611 := by
  intro r x y z mark
  exact C24Far.donor913 mark
theorem ready10478903473879401675 : Closed 10478903473879401675 := by
  intro r x y z mark
  exact C24Far.donor914 mark
theorem ready10479466217674400971 : Closed 10479466217674400971 := by
  intro r x y z mark
  have a : Bank [4876462712553754827] := add (fun t => kai358 t) empty
  have b := transport (images:=[(10479466217674400971,4876462712553754827,45,[(0, 2), (1, 2), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 10479466217674400971 (by decide +kernel) mark
theorem ready10479466286393869515 : Closed 10479466286393869515 := by
  intro r x y z mark
  have a : Bank [264776762845843659] := add (fun t => kai103 t) empty
  have b := transport (images:=[(10479466286393869515,264776762845843659,45,[(0, 2), (1, 2), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 10479466286393869515 (by decide +kernel) mark
theorem ready10479466423830725835 : Closed 10479466423830725835 := by
  intro r x y z mark
  exact C24Far.donor915 mark
theorem ready10479492674672936139 : Closed 10479492674672936139 := by
  intro r x y z mark
  have a : Bank [280539361541640395] := add (fun t => kai131 t) empty
  have b := transport (images:=[(10479492674672936139,280539361541640395,45,[(0, 2), (1, 2), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 10479492674672936139 (by decide +kernel) mark
theorem ready10522548605123839179 : Closed 10522548605123839179 := by
  intro r x y z mark
  have a : Bank [2997465871687143563] := add (fun t => C24Far.donor297 t) empty
  have b := transport (images:=[(10522548605123839179,2997465871687143563,34,[(0, 4), (2, 4)])]) a (by decide +kernel)
  exact b 10522548605123839179 (by decide +kernel) mark
theorem ready10524518929960813771 : Closed 10524518929960813771 := by
  intro r x y z mark
  have a : Bank [3000817183129388171] := add (fun t => C24Far.donor299 t) empty
  have b := transport (images:=[(10524518929960813771,3000817183129388171,36,[(0, 4), (1, 4), (2, 4)])]) a (by decide +kernel)
  exact b 10524518929960813771 (by decide +kernel) mark
theorem ready10540562986453451979 : Closed 10540562986453451979 := by
  intro r x y z mark
  have a : Bank [268305321515324555] := add (fun t => C24Far.donor110 t) empty
  have b := transport (images:=[(10540562986453451979,268305321515324555,51,[(0, 2)])]) a (by decide +kernel)
  exact b 10540562986453451979 (by decide +kernel) mark
theorem ready10542533311290426571 : Closed 10542533311290426571 := by
  intro r x y z mark
  have a : Bank [264901284653470859] := add (fun t => C24Far.donor106 t) empty
  have b := transport (images:=[(10542533311290426571,264901284653470859,53,[(0, 2), (1, 2)])]) a (by decide +kernel)
  exact b 10542533311290426571 (by decide +kernel) mark
theorem ready10549288590472398027 : Closed 10549288590472398027 := by
  intro r x y z mark
  exact C24Far.donor956 mark
theorem ready10549288727909254347 : Closed 10549288727909254347 := by
  intro r x y z mark
  exact C24Far.donor957 mark
theorem ready10576451045984060619 : Closed 10576451045984060619 := by
  intro r x y z mark
  exact C24Far.donor963 mark
theorem ready10605003181114016971 : Closed 10605003181114016971 := by
  intro r x y z mark
  exact C24Far.donor965 mark
theorem ready10605020773031625931 : Closed 10605020773031625931 := by
  intro r x y z mark
  exact C24Far.donor966 mark
theorem ready10620765779809813707 : Closed 10620765779809813707 := by
  intro r x y z mark
  exact C24Far.donor969 mark
theorem ready10620783371727422667 : Closed 10620783371727422667 := by
  intro r x y z mark
  exact C24Far.donor970 mark
theorem ready10623017562443629771 : Closed 10623017562443629771 := by
  intro r x y z mark
  exact C24Far.donor972 mark
theorem ready10623035154361238731 : Closed 10623035154361238731 := by
  intro r x y z mark
  have a : Bank [10605020773031625931] := add (fun t => C24Far.donor966 t) empty
  have b := transport (images:=[(10623035154361238731,10605020773031625931,20,[(1, 5), (2, 4)])]) a (by decide +kernel)
  exact b 10623035154361238731 (by decide +kernel) mark
theorem ready14079688606124885195 : Closed 14079688606124885195 := by
  intro r x y z mark
  have a : Bank [11066509029825364107] := add (fun t => C24Far.donor1004 t) empty
  have b := transport (images:=[(14079688606124885195,11066509029825364107,45,[(0, 1), (1, 4), (2, 4)])]) a (by decide +kernel)
  exact b 14079688606124885195 (by decide +kernel) mark
theorem ready14079995180890481867 : Closed 14079995180890481867 := by
  intro r x y z mark
  have a : Bank [5298883468622856331] := add (fun t => C24Far.donor420 t) empty
  have b := transport (images:=[(14079995180890481867,5298883468622856331,48,[(0, 4), (1, 2), (2, 3), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 14079995180890481867 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready224803075107341515 h) ?_
  refine add (fun h => ready224803075373679819 h) ?_
  refine add (fun h => ready265037487189017803 h) ?_
  refine add (fun h => ready269293507721577675 h) ?_
  refine add (fun h => ready277737756756559051 h) ?_
  refine add (fun h => ready277737757022897355 h) ?_
  refine add (fun h => ready280800085884814539 h) ?_
  refine add (fun h => ready281115456743425227 h) ?_
  refine add (fun h => ready4640848574644503755 h) ?_
  refine add (fun h => ready4642818899481478347 h) ?_
  refine add (fun h => ready5928876968294499531 h) ?_
  refine add (fun h => ready5930847293131474123 h) ?_
  refine add (fun h => ready5965750190243595467 h) ?_
  refine add (fun h => ready9450128943856239819 h) ?_
  refine add (fun h => ready9452380726490055883 h) ?_
  refine add (fun h => ready9468143325185852619 h) ?_
  refine add (fun h => ready10387441509655930059 h) ?_
  refine add (fun h => ready10389411834492904651 h) ?_
  refine add (fun h => ready10405455890985542859 h) ?_
  refine add (fun h => ready10407426215822517451 h) ?_
  refine add (fun h => ready10460889092549788875 h) ?_
  refine add (fun h => ready10461451836344788171 h) ?_
  refine add (fun h => ready10461451905064256715 h) ?_
  refine add (fun h => ready10461452042501113035 h) ?_
  refine add (fun h => ready10461478293343323339 h) ?_
  refine add (fun h => ready10476651691245585611 h) ?_
  refine add (fun h => ready10478903473879401675 h) ?_
  refine add (fun h => ready10479466217674400971 h) ?_
  refine add (fun h => ready10479466286393869515 h) ?_
  refine add (fun h => ready10479466423830725835 h) ?_
  refine add (fun h => ready10479492674672936139 h) ?_
  refine add (fun h => ready10522548605123839179 h) ?_
  refine add (fun h => ready10524518929960813771 h) ?_
  refine add (fun h => ready10540562986453451979 h) ?_
  refine add (fun h => ready10542533311290426571 h) ?_
  refine add (fun h => ready10549288590472398027 h) ?_
  refine add (fun h => ready10549288727909254347 h) ?_
  refine add (fun h => ready10576451045984060619 h) ?_
  refine add (fun h => ready10605003181114016971 h) ?_
  refine add (fun h => ready10605020773031625931 h) ?_
  refine add (fun h => ready10620765779809813707 h) ?_
  refine add (fun h => ready10620783371727422667 h) ?_
  refine add (fun h => ready10623017562443629771 h) ?_
  refine add (fun h => ready10623035154361238731 h) ?_
  refine add (fun h => ready14079688606124885195 h) ?_
  refine add (fun h => ready14079995180890481867 h) ?_
  exact empty
end C24Bank.F018
