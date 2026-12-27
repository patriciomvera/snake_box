import Extra452
import Far0426
import Far0424
import Far0421
import Far0422
import Far0294
import Far0140
namespace C24Bank.F165
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨56,15924551760305456128,72057594625171595,6⟩,14483117305058558976)
def values : List Nat := [5272109259864450187, 5272109259865236619, 5272672209817871499, 5276612670514046091, 5276612722052867211, 5277175620467467403, 5277175672006288523, 5307575106929992843, 5307575106930779275, 5312078517579588747, 5312078569118409867, 5849628841865421963, 5885094688930964619, 9918064872813536395, 9918064873886229643, 9922568336074646667, 9922638635026654347, 9922654028189443211, 11071073170119499915, 11071073171192193163, 11071565682609266827, 11071565683681960075, 11071635982633967755, 11071635983706661003, 13920146443249950859, 13946256564127309963, 13946256564128096395, 13946274018874400907, 13946274018875187339, 13953029418315456651, 13953029418316243083, 13953574896341918859, 13953592213650056331, 13953592230830710923, 14493722095294653579, 14494285044175380619, 14494285045248860299, 14494355344200081547, 14494355395739689099, 14498225557483070603, 14498295856435078283, 15647205449270599819, 15648324752107676811]
theorem ready5272109259864450187 : Closed 5272109259864450187 := by
  intro r x y z mark
  exact kai398 mark
theorem ready5272109259865236619 : Closed 5272109259865236619 := by
  intro r x y z mark
  exact kai399 mark
theorem ready5272672209817871499 : Closed 5272672209817871499 := by
  intro r x y z mark
  exact kai403 mark
theorem ready5276612670514046091 : Closed 5276612670514046091 := by
  intro r x y z mark
  exact kai405 mark
theorem ready5276612722052867211 : Closed 5276612722052867211 := by
  intro r x y z mark
  exact kai406 mark
theorem ready5277175620467467403 : Closed 5277175620467467403 := by
  intro r x y z mark
  exact kai407 mark
theorem ready5277175672006288523 : Closed 5277175672006288523 := by
  intro r x y z mark
  exact kai408 mark
theorem ready5307575106929992843 : Closed 5307575106929992843 := by
  intro r x y z mark
  exact kai430 mark
theorem ready5307575106930779275 : Closed 5307575106930779275 := by
  intro r x y z mark
  exact kai431 mark
theorem ready5312078517579588747 : Closed 5312078517579588747 := by
  intro r x y z mark
  exact kai438 mark
theorem ready5312078569118409867 : Closed 5312078569118409867 := by
  intro r x y z mark
  have a : Bank [5272672209786414219] := add (fun t => kai402 t) empty
  have b := transport (images:=[(5312078569118409867,5272672209786414219,24,[(0, 2), (1, 3), (2, 5), (3, 4)])]) a (by decide +kernel)
  exact b 5312078569118409867 (by decide +kernel) mark
theorem ready5849628841865421963 : Closed 5849628841865421963 := by
  intro r x y z mark
  exact C24Far.donor453 mark
theorem ready5885094688930964619 : Closed 5885094688930964619 := by
  intro r x y z mark
  exact C24Far.donor474 mark
theorem ready9918064872813536395 : Closed 9918064872813536395 := by
  intro r x y z mark
  exact C24Far.donor888 mark
theorem ready9918064873886229643 : Closed 9918064873886229643 := by
  intro r x y z mark
  have a : Bank [7576544894278476939] := add (fun t => kai576 t) empty
  have b := transport (images:=[(9918064873886229643,7576544894278476939,27,[(0, 3), (1, 2), (2, 5), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 9918064873886229643 (by decide +kernel) mark
theorem ready9922568336074646667 : Closed 9922568336074646667 := by
  intro r x y z mark
  have a : Bank [5270701885066880139] := add (fun t => kai394 t) empty
  have b := transport (images:=[(9922568336074646667,5270701885066880139,27,[(0, 3), (1, 2), (2, 5), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 9922568336074646667 (by decide +kernel) mark
theorem ready9922638635026654347 : Closed 9922638635026654347 := by
  intro r x y z mark
  have a : Bank [6423271563132707979] := add (fun t => C24Far.donor538 t) empty
  have b := transport (images:=[(9922638635026654347,6423271563132707979,27,[(0, 3), (1, 2), (2, 4), (3, 5)])]) a (by decide +kernel)
  exact b 9922638635026654347 (by decide +kernel) mark
theorem ready9922654028189443211 : Closed 9922654028189443211 := by
  intro r x y z mark
  exact C24Far.donor901 mark
theorem ready11071073170119499915 : Closed 11071073170119499915 := by
  intro r x y z mark
  exact C24Far.donor1009 mark
theorem ready11071073171192193163 : Closed 11071073171192193163 := by
  intro r x y z mark
  have a : Bank [7576544892937351307] := add (fun t => C24Far.donor575 t) empty
  have b := transport (images:=[(11071073171192193163,7576544892937351307,27,[(0, 3), (1, 2), (2, 5), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 11071073171192193163 (by decide +kernel) mark
theorem ready11071565682609266827 : Closed 11071565682609266827 := by
  intro r x y z mark
  exact C24Far.donor1011 mark
theorem ready11071565683681960075 : Closed 11071565683681960075 := by
  intro r x y z mark
  have a : Bank [5306730681279488139] := add (fun t => C24Far.donor426 t) empty
  have b := transport (images:=[(11071565683681960075,5306730681279488139,27,[(0, 3), (1, 2), (2, 5), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 11071565683681960075 (by decide +kernel) mark
theorem ready11071635982633967755 : Closed 11071635982633967755 := by
  intro r x y z mark
  exact C24Far.donor1013 mark
theorem ready11071635983706661003 : Closed 11071635983706661003 := by
  intro r x y z mark
  have a : Bank [5306730680742621323] := add (fun t => C24Far.donor424 t) empty
  have b := transport (images:=[(11071635983706661003,5306730680742621323,27,[(0, 3), (1, 2), (2, 5), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 11071635983706661003 (by decide +kernel) mark
theorem ready13920146443249950859 : Closed 13920146443249950859 := by
  intro r x y z mark
  exact C24Far.donor1121 mark
theorem ready13946256564127309963 : Closed 13946256564127309963 := by
  intro r x y z mark
  have a : Bank [7575418993097617547] := add (fun t => C24Far.donor572 t) empty
  have b := transport (images:=[(13946256564127309963,7575418993097617547,48,[(0, 2), (1, 3), (2, 5), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 13946256564127309963 (by decide +kernel) mark
theorem ready13946256564128096395 : Closed 13946256564128096395 := by
  intro r x y z mark
  exact C24Far.donor1150 mark
theorem ready13946274018874400907 : Closed 13946274018874400907 := by
  intro r x y z mark
  have a : Bank [5305604780902887563] := add (fun t => C24Far.donor421 t) empty
  have b := transport (images:=[(13946274018874400907,5305604780902887563,48,[(0, 2), (1, 3), (2, 5), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 13946274018874400907 (by decide +kernel) mark
theorem ready13946274018875187339 : Closed 13946274018875187339 := by
  intro r x y z mark
  exact C24Far.donor1153 mark
theorem ready13953029418315456651 : Closed 13953029418315456651 := by
  intro r x y z mark
  have a : Bank [5305604781439754379] := add (fun t => C24Far.donor422 t) empty
  have b := transport (images:=[(13953029418315456651,5305604781439754379,48,[(0, 2), (1, 3), (2, 5), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 13953029418315456651 (by decide +kernel) mark
theorem ready13953029418316243083 : Closed 13953029418316243083 := by
  intro r x y z mark
  exact C24Far.donor1176 mark
theorem ready13953574896341918859 : Closed 13953574896341918859 := by
  intro r x y z mark
  have a : Bank [11609766576207974603] := add (fun t => C24Far.donor1028 t) empty
  have b := transport (images:=[(13953574896341918859,11609766576207974603,49,[(0, 1), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 13953574896341918859 (by decide +kernel) mark
theorem ready13953592213650056331 : Closed 13953592213650056331 := by
  intro r x y z mark
  have a : Bank [2979735009738674315] := add (fun t => C24Far.donor294 t) empty
  have b := transport (images:=[(13953592213650056331,2979735009738674315,49,[(0, 3), (1, 3), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 13953592213650056331 (by decide +kernel) mark
theorem ready13953592230830710923 : Closed 13953592230830710923 := by
  intro r x y z mark
  exact C24Far.donor1179 mark
theorem ready14493722095294653579 : Closed 14493722095294653579 := by
  intro r x y z mark
  have a : Bank [9611594544841801867] := add (fun t => C24Far.donor810 t) empty
  have b := transport (images:=[(14493722095294653579,9611594544841801867,27,[(0, 4), (1, 4), (2, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 14493722095294653579 (by decide +kernel) mark
theorem ready14494285044175380619 : Closed 14494285044175380619 := by
  intro r x y z mark
  have a : Bank [13953623153702913163] := add (fun t => C24Far.donor1181 t) empty
  have b := transport (images:=[(14494285044175380619,13953623153702913163,62,[(1, 2), (2, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 14494285044175380619 (by decide +kernel) mark
theorem ready14494285045248860299 : Closed 14494285045248860299 := by
  intro r x y z mark
  have a : Bank [14078567104133764235] := add (fun t => C24Far.donor1222 t) empty
  have b := transport (images:=[(14494285045248860299,14078567104133764235,48,[(0, 1), (1, 3), (2, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14494285045248860299 (by decide +kernel) mark
theorem ready14494355344200081547 : Closed 14494355344200081547 := by
  intro r x y z mark
  have a : Bank [14097707539116631179] := add (fun t => C24Far.donor1237 t) empty
  have b := transport (images:=[(14494355344200081547,14097707539116631179,10,[(0, 1), (1, 2), (2, 5), (3, 4)])]) a (by decide +kernel)
  exact b 14494355344200081547 (by decide +kernel) mark
theorem ready14494355395739689099 : Closed 14494355395739689099 := by
  intro r x y z mark
  have a : Bank [584126979676344459] := add (fun t => C24Far.donor140 t) empty
  have b := transport (images:=[(14494355395739689099,584126979676344459,38,[(0, 2), (1, 4), (3, 4)])]) a (by decide +kernel)
  exact b 14494355395739689099 (by decide +kernel) mark
theorem ready14498225557483070603 : Closed 14498225557483070603 := by
  intro r x y z mark
  have a : Bank [9468077353686048907] := add (fun t => C24Far.donor752 t) empty
  have b := transport (images:=[(14498225557483070603,9468077353686048907,27,[(1, 4), (2, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 14498225557483070603 (by decide +kernel) mark
theorem ready14498295856435078283 : Closed 14498295856435078283 := by
  intro r x y z mark
  have a : Bank [10620647031751876747] := add (fun t => C24Far.donor968 t) empty
  have b := transport (images:=[(14498295856435078283,10620647031751876747,27,[(1, 5), (2, 5), (3, 5)])]) a (by decide +kernel)
  exact b 14498295856435078283 (by decide +kernel) mark
theorem ready15647205449270599819 : Closed 15647205449270599819 := by
  intro r x y z mark
  have a : Bank [14493492158334813323] := add (fun t => C24Far.donor1258 t) empty
  have b := transport (images:=[(15647205449270599819,14493492158334813323,56,[(0, 1), (1, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15647205449270599819 (by decide +kernel) mark
theorem ready15648324752107676811 : Closed 15648324752107676811 := by
  intro r x y z mark
  have a : Bank [11036743120461268107] := add (fun t => C24Far.donor993 t) empty
  have b := transport (images:=[(15648324752107676811,11036743120461268107,10,[(0, 5), (1, 3), (4, 5)])]) a (by decide +kernel)
  exact b 15648324752107676811 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready5272109259864450187 h) ?_
  refine add (fun h => ready5272109259865236619 h) ?_
  refine add (fun h => ready5272672209817871499 h) ?_
  refine add (fun h => ready5276612670514046091 h) ?_
  refine add (fun h => ready5276612722052867211 h) ?_
  refine add (fun h => ready5277175620467467403 h) ?_
  refine add (fun h => ready5277175672006288523 h) ?_
  refine add (fun h => ready5307575106929992843 h) ?_
  refine add (fun h => ready5307575106930779275 h) ?_
  refine add (fun h => ready5312078517579588747 h) ?_
  refine add (fun h => ready5312078569118409867 h) ?_
  refine add (fun h => ready5849628841865421963 h) ?_
  refine add (fun h => ready5885094688930964619 h) ?_
  refine add (fun h => ready9918064872813536395 h) ?_
  refine add (fun h => ready9918064873886229643 h) ?_
  refine add (fun h => ready9922568336074646667 h) ?_
  refine add (fun h => ready9922638635026654347 h) ?_
  refine add (fun h => ready9922654028189443211 h) ?_
  refine add (fun h => ready11071073170119499915 h) ?_
  refine add (fun h => ready11071073171192193163 h) ?_
  refine add (fun h => ready11071565682609266827 h) ?_
  refine add (fun h => ready11071565683681960075 h) ?_
  refine add (fun h => ready11071635982633967755 h) ?_
  refine add (fun h => ready11071635983706661003 h) ?_
  refine add (fun h => ready13920146443249950859 h) ?_
  refine add (fun h => ready13946256564127309963 h) ?_
  refine add (fun h => ready13946256564128096395 h) ?_
  refine add (fun h => ready13946274018874400907 h) ?_
  refine add (fun h => ready13946274018875187339 h) ?_
  refine add (fun h => ready13953029418315456651 h) ?_
  refine add (fun h => ready13953029418316243083 h) ?_
  refine add (fun h => ready13953574896341918859 h) ?_
  refine add (fun h => ready13953592213650056331 h) ?_
  refine add (fun h => ready13953592230830710923 h) ?_
  refine add (fun h => ready14493722095294653579 h) ?_
  refine add (fun h => ready14494285044175380619 h) ?_
  refine add (fun h => ready14494285045248860299 h) ?_
  refine add (fun h => ready14494355344200081547 h) ?_
  refine add (fun h => ready14494355395739689099 h) ?_
  refine add (fun h => ready14498225557483070603 h) ?_
  refine add (fun h => ready14498295856435078283 h) ?_
  refine add (fun h => ready15647205449270599819 h) ?_
  refine add (fun h => ready15648324752107676811 h) ?_
  exact empty
end C24Bank.F165
