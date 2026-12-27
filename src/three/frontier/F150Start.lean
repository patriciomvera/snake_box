import Extra452
namespace C24Bank.F150
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨62,10299538232695849984,5764607523302715531,6⟩,769851052435702784)
def values : List Nat := [5957492030899795083, 5957499727481189515, 6352128744278503563, 15170383540102934667, 15170391236684329099, 15170944291033100427, 15170946490022801547, 15170951987614494859, 15170954186604195979, 15177138802107134091, 15177146498688528523, 15177420414516506763, 15177428111097901195, 15178541916376577163, 15178546297109263499, 15178546297243480203, 15178549612957971595, 15178553993690657931, 15178553993824874635, 15574300131649171595, 15718978252362265739]
theorem ready5957492030899795083 : Closed 5957492030899795083 := by
  intro r x y z mark
  exact C24Far.donor491 mark
theorem ready5957499727481189515 : Closed 5957499727481189515 := by
  intro r x y z mark
  exact C24Far.donor492 mark
theorem ready6352128744278503563 : Closed 6352128744278503563 := by
  intro r x y z mark
  exact C24Far.donor506 mark
theorem ready15170383540102934667 : Closed 15170383540102934667 := by
  intro r x y z mark
  have a : Bank [11028020745991390347] := add (fun t => C24Far.donor989 t) empty
  have b := transport (images:=[(15170383540102934667,11028020745991390347,41,[(0, 2), (1, 3), (4, 5)])]) a (by decide +kernel)
  exact b 15170383540102934667 (by decide +kernel) mark
theorem ready15170391236684329099 : Closed 15170391236684329099 := by
  intro r x y z mark
  have a : Bank [10487588790706930827] := add (fun t => C24Far.donor932 t) empty
  have b := transport (images:=[(15170391236684329099,10487588790706930827,41,[(0, 2), (1, 3), (4, 5)])]) a (by decide +kernel)
  exact b 15170391236684329099 (by decide +kernel) mark
theorem ready15170944291033100427 : Closed 15170944291033100427 := by
  intro r x y z mark
  have a : Bank [1804648709673485451] := add (fun t => kai247 t) empty
  have b := transport (images:=[(15170944291033100427,1804648709673485451,41,[(0, 2), (1, 3), (4, 5)])]) a (by decide +kernel)
  exact b 15170944291033100427 (by decide +kernel) mark
theorem ready15170946490022801547 : Closed 15170946490022801547 := by
  intro r x y z mark
  have a : Bank [14017462035497136267] := add (fun t => C24Far.donor1189 t) empty
  have b := transport (images:=[(15170946490022801547,14017462035497136267,37,[])]) a (by decide +kernel)
  exact b 15170946490022801547 (by decide +kernel) mark
theorem ready15170951987614494859 : Closed 15170951987614494859 := by
  intro r x y z mark
  have a : Bank [1264216754389025931] := add (fun t => kai205 t) empty
  have b := transport (images:=[(15170951987614494859,1264216754389025931,41,[(0, 2), (1, 3), (4, 5)])]) a (by decide +kernel)
  exact b 15170951987614494859 (by decide +kernel) mark
theorem ready15170954186604195979 : Closed 15170954186604195979 := by
  intro r x y z mark
  have a : Bank [14017462035497144459] := add (fun t => C24Far.donor1190 t) empty
  have b := transport (images:=[(15170954186604195979,14017462035497144459,37,[])]) a (by decide +kernel)
  exact b 15170954186604195979 (by decide +kernel) mark
theorem ready15177138802107134091 : Closed 15177138802107134091 := by
  intro r x y z mark
  have a : Bank [12188223214816900235] := add (fun t => C24Far.donor1072 t) empty
  have b := transport (images:=[(15177138802107134091,12188223214816900235,56,[(0, 5), (2, 3), (3, 5)])]) a (by decide +kernel)
  exact b 15177138802107134091 (by decide +kernel) mark
theorem ready15177146498688528523 : Closed 15177146498688528523 := by
  intro r x y z mark
  have a : Bank [9918409002622170251] := add (fun t => C24Far.donor896 t) empty
  have b := transport (images:=[(15177146498688528523,9918409002622170251,56,[(0, 5), (2, 3), (3, 5)])]) a (by decide +kernel)
  exact b 15177146498688528523 (by decide +kernel) mark
theorem ready15177420414516506763 : Closed 15177420414516506763 := by
  intro r x y z mark
  have a : Bank [5885199899524632715] := add (fun t => C24Far.donor477 t) empty
  have b := transport (images:=[(15177420414516506763,5885199899524632715,20,[(0, 3), (1, 3), (2, 3), (3, 5)])]) a (by decide +kernel)
  exact b 15177420414516506763 (by decide +kernel) mark
theorem ready15177428111097901195 : Closed 15177428111097901195 := by
  intro r x y z mark
  have a : Bank [5885199899121979531] := add (fun t => C24Far.donor476 t) empty
  have b := transport (images:=[(15177428111097901195,5885199899121979531,20,[(0, 3), (1, 3), (2, 3), (3, 5)])]) a (by decide +kernel)
  exact b 15177428111097901195 (by decide +kernel) mark
theorem ready15178541916376577163 : Closed 15178541916376577163 := by
  intro r x y z mark
  have a : Bank [14076717534731858123] := add (fun t => C24Far.donor1219 t) empty
  have b := transport (images:=[(15178541916376577163,14076717534731858123,34,[(0, 1), (1, 4), (3, 4)])]) a (by decide +kernel)
  exact b 15178541916376577163 (by decide +kernel) mark
theorem ready15178546297109263499 : Closed 15178546297109263499 := by
  intro r x y z mark
  have a : Bank [10456948423847604427] := add (fun t => C24Far.donor906 t) empty
  have b := transport (images:=[(15178546297109263499,10456948423847604427,49,[(0, 1), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15178546297109263499 (by decide +kernel) mark
theorem ready15178546297243480203 : Closed 15178546297243480203 := by
  intro r x y z mark
  have a : Bank [14996576848237064395] := add (fun t => C24Far.donor1266 t) empty
  have b := transport (images:=[(15178546297243480203,14996576848237064395,49,[(0, 1), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15178546297243480203 (by decide +kernel) mark
theorem ready15178549612957971595 : Closed 15178549612957971595 := by
  intro r x y z mark
  have a : Bank [14076717534865813707] := add (fun t => C24Far.donor1220 t) empty
  have b := transport (images:=[(15178549612957971595,14076717534865813707,34,[(0, 1), (1, 4), (3, 4)])]) a (by decide +kernel)
  exact b 15178549612957971595 (by decide +kernel) mark
theorem ready15178553993690657931 : Closed 15178553993690657931 := by
  intro r x y z mark
  have a : Bank [10456950622870859979] := add (fun t => C24Far.donor907 t) empty
  have b := transport (images:=[(15178553993690657931,10456950622870859979,49,[(0, 1), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15178553993690657931 (by decide +kernel) mark
theorem ready15178553993824874635 : Closed 15178553993824874635 := by
  intro r x y z mark
  have a : Bank [14996579047260319947] := add (fun t => C24Far.donor1268 t) empty
  have b := transport (images:=[(15178553993824874635,14996579047260319947,49,[(0, 1), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15178553993824874635 (by decide +kernel) mark
theorem ready15574300131649171595 : Closed 15574300131649171595 := by
  intro r x y z mark
  have a : Bank [11053534911997985931] := add (fun t => C24Far.donor999 t) empty
  have b := transport (images:=[(15574300131649171595,11053534911997985931,49,[(0, 2), (1, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 15574300131649171595 (by decide +kernel) mark
theorem ready15718978252362265739 : Closed 15718978252362265739 := by
  intro r x y z mark
  have a : Bank [14494065124550161547] := add (fun t => C24Far.donor1261 t) empty
  have b := transport (images:=[(15718978252362265739,14494065124550161547,10,[(0, 1), (1, 5), (2, 3), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15718978252362265739 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready5957492030899795083 h) ?_
  refine add (fun h => ready5957499727481189515 h) ?_
  refine add (fun h => ready6352128744278503563 h) ?_
  refine add (fun h => ready15170383540102934667 h) ?_
  refine add (fun h => ready15170391236684329099 h) ?_
  refine add (fun h => ready15170944291033100427 h) ?_
  refine add (fun h => ready15170946490022801547 h) ?_
  refine add (fun h => ready15170951987614494859 h) ?_
  refine add (fun h => ready15170954186604195979 h) ?_
  refine add (fun h => ready15177138802107134091 h) ?_
  refine add (fun h => ready15177146498688528523 h) ?_
  refine add (fun h => ready15177420414516506763 h) ?_
  refine add (fun h => ready15177428111097901195 h) ?_
  refine add (fun h => ready15178541916376577163 h) ?_
  refine add (fun h => ready15178546297109263499 h) ?_
  refine add (fun h => ready15178546297243480203 h) ?_
  refine add (fun h => ready15178549612957971595 h) ?_
  refine add (fun h => ready15178553993690657931 h) ?_
  refine add (fun h => ready15178553993824874635 h) ?_
  refine add (fun h => ready15574300131649171595 h) ?_
  refine add (fun h => ready15718978252362265739 h) ?_
  exact empty
end C24Bank.F150
