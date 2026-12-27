import Extra452
import Far0113
import Far0279
import Far0183
import Far0301
import Far0304
namespace C24Bank.F184
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨55,387133046095348736,11565243843624345739,6⟩,366866847772181504)
def values : List Nat := [11572944015684052107, 11572944015700828299, 11572944015818268811, 11572944016757531787, 11572944016774307979, 11572944016891748491, 11640413553874477195, 11640413554947956875, 11640431008621568139, 11640431009695047819, 11640483905438785675, 11640483906512265355, 11640501222746923147, 11640501223820402827, 11641046856465686667, 11641064173773824139, 11861174391835762827, 11861174392909242507]
theorem ready11572944015684052107 : Closed 11572944015684052107 := by
  intro r x y z mark
  have a : Bank [3001988164573496459] := add (fun t => kai305 t) empty
  have b := transport (images:=[(11572944015684052107,3001988164573496459,10,[(0, 4), (1, 3), (4, 5)])]) a (by decide +kernel)
  exact b 11572944015684052107 (by decide +kernel) mark
theorem ready11572944015700828299 : Closed 11572944015700828299 := by
  intro r x y z mark
  have a : Bank [269293507721577675] := add (fun t => C24Far.donor113 t) empty
  have b := transport (images:=[(11572944015700828299,269293507721577675,34,[(0, 1), (1, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 11572944015700828299 (by decide +kernel) mark
theorem ready11572944015818268811 : Closed 11572944015818268811 := by
  intro r x y z mark
  have a : Bank [2569616212117196939] := add (fun t => C24Far.donor279 t) empty
  have b := transport (images:=[(11572944015818268811,2569616212117196939,43,[(1, 3), (4, 5)])]) a (by decide +kernel)
  exact b 11572944015818268811 (by decide +kernel) mark
theorem ready11572944016757531787 : Closed 11572944016757531787 := by
  intro r x y z mark
  have a : Bank [3001961776495759499] := add (fun t => kai302 t) empty
  have b := transport (images:=[(11572944016757531787,3001961776495759499,12,[(0, 4), (1, 2), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 11572944016757531787 (by decide +kernel) mark
theorem ready11572944016774307979 : Closed 11572944016774307979 := by
  intro r x y z mark
  have a : Bank [269280365120868555] := add (fun t => kai112 t) empty
  have b := transport (images:=[(11572944016774307979,269280365120868555,36,[(0, 1), (1, 2), (2, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 11572944016774307979 (by decide +kernel) mark
theorem ready11572944016891748491 : Closed 11572944016891748491 := by
  intro r x y z mark
  have a : Bank [840260343888643211] := add (fun t => C24Far.donor183 t) empty
  have b := transport (images:=[(11572944016891748491,840260343888643211,45,[(1, 2), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 11572944016891748491 (by decide +kernel) mark
theorem ready11640413553874477195 : Closed 11640413553874477195 := by
  intro r x y z mark
  exact C24Far.donor1043 mark
theorem ready11640413554947956875 : Closed 11640413554947956875 := by
  intro r x y z mark
  exact C24Far.donor1045 mark
theorem ready11640431008621568139 : Closed 11640431008621568139 := by
  intro r x y z mark
  exact C24Far.donor1046 mark
theorem ready11640431009695047819 : Closed 11640431009695047819 := by
  intro r x y z mark
  exact C24Far.donor1048 mark
theorem ready11640483905438785675 : Closed 11640483905438785675 := by
  intro r x y z mark
  exact C24Far.donor1053 mark
theorem ready11640483906512265355 : Closed 11640483906512265355 := by
  intro r x y z mark
  exact C24Far.donor1054 mark
theorem ready11640501222746923147 : Closed 11640501222746923147 := by
  intro r x y z mark
  exact C24Far.donor1055 mark
theorem ready11640501223820402827 : Closed 11640501223820402827 := by
  intro r x y z mark
  exact C24Far.donor1056 mark
theorem ready11641046856465686667 : Closed 11641046856465686667 := by
  intro r x y z mark
  exact C24Far.donor1058 mark
theorem ready11641064173773824139 : Closed 11641064173773824139 := by
  intro r x y z mark
  exact C24Far.donor1059 mark
theorem ready11861174391835762827 : Closed 11861174391835762827 := by
  intro r x y z mark
  have a : Bank [3001958476065064075] := add (fun t => C24Far.donor301 t) empty
  have b := transport (images:=[(11861174391835762827,3001958476065064075,43,[(0, 5), (1, 3), (4, 5)])]) a (by decide +kernel)
  exact b 11861174391835762827 (by decide +kernel) mark
theorem ready11861174392909242507 : Closed 11861174392909242507 := by
  intro r x y z mark
  have a : Bank [3001971669801947275] := add (fun t => C24Far.donor304 t) empty
  have b := transport (images:=[(11861174392909242507,3001971669801947275,45,[(0, 5), (1, 2), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 11861174392909242507 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready11572944015684052107 h) ?_
  refine add (fun h => ready11572944015700828299 h) ?_
  refine add (fun h => ready11572944015818268811 h) ?_
  refine add (fun h => ready11572944016757531787 h) ?_
  refine add (fun h => ready11572944016774307979 h) ?_
  refine add (fun h => ready11572944016891748491 h) ?_
  refine add (fun h => ready11640413553874477195 h) ?_
  refine add (fun h => ready11640413554947956875 h) ?_
  refine add (fun h => ready11640431008621568139 h) ?_
  refine add (fun h => ready11640431009695047819 h) ?_
  refine add (fun h => ready11640483905438785675 h) ?_
  refine add (fun h => ready11640483906512265355 h) ?_
  refine add (fun h => ready11640501222746923147 h) ?_
  refine add (fun h => ready11640501223820402827 h) ?_
  refine add (fun h => ready11641046856465686667 h) ?_
  refine add (fun h => ready11641064173773824139 h) ?_
  refine add (fun h => ready11861174391835762827 h) ?_
  refine add (fun h => ready11861174392909242507 h) ?_
  exact empty
end C24Bank.F184
