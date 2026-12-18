import Extra452
import Far0368
import Far0370
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨50,13815706050061402112,1125900985090187,6⟩,13524942381939425280)
def values : List Nat := [9341941517035815051, 9882650566430343307, 9918400070315982987, 9918679363447210123, 10490060234593452171, 10492312017227268235, 10994455696394993803, 11035536886665101451, 11062005567636947083, 11062013264100901003, 11066509029825364107, 11066511091409666187, 11066516726289318027, 11066518787873620107, 11071020325916688523, 11071565683681968267]
theorem ready9341941517035815051 : Closed 9341941517035815051 := by
  intro r x y z mark
  have a : Bank [9304055524799561931] := add (fun t => C24Far.donor634 t) empty
  have b := transport (images:=[(9341941517035815051,9304055524799561931,63,[(0, 3), (2, 5), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 9341941517035815051 (by decide +kernel) mark
theorem ready9882650566430343307 : Closed 9882650566430343307 := by
  intro r x y z mark
  have a : Bank [9483495821915742411] := add (fun t => C24Far.donor778 t) empty
  have b := transport (images:=[(9882650566430343307,9483495821915742411,63,[(0, 2), (1, 4), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 9882650566430343307 (by decide +kernel) mark
theorem ready9918400070315982987 : Closed 9918400070315982987 := by
  intro r x y z mark
  have a : Bank [9479063949416895627] := add (fun t => C24Far.donor759 t) empty
  have b := transport (images:=[(9918400070315982987,9479063949416895627,56,[(1, 4)])]) a (by decide +kernel)
  exact b 9918400070315982987 (by decide +kernel) mark
theorem ready9918679363447210123 : Closed 9918679363447210123 := by
  intro r x y z mark
  have a : Bank [9339494965330604235] := add (fun t => C24Far.donor693 t) empty
  have b := transport (images:=[(9918679363447210123,9339494965330604235,56,[(0, 2), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 9918679363447210123 (by decide +kernel) mark
theorem ready10490060234593452171 : Closed 10490060234593452171 := by
  intro r x y z mark
  exact C24Far.donor941 mark
theorem ready10492312017227268235 : Closed 10492312017227268235 := by
  intro r x y z mark
  have a : Bank [9810888860069310603] := add (fun t => C24Far.donor834 t) empty
  have b := transport (images:=[(10492312017227268235,9810888860069310603,22,[(0, 3), (1, 2), (2, 3), (3, 5)])]) a (by decide +kernel)
  exact b 10492312017227268235 (by decide +kernel) mark
theorem ready10994455696394993803 : Closed 10994455696394993803 := by
  intro r x y z mark
  have a : Bank [10576589582335231179] := add (fun t => C24Far.donor964 t) empty
  have b := transport (images:=[(10994455696394993803,10576589582335231179,43,[(0, 3), (1, 4), (2, 3)])]) a (by decide +kernel)
  exact b 10994455696394993803 (by decide +kernel) mark
theorem ready11035536886665101451 : Closed 11035536886665101451 := by
  intro r x y z mark
  have a : Bank [9483610153272242379] := add (fun t => C24Far.donor789 t) empty
  have b := transport (images:=[(11035536886665101451,9483610153272242379,26,[(0, 2), (1, 5), (2, 3)])]) a (by decide +kernel)
  exact b 11035536886665101451 (by decide +kernel) mark
theorem ready11062005567636947083 : Closed 11062005567636947083 := by
  intro r x y z mark
  exact C24Far.donor1002 mark
theorem ready11062013264100901003 : Closed 11062013264100901003 := by
  intro r x y z mark
  have a : Bank [5199207239672705163] := add (fun t => C24Far.donor368 t) empty
  have b := transport (images:=[(11062013264100901003,5199207239672705163,62,[(0, 3), (1, 2), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 11062013264100901003 (by decide +kernel) mark
theorem ready11066509029825364107 : Closed 11066509029825364107 := by
  intro r x y z mark
  exact C24Far.donor1004 mark
theorem ready11066511091409666187 : Closed 11066511091409666187 := by
  intro r x y z mark
  have a : Bank [10576451045984060619] := add (fun t => C24Far.donor963 t) empty
  have b := transport (images:=[(11066511091409666187,10576451045984060619,43,[(0, 3), (1, 3), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 11066511091409666187 (by decide +kernel) mark
theorem ready11066516726289318027 : Closed 11066516726289318027 := by
  intro r x y z mark
  have a : Bank [6352128744278503563] := add (fun t => C24Far.donor506 t) empty
  have b := transport (images:=[(11066516726289318027,6352128744278503563,22,[(0, 3), (1, 2), (2, 3), (3, 5)])]) a (by decide +kernel)
  exact b 11066516726289318027 (by decide +kernel) mark
theorem ready11066518787873620107 : Closed 11066518787873620107 := by
  intro r x y z mark
  have a : Bank [5209287287618192523] := add (fun t => C24Far.donor370 t) empty
  have b := transport (images:=[(11066518787873620107,5209287287618192523,62,[(0, 3), (1, 2), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 11066518787873620107 (by decide +kernel) mark
theorem ready11071020325916688523 : Closed 11071020325916688523 := by
  intro r x y z mark
  have a : Bank [5957451075237749899] := add (fun t => kai489 t) empty
  have b := transport (images:=[(11071020325916688523,5957451075237749899,10,[(0, 1), (1, 2), (2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 11071020325916688523 (by decide +kernel) mark
theorem ready11071565683681968267 : Closed 11071565683681968267 := by
  intro r x y z mark
  exact C24Far.donor1012 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9341941517035815051 h) ?_
  refine add (fun h => ready9882650566430343307 h) ?_
  refine add (fun h => ready9918400070315982987 h) ?_
  refine add (fun h => ready9918679363447210123 h) ?_
  refine add (fun h => ready10490060234593452171 h) ?_
  refine add (fun h => ready10492312017227268235 h) ?_
  refine add (fun h => ready10994455696394993803 h) ?_
  refine add (fun h => ready11035536886665101451 h) ?_
  refine add (fun h => ready11062005567636947083 h) ?_
  refine add (fun h => ready11062013264100901003 h) ?_
  refine add (fun h => ready11066509029825364107 h) ?_
  refine add (fun h => ready11066511091409666187 h) ?_
  refine add (fun h => ready11066516726289318027 h) ?_
  refine add (fun h => ready11066518787873620107 h) ?_
  refine add (fun h => ready11071020325916688523 h) ?_
  refine add (fun h => ready11071565683681968267 h) ?_
  exact empty
end C24Bank.F120
