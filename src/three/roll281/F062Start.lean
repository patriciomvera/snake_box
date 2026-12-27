import Extra452
import Far0425
namespace C24Bank.F062
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨47,233975198942240768,13835198793844277451,6⟩,233931218477129728)
def values : List Nat := [13913489743228977355, 13915712938560471243, 13915712955740078283, 13915715137583726795, 13915741525862793419, 13915741542639747275, 13915741543159840971, 14059829243294015691, 14059830325609259211, 14059846698041106635]
theorem ready13913489743228977355 : Closed 13913489743228977355 := by
  intro r x y z mark
  have a : Bank [11070986377197040779] := add (fun t => C24Far.donor1008 t) empty
  have b := transport (images:=[(13913489743228977355,11070986377197040779,10,[(0, 5), (1, 4), (2, 3), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 13913489743228977355 (by decide +kernel) mark
theorem ready13915712938560471243 : Closed 13915712938560471243 := by
  intro r x y z mark
  have a : Bank [116158115484025035] := add (fun t => kai26 t) empty
  have b := transport (images:=[(13915712938560471243,116158115484025035,21,[(1, 4), (2, 5), (4, 5)])]) a (by decide +kernel)
  exact b 13915712938560471243 (by decide +kernel) mark
theorem ready13915712955740078283 : Closed 13915712955740078283 := by
  intro r x y z mark
  have a : Bank [80692268418482379] := add (fun t => kai10 t) empty
  have b := transport (images:=[(13915712955740078283,80692268418482379,21,[(1, 4), (2, 5), (4, 5)])]) a (by decide +kernel)
  exact b 13915712955740078283 (by decide +kernel) mark
theorem ready13915715137583726795 : Closed 13915715137583726795 := by
  intro r x y z mark
  have a : Bank [260273303543103691] := add (fun t => kai86 t) empty
  have b := transport (images:=[(13915715137583726795,260273303543103691,21,[(1, 4), (2, 5), (4, 5)])]) a (by decide +kernel)
  exact b 13915715137583726795 (by decide +kernel) mark
theorem ready13915741525862793419 : Closed 13915741525862793419 := by
  intro r x y z mark
  have a : Bank [10563822278415777931] := add (fun t => C24Far.donor958 t) empty
  have b := transport (images:=[(13915741525862793419,10563822278415777931,37,[(0, 1), (1, 4), (2, 5), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 13915741525862793419 (by decide +kernel) mark
theorem ready13915741542639747275 : Closed 13915741542639747275 := by
  intro r x y z mark
  have a : Bank [9339492784562782411] := add (fun t => C24Far.donor690 t) empty
  have b := transport (images:=[(13915741542639747275,9339492784562782411,37,[(1, 5), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 13915741542639747275 (by decide +kernel) mark
theorem ready13915741543159840971 : Closed 13915741543159840971 := by
  intro r x y z mark
  have a : Bank [10631983255034037387] := add (fun t => C24Far.donor973 t) empty
  have b := transport (images:=[(13915741543159840971,10631983255034037387,45,[(0, 1), (1, 2), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 13915741543159840971 (by decide +kernel) mark
theorem ready14059829243294015691 : Closed 14059829243294015691 := by
  intro r x y z mark
  have a : Bank [6459300360183914635] := add (fun t => C24Far.donor552 t) empty
  have b := transport (images:=[(14059829243294015691,6459300360183914635,20,[(0, 5), (1, 5), (2, 3), (3, 5)])]) a (by decide +kernel)
  exact b 14059829243294015691 (by decide +kernel) mark
theorem ready14059830325609259211 : Closed 14059830325609259211 := by
  intro r x y z mark
  have a : Bank [5306730681044607115] := add (fun t => C24Far.donor425 t) empty
  have b := transport (images:=[(14059830325609259211,5306730681044607115,20,[(0, 5), (1, 5), (2, 5)])]) a (by decide +kernel)
  exact b 14059830325609259211 (by decide +kernel) mark
theorem ready14059846698041106635 : Closed 14059846698041106635 := by
  intro r x y z mark
  have a : Bank [6423834513118371979] := add (fun t => C24Far.donor541 t) empty
  have b := transport (images:=[(14059846698041106635,6423834513118371979,20,[(0, 5), (1, 5), (2, 3), (3, 5)])]) a (by decide +kernel)
  exact b 14059846698041106635 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready13913489743228977355 h) ?_
  refine add (fun h => ready13915712938560471243 h) ?_
  refine add (fun h => ready13915712955740078283 h) ?_
  refine add (fun h => ready13915715137583726795 h) ?_
  refine add (fun h => ready13915741525862793419 h) ?_
  refine add (fun h => ready13915741542639747275 h) ?_
  refine add (fun h => ready13915741543159840971 h) ?_
  refine add (fun h => ready14059829243294015691 h) ?_
  refine add (fun h => ready14059830325609259211 h) ?_
  refine add (fun h => ready14059846698041106635 h) ?_
  exact empty
end C24Bank.F062
