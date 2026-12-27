import Extra452
import Far0369
namespace C24Bank.F143
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨25,17221570859863639040,318812299,5⟩,17077455671653565440)
def values : List Nat := [5199207239688433803, 9810888860069310603, 9846354707134853259, 9846917519649321099, 12116168919329583243, 12116731731844051083, 14422570480450187403, 14422574603618791563]
theorem ready5199207239688433803 : Closed 5199207239688433803 := by
  intro r x y z mark
  exact C24Far.donor369 mark
theorem ready9810888860069310603 : Closed 9810888860069310603 := by
  intro r x y z mark
  exact C24Far.donor834 mark
theorem ready9846354707134853259 : Closed 9846354707134853259 := by
  intro r x y z mark
  have a : Bank [9810888861126275211] := add (fun t => C24Far.donor835 t) empty
  have b := transport (images:=[(9846354707134853259,9810888861126275211,41,[])]) a (by decide +kernel)
  exact b 9846354707134853259 (by decide +kernel) mark
theorem ready9846917519649321099 : Closed 9846917519649321099 := by
  intro r x y z mark
  exact C24Far.donor866 mark
theorem ready12116168919329583243 : Closed 12116168919329583243 := by
  intro r x y z mark
  have a : Bank [9810888860053581963] := add (fun t => C24Far.donor833 t) empty
  have b := transport (images:=[(12116168919329583243,9810888860053581963,41,[])]) a (by decide +kernel)
  exact b 12116168919329583243 (by decide +kernel) mark
theorem ready12116731731844051083 : Closed 12116731731844051083 := by
  intro r x y z mark
  have a : Bank [10492300146118803595] := add (fun t => C24Far.donor944 t) empty
  have b := transport (images:=[(12116731731844051083,10492300146118803595,37,[(0, 2), (1, 5), (2, 5), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 12116731731844051083 (by decide +kernel) mark
theorem ready14422570480450187403 : Closed 14422570480450187403 := by
  intro r x y z mark
  have a : Bank [10490060234593452171] := add (fun t => C24Far.donor941 t) empty
  have b := transport (images:=[(14422570480450187403,10490060234593452171,21,[(0, 2), (1, 5), (2, 5), (3, 5)])]) a (by decide +kernel)
  exact b 14422570480450187403 (by decide +kernel) mark
theorem ready14422574603618791563 : Closed 14422574603618791563 := by
  intro r x y z mark
  have a : Bank [9819847406138737803] := add (fun t => C24Far.donor839 t) empty
  have b := transport (images:=[(14422574603618791563,9819847406138737803,49,[(3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 14422574603618791563 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready5199207239688433803 h) ?_
  refine add (fun h => ready9810888860069310603 h) ?_
  refine add (fun h => ready9846354707134853259 h) ?_
  refine add (fun h => ready9846917519649321099 h) ?_
  refine add (fun h => ready12116168919329583243 h) ?_
  refine add (fun h => ready12116731731844051083 h) ?_
  refine add (fun h => ready14422570480450187403 h) ?_
  refine add (fun h => ready14422574603618791563 h) ?_
  exact empty
end C24Bank.F143
