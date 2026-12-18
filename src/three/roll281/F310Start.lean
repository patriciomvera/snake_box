import Extra452
import Far0236
import Far0238
namespace C24Bank.F310
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨38,233953208378332160,13835128701051764875,6⟩,233953122478986240)
def values : List Nat := [13910321209239966859, 13917050220401955979, 13917613170353280139, 13920146445095437451, 14061727258917508235]
theorem ready13910321209239966859 : Closed 13910321209239966859 := by
  intro r x y z mark
  have a : Bank [10492343989147050123] := add (fun t => C24Far.donor947 t) empty
  have b := transport (images:=[(13910321209239966859,10492343989147050123,43,[(0, 1), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 13910321209239966859 (by decide +kernel) mark
theorem ready13917050220401955979 : Closed 13917050220401955979 := by
  intro r x y z mark
  exact C24Far.donor1119 mark
theorem ready13917613170353280139 : Closed 13917613170353280139 := by
  intro r x y z mark
  have a : Bank [1750522859696997515] := add (fun t => C24Far.donor236 t) empty
  have b := transport (images:=[(13917613170353280139,1750522859696997515,34,[(0, 4), (1, 3), (2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 13917613170353280139 (by decide +kernel) mark
theorem ready13920146445095437451 : Closed 13920146445095437451 := by
  intro r x y z mark
  exact C24Far.donor1122 mark
theorem ready14061727258917508235 : Closed 14061727258917508235 := by
  intro r x y z mark
  have a : Bank [1750556944557458571] := add (fun t => C24Far.donor238 t) empty
  have b := transport (images:=[(14061727258917508235,1750556944557458571,34,[(0, 4), (1, 3), (2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14061727258917508235 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready13910321209239966859 h) ?_
  refine add (fun h => ready13917050220401955979 h) ?_
  refine add (fun h => ready13917613170353280139 h) ?_
  refine add (fun h => ready13920146445095437451 h) ?_
  refine add (fun h => ready14061727258917508235 h) ?_
  exact empty
end C24Bank.F310
