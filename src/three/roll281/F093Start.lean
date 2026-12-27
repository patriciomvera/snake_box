import Extra452
namespace C24Bank.F093
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨50,18157171692918538240,1125899974263947,6⟩,18136624002438791168)
def values : List Nat := [9846587683790701707, 9846621768651162763, 9846869141587543179, 9846903226448004235, 9918064873128117387, 9918346330924958859, 11034957580181226635, 11035520530668373131, 11052971961510839435, 11053534911997985931, 11070986377198093451, 11071549190248383627, 14422526225557013643, 14440259149089784971, 15097230832616916107, 15099482615250732171, 15574586004570686603, 15575148955057833099, 15575430412854674571, 15637662787901375627, 15637670484482770059, 15637951942279611531, 15639914570535191691]
theorem ready9846587683790701707 : Closed 9846587683790701707 := by
  intro r x y z mark
  exact C24Far.donor862 mark
theorem ready9846621768651162763 : Closed 9846621768651162763 := by
  intro r x y z mark
  exact C24Far.donor863 mark
theorem ready9846869141587543179 : Closed 9846869141587543179 := by
  intro r x y z mark
  have a : Bank [9825224242406408331] := add (fun t => C24Far.donor841 t) empty
  have b := transport (images:=[(9846869141587543179,9825224242406408331,37,[(0, 1), (1, 3)])]) a (by decide +kernel)
  exact b 9846869141587543179 (by decide +kernel) mark
theorem ready9846903226448004235 : Closed 9846903226448004235 := by
  intro r x y z mark
  have a : Bank [9622563289903972491] := add (fun t => C24Far.donor813 t) empty
  have b := transport (images:=[(9846903226448004235,9622563289903972491,41,[(0, 1), (1, 3), (2, 3)])]) a (by decide +kernel)
  exact b 9846903226448004235 (by decide +kernel) mark
theorem ready9918064873128117387 : Closed 9918064873128117387 := by
  intro r x y z mark
  have a : Bank [9338958421911683275] := add (fun t => C24Far.donor676 t) empty
  have b := transport (images:=[(9918064873128117387,9338958421911683275,49,[(0, 4), (1, 4), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 9918064873128117387 (by decide +kernel) mark
theorem ready9918346330924958859 : Closed 9918346330924958859 := by
  intro r x y z mark
  exact C24Far.donor892 mark
theorem ready11034957580181226635 : Closed 11034957580181226635 := by
  intro r x y z mark
  have a : Bank [10564404931914412171] := add (fun t => C24Far.donor961 t) empty
  have b := transport (images:=[(11034957580181226635,10564404931914412171,63,[(0, 2), (1, 4), (2, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 11034957580181226635 (by decide +kernel) mark
theorem ready11035520530668373131 : Closed 11035520530668373131 := by
  intro r x y z mark
  exact C24Far.donor992 mark
theorem ready11052971961510839435 : Closed 11052971961510839435 := by
  intro r x y z mark
  have a : Bank [10564397235333017739] := add (fun t => C24Far.donor960 t) empty
  have b := transport (images:=[(11052971961510839435,10564397235333017739,63,[(0, 2), (1, 4), (2, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 11052971961510839435 (by decide +kernel) mark
theorem ready11053534911997985931 : Closed 11053534911997985931 := by
  intro r x y z mark
  exact C24Far.donor999 mark
theorem ready11070986377198093451 : Closed 11070986377198093451 := by
  intro r x y z mark
  have a : Bank [10631985454022694027] := add (fun t => C24Far.donor974 t) empty
  have b := transport (images:=[(11070986377198093451,10631985454022694027,12,[(0, 3), (1, 5), (3, 4)])]) a (by decide +kernel)
  exact b 11070986377198093451 (by decide +kernel) mark
theorem ready11071549190248383627 : Closed 11071549190248383627 := by
  intro r x y z mark
  have a : Bank [5957152283892679819] := add (fun t => kai486 t) empty
  have b := transport (images:=[(11071549190248383627,5957152283892679819,10,[(0, 1), (1, 2), (2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 11071549190248383627 (by decide +kernel) mark
theorem ready14422526225557013643 : Closed 14422526225557013643 := by
  intro r x y z mark
  have a : Bank [13953290139385254027] := add (fun t => C24Far.donor1178 t) empty
  have b := transport (images:=[(14422526225557013643,13953290139385254027,62,[(1, 2), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 14422526225557013643 (by decide +kernel) mark
theorem ready14440259149089784971 : Closed 14440259149089784971 := by
  intro r x y z mark
  exact C24Far.donor1256 mark
theorem ready15097230832616916107 : Closed 15097230832616916107 := by
  intro r x y z mark
  have a : Bank [6416270956426462347] := add (fun t => C24Far.donor531 t) empty
  have b := transport (images:=[(15097230832616916107,6416270956426462347,62,[(0, 3), (1, 3), (2, 3)])]) a (by decide +kernel)
  exact b 15097230832616916107 (by decide +kernel) mark
theorem ready15099482615250732171 : Closed 15099482615250732171 := by
  intro r x y z mark
  have a : Bank [10487228029040107659] := add (fun t => C24Far.donor916 t) empty
  have b := transport (images:=[(15099482615250732171,10487228029040107659,41,[(0, 1), (2, 3)])]) a (by decide +kernel)
  exact b 15099482615250732171 (by decide +kernel) mark
theorem ready15574586004570686603 : Closed 15574586004570686603 := by
  intro r x y z mark
  have a : Bank [4056379062864892043] := add (fun t => kai316 t) empty
  have b := transport (images:=[(15574586004570686603,4056379062864892043,48,[(2, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15574586004570686603 (by decide +kernel) mark
theorem ready15575148955057833099 : Closed 15575148955057833099 := by
  intro r x y z mark
  have a : Bank [15574335247301791883] := add (fun t => C24Far.donor1290 t) empty
  have b := transport (images:=[(15575148955057833099,15574335247301791883,22,[(0, 2), (1, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15575148955057833099 (by decide +kernel) mark
theorem ready15575430412854674571 : Closed 15575430412854674571 := by
  intro r x y z mark
  have a : Bank [10494880750103736459] := add (fun t => C24Far.donor951 t) empty
  have b := transport (images:=[(15575430412854674571,10494880750103736459,25,[(0, 1), (2, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 15575430412854674571 (by decide +kernel) mark
theorem ready15637662787901375627 : Closed 15637662787901375627 := by
  intro r x y z mark
  have a : Bank [6026957820715626699] := add (fun t => C24Far.donor498 t) empty
  have b := transport (images:=[(15637662787901375627,6026957820715626699,62,[(0, 2), (1, 2), (3, 4)])]) a (by decide +kernel)
  exact b 15637662787901375627 (by decide +kernel) mark
theorem ready15637670484482770059 : Closed 15637670484482770059 := by
  intro r x y z mark
  have a : Bank [15070887358780174539] := add (fun t => C24Far.donor1278 t) empty
  have b := transport (images:=[(15637670484482770059,15070887358780174539,56,[(0, 2), (3, 4)])]) a (by decide +kernel)
  exact b 15637670484482770059 (by decide +kernel) mark
theorem ready15637951942279611531 : Closed 15637951942279611531 := by
  intro r x y z mark
  have a : Bank [10487228030080041099] := add (fun t => C24Far.donor917 t) empty
  have b := transport (images:=[(15637951942279611531,10487228030080041099,41,[(0, 1), (2, 3)])]) a (by decide +kernel)
  exact b 15637951942279611531 (by decide +kernel) mark
theorem ready15639914570535191691 : Closed 15639914570535191691 := by
  intro r x y z mark
  have a : Bank [10487228030113587339] := add (fun t => C24Far.donor918 t) empty
  have b := transport (images:=[(15639914570535191691,10487228030113587339,41,[(0, 1), (2, 3)])]) a (by decide +kernel)
  exact b 15639914570535191691 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9846587683790701707 h) ?_
  refine add (fun h => ready9846621768651162763 h) ?_
  refine add (fun h => ready9846869141587543179 h) ?_
  refine add (fun h => ready9846903226448004235 h) ?_
  refine add (fun h => ready9918064873128117387 h) ?_
  refine add (fun h => ready9918346330924958859 h) ?_
  refine add (fun h => ready11034957580181226635 h) ?_
  refine add (fun h => ready11035520530668373131 h) ?_
  refine add (fun h => ready11052971961510839435 h) ?_
  refine add (fun h => ready11053534911997985931 h) ?_
  refine add (fun h => ready11070986377198093451 h) ?_
  refine add (fun h => ready11071549190248383627 h) ?_
  refine add (fun h => ready14422526225557013643 h) ?_
  refine add (fun h => ready14440259149089784971 h) ?_
  refine add (fun h => ready15097230832616916107 h) ?_
  refine add (fun h => ready15099482615250732171 h) ?_
  refine add (fun h => ready15574586004570686603 h) ?_
  refine add (fun h => ready15575148955057833099 h) ?_
  refine add (fun h => ready15575430412854674571 h) ?_
  refine add (fun h => ready15637662787901375627 h) ?_
  refine add (fun h => ready15637670484482770059 h) ?_
  refine add (fun h => ready15637951942279611531 h) ?_
  refine add (fun h => ready15639914570535191691 h) ?_
  exact empty
end C24Bank.F093
