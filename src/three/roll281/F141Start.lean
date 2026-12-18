import Extra452
namespace C24Bank.F141
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨22,12681942435503539200,1346416779,5⟩,12663928036993795072)
def values : List Nat := [659015866404614283, 695044663421481099, 2964858875616211083, 9414009143964250251, 9414016840545644683, 9486063439467295883, 9486072235560317067, 9486074434550018187, 9810888861126275211, 9846354708191817867, 9846917520706285707, 9882381306189623435, 9918339734462313611, 9918407904183234699, 9918409003694863499, 9918409965769633931, 9918416700108485771, 9918416700142039179, 12116168920386547851, 12116731732901015691, 12188153946657043595, 12188222116377964683, 12188223215889593483, 12188224177964363915, 12188230912303215755, 12188230912336769163]
theorem ready659015866404614283 : Closed 659015866404614283 := by
  intro r x y z mark
  exact kai159 mark
theorem ready695044663421481099 : Closed 695044663421481099 := by
  intro r x y z mark
  exact kai172 mark
theorem ready2964858875616211083 : Closed 2964858875616211083 := by
  intro r x y z mark
  exact kai291 mark
theorem ready9414009143964250251 : Closed 9414009143964250251 := by
  intro r x y z mark
  exact C24Far.donor724 mark
theorem ready9414016840545644683 : Closed 9414016840545644683 := by
  intro r x y z mark
  have a : Bank [9414009142891557003] := add (fun t => C24Far.donor723 t) empty
  have b := transport (images:=[(9414016840545644683,9414009142891557003,63,[(0, 3), (2, 4)])]) a (by decide +kernel)
  exact b 9414016840545644683 (by decide +kernel) mark
theorem ready9486063439467295883 : Closed 9486063439467295883 := by
  intro r x y z mark
  exact C24Far.donor805 mark
theorem ready9486072235560317067 : Closed 9486072235560317067 := by
  intro r x y z mark
  exact C24Far.donor807 mark
theorem ready9486074434550018187 : Closed 9486074434550018187 := by
  intro r x y z mark
  have a : Bank [9412883243051823243] := add (fun t => C24Direct.donor719 t) empty
  have b := transport (images:=[(9486074434550018187,9412883243051823243,63,[(0, 3), (2, 4)])]) a (by decide +kernel)
  exact b 9486074434550018187 (by decide +kernel) mark
theorem ready9810888861126275211 : Closed 9810888861126275211 := by
  intro r x y z mark
  exact C24Far.donor835 mark
theorem ready9846354708191817867 : Closed 9846354708191817867 := by
  intro r x y z mark
  exact C24Far.donor861 mark
theorem ready9846917520706285707 : Closed 9846917520706285707 := by
  intro r x y z mark
  exact C24Far.donor867 mark
theorem ready9882381306189623435 : Closed 9882381306189623435 := by
  intro r x y z mark
  have a : Bank [9484919896842474635] := add (fun t => C24Far.donor800 t) empty
  have b := transport (images:=[(9882381306189623435,9484919896842474635,38,[(0, 5), (1, 4), (2, 5), (3, 4)])]) a (by decide +kernel)
  exact b 9882381306189623435 (by decide +kernel) mark
theorem ready9918339734462313611 : Closed 9918339734462313611 := by
  intro r x y z mark
  exact C24Far.donor891 mark
theorem ready9918407904183234699 : Closed 9918407904183234699 := by
  intro r x y z mark
  exact C24Far.donor895 mark
theorem ready9918409003694863499 : Closed 9918409003694863499 := by
  intro r x y z mark
  exact C24Far.donor897 mark
theorem ready9918409965769633931 : Closed 9918409965769633931 := by
  intro r x y z mark
  exact C24Far.donor898 mark
theorem ready9918416700108485771 : Closed 9918416700108485771 := by
  intro r x y z mark
  have a : Bank [191692654446424203] := add (fun t => kai60 t) empty
  have b := transport (images:=[(9918416700108485771,191692654446424203,51,[(0, 3), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 9918416700108485771 (by decide +kernel) mark
theorem ready9918416700142039179 : Closed 9918416700142039179 := by
  intro r x y z mark
  have a : Bank [4803097197897101451] := add (fun t => kai337 t) empty
  have b := transport (images:=[(9918416700142039179,4803097197897101451,51,[(0, 3), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 9918416700142039179 (by decide +kernel) mark
theorem ready12116168920386547851 : Closed 12116168920386547851 := by
  intro r x y z mark
  have a : Bank [9846354707119124619] := add (fun t => C24Far.donor860 t) empty
  have b := transport (images:=[(12116168920386547851,9846354707119124619,41,[])]) a (by decide +kernel)
  exact b 12116168920386547851 (by decide +kernel) mark
theorem ready12116731732901015691 : Closed 12116731732901015691 := by
  intro r x y z mark
  exact C24Far.donor1068 mark
theorem ready12188153946657043595 : Closed 12188153946657043595 := by
  intro r x y z mark
  have a : Bank [9918339733389620363] := add (fun t => C24Far.donor890 t) empty
  have b := transport (images:=[(12188153946657043595,9918339733389620363,10,[(0, 5), (2, 4)])]) a (by decide +kernel)
  exact b 12188153946657043595 (by decide +kernel) mark
theorem ready12188222116377964683 : Closed 12188222116377964683 := by
  intro r x y z mark
  have a : Bank [11027950394691323019] := add (fun t => C24Far.donor987 t) empty
  have b := transport (images:=[(12188222116377964683,11027950394691323019,21,[(1, 4), (2, 3), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 12188222116377964683 (by decide +kernel) mark
theorem ready12188223215889593483 : Closed 12188223215889593483 := by
  intro r x y z mark
  exact C24Far.donor1073 mark
theorem ready12188224177964363915 : Closed 12188224177964363915 := by
  intro r x y z mark
  exact C24Far.donor1074 mark
theorem ready12188230912303215755 : Closed 12188230912303215755 := by
  intro r x y z mark
  have a : Bank [191692654446432395] := add (fun t => kai61 t) empty
  have b := transport (images:=[(12188230912303215755,191692654446432395,51,[(0, 3), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 12188230912303215755 (by decide +kernel) mark
theorem ready12188230912336769163 : Closed 12188230912336769163 := by
  intro r x y z mark
  have a : Bank [4803097197897109643] := add (fun t => kai338 t) empty
  have b := transport (images:=[(12188230912336769163,4803097197897109643,51,[(0, 3), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 12188230912336769163 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready659015866404614283 h) ?_
  refine add (fun h => ready695044663421481099 h) ?_
  refine add (fun h => ready2964858875616211083 h) ?_
  refine add (fun h => ready9414009143964250251 h) ?_
  refine add (fun h => ready9414016840545644683 h) ?_
  refine add (fun h => ready9486063439467295883 h) ?_
  refine add (fun h => ready9486072235560317067 h) ?_
  refine add (fun h => ready9486074434550018187 h) ?_
  refine add (fun h => ready9810888861126275211 h) ?_
  refine add (fun h => ready9846354708191817867 h) ?_
  refine add (fun h => ready9846917520706285707 h) ?_
  refine add (fun h => ready9882381306189623435 h) ?_
  refine add (fun h => ready9918339734462313611 h) ?_
  refine add (fun h => ready9918407904183234699 h) ?_
  refine add (fun h => ready9918409003694863499 h) ?_
  refine add (fun h => ready9918409965769633931 h) ?_
  refine add (fun h => ready9918416700108485771 h) ?_
  refine add (fun h => ready9918416700142039179 h) ?_
  refine add (fun h => ready12116168920386547851 h) ?_
  refine add (fun h => ready12116731732901015691 h) ?_
  refine add (fun h => ready12188153946657043595 h) ?_
  refine add (fun h => ready12188222116377964683 h) ?_
  refine add (fun h => ready12188223215889593483 h) ?_
  refine add (fun h => ready12188224177964363915 h) ?_
  refine add (fun h => ready12188230912303215755 h) ?_
  refine add (fun h => ready12188230912336769163 h) ?_
  exact empty
end C24Bank.F141
