import Extra452
namespace C24Bank.F080
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨21,17289089669996478464,271634571,5⟩,17280082470741737472)
def values : List Nat := [9467707091833901195, 14078267210354446475, 14078293547093905547, 14079392835383382155, 14079427951035994251, 14438865191249957003, 14439428003764424843, 14510918387241373835, 14510920586264629387, 14511481199755841675, 14511481251295449227, 14511483398779097227]
theorem ready9467707091833901195 : Closed 9467707091833901195 := by
  intro r x y z mark
  exact C24Far.donor749 mark
theorem ready14078267210354446475 : Closed 14078267210354446475 := by
  intro r x y z mark
  have a : Bank [13928264962417935499] := add (fun t => C24Far.donor1127 t) empty
  have b := transport (images:=[(14078267210354446475,13928264962417935499,63,[(1, 3), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 14078267210354446475 (by decide +kernel) mark
theorem ready14078293547093905547 : Closed 14078293547093905547 := by
  intro r x y z mark
  have a : Bank [13920146443249950859] := add (fun t => C24Far.donor1121 t) empty
  have b := transport (images:=[(14078293547093905547,13920146443249950859,63,[(1, 3), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 14078293547093905547 (by decide +kernel) mark
theorem ready14079392835383382155 : Closed 14079392835383382155 := by
  intro r x y z mark
  have a : Bank [13937667985836634315] := add (fun t => C24Far.donor1140 t) empty
  have b := transport (images:=[(14079392835383382155,13937667985836634315,27,[(2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14079392835383382155 (by decide +kernel) mark
theorem ready14079427951035994251 : Closed 14079427951035994251 := by
  intro r x y z mark
  have a : Bank [13935416203202818251] := add (fun t => C24Far.donor1139 t) empty
  have b := transport (images:=[(14079427951035994251,13935416203202818251,27,[(2, 4), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14079427951035994251 (by decide +kernel) mark
theorem ready14438865191249957003 : Closed 14438865191249957003 := by
  intro r x y z mark
  have a : Bank [14025694749067096203] := add (fun t => C24Far.donor1201 t) empty
  have b := transport (images:=[(14438865191249957003,14025694749067096203,48,[(0, 3), (1, 3), (2, 5), (3, 5)])]) a (by decide +kernel)
  exact b 14438865191249957003 (by decide +kernel) mark
theorem ready14439428003764424843 : Closed 14439428003764424843 := by
  intro r x y z mark
  have a : Bank [9414009005517615243] := add (fun t => C24Far.donor722 t) empty
  have b := transport (images:=[(14439428003764424843,9414009005517615243,48,[(0, 3), (1, 3), (2, 5), (3, 5)])]) a (by decide +kernel)
  exact b 14439428003764424843 (by decide +kernel) mark
theorem ready14510918387241373835 : Closed 14510918387241373835 := by
  intro r x y z mark
  have a : Bank [14439427866309742731] := add (fun t => C24Far.donor1252 t) empty
  have b := transport (images:=[(14510918387241373835,14439427866309742731,18,[(0, 3), (1, 4), (2, 3), (4, 5)])]) a (by decide +kernel)
  exact b 14510918387241373835 (by decide +kernel) mark
theorem ready14510920586264629387 : Closed 14510920586264629387 := by
  intro r x y z mark
  have a : Bank [13935416203202818251] := add (fun t => C24Far.donor1139 t) empty
  have b := transport (images:=[(14510920586264629387,13935416203202818251,34,[(0, 3), (1, 4), (2, 4), (3, 4)])]) a (by decide +kernel)
  exact b 14510920586264629387 (by decide +kernel) mark
theorem ready14511481199755841675 : Closed 14511481199755841675 := by
  intro r x y z mark
  have a : Bank [9486072235560317067] := add (fun t => C24Far.donor807 t) empty
  have b := transport (images:=[(14511481199755841675,9486072235560317067,27,[(0, 2), (1, 2), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 14511481199755841675 (by decide +kernel) mark
theorem ready14511481251295449227 : Closed 14511481251295449227 := by
  intro r x y z mark
  have a : Bank [9486063439467295883] := add (fun t => C24Far.donor805 t) empty
  have b := transport (images:=[(14511481251295449227,9486063439467295883,27,[(0, 2), (1, 2), (2, 4), (4, 5)])]) a (by decide +kernel)
  exact b 14511481251295449227 (by decide +kernel) mark
theorem ready14511483398779097227 : Closed 14511483398779097227 := by
  intro r x y z mark
  have a : Bank [9377980345937604747] := add (fun t => C24Direct.donor704 t) empty
  have b := transport (images:=[(14511483398779097227,9377980345937604747,48,[(0, 3), (1, 3), (2, 5), (3, 5)])]) a (by decide +kernel)
  exact b 14511483398779097227 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready9467707091833901195 h) ?_
  refine add (fun h => ready14078267210354446475 h) ?_
  refine add (fun h => ready14078293547093905547 h) ?_
  refine add (fun h => ready14079392835383382155 h) ?_
  refine add (fun h => ready14079427951035994251 h) ?_
  refine add (fun h => ready14438865191249957003 h) ?_
  refine add (fun h => ready14439428003764424843 h) ?_
  refine add (fun h => ready14510918387241373835 h) ?_
  refine add (fun h => ready14510920586264629387 h) ?_
  refine add (fun h => ready14511481199755841675 h) ?_
  refine add (fun h => ready14511481251295449227 h) ?_
  refine add (fun h => ready14511483398779097227 h) ?_
  exact empty
end C24Bank.F080
