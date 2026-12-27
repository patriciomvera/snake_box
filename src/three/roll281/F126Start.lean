import Extra452
import Far0350
namespace C24Bank.F126
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨59,233975473820139520,14411518808659378315,6⟩,87599689703358464)
def values : List Nat := [14417754363146846347, 14419161944071127179, 14419177337233916043, 14486714907689533579, 14486732362436624523, 14489781308180709515, 14493487761475027083, 14494336584853536907]
theorem ready14417754363146846347 : Closed 14417754363146846347 := by
  intro r x y z mark
  have a : Bank [11052971963658306699] := add (fun t => C24Far.donor998 t) empty
  have b := transport (images:=[(14417754363146846347,11052971963658306699,10,[(0, 5), (1, 4), (2, 3), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 14417754363146846347 (by decide +kernel) mark
theorem ready14419161944071127179 : Closed 14419161944071127179 := by
  intro r x y z mark
  have a : Bank [5885231852113129675] := add (fun t => C24Far.donor478 t) empty
  have b := transport (images:=[(14419161944071127179,5885231852113129675,36,[(1, 2), (2, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14419161944071127179 (by decide +kernel) mark
theorem ready14419177337233916043 : Closed 14419177337233916043 := by
  intro r x y z mark
  have a : Bank [5885234051136385227] := add (fun t => C24Far.donor481 t) empty
  have b := transport (images:=[(14419177337233916043,5885234051136385227,36,[(1, 2), (2, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14419177337233916043 (by decide +kernel) mark
theorem ready14486714907689533579 : Closed 14486714907689533579 := by
  intro r x y z mark
  have a : Bank [5849766007161516235] := add (fun t => C24Far.donor458 t) empty
  have b := transport (images:=[(14486714907689533579,5849766007161516235,36,[(1, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14486714907689533579 (by decide +kernel) mark
theorem ready14486732362436624523 : Closed 14486732362436624523 := by
  intro r x y z mark
  have a : Bank [5849768206184771787] := add (fun t => C24Far.donor461 t) empty
  have b := transport (images:=[(14486732362436624523,5849768206184771787,36,[(1, 3), (3, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14486732362436624523 (by decide +kernel) mark
theorem ready14489781308180709515 : Closed 14489781308180709515 := by
  intro r x y z mark
  have a : Bank [1831288774517372043] := add (fun t => kai256 t) empty
  have b := transport (images:=[(14489781308180709515,1831288774517372043,10,[(0, 5), (1, 4), (3, 4), (4, 5)])]) a (by decide +kernel)
  exact b 14489781308180709515 (by decide +kernel) mark
theorem ready14493487761475027083 : Closed 14493487761475027083 := by
  intro r x y z mark
  have a : Bank [4856723406034333899] := add (fun t => C24Far.donor350 t) empty
  have b := transport (images:=[(14493487761475027083,4856723406034333899,36,[(1, 5), (4, 5)])]) a (by decide +kernel)
  exact b 14493487761475027083 (by decide +kernel) mark
theorem ready14494336584853536907 : Closed 14494336584853536907 := by
  intro r x y z mark
  have a : Bank [11054707903225169035] := add (fun t => C24Far.donor1000 t) empty
  have b := transport (images:=[(14494336584853536907,11054707903225169035,10,[(0, 5), (1, 4), (3, 4)])]) a (by decide +kernel)
  exact b 14494336584853536907 (by decide +kernel) mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready14417754363146846347 h) ?_
  refine add (fun h => ready14419161944071127179 h) ?_
  refine add (fun h => ready14419177337233916043 h) ?_
  refine add (fun h => ready14486714907689533579 h) ?_
  refine add (fun h => ready14486732362436624523 h) ?_
  refine add (fun h => ready14489781308180709515 h) ?_
  refine add (fun h => ready14493487761475027083 h) ?_
  refine add (fun h => ready14494336584853536907 h) ?_
  exact empty
end C24Bank.F126
