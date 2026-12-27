import Extra452
import Far0055
import Far0325
import Far0428
import Far0429
import Far0432
namespace C24Bank.F050
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨25,12970295682449547264,1308639435,5⟩,12826180493836820480)
def values : List Nat := [129387437828882635, 1282186707666485451, 1282325246131585227, 9279556189529587915, 9279558388552843467, 9304055524799561931, 9334736297261023435, 9338958421911683275, 9339390529981399243, 9339407984728490187, 9339492784562782411, 9423673576091828427, 9483495821915742411, 9483636421965144267, 10420374218598269131, 10456976960686932171, 10485959056402956491, 10487544346011779275, 10487645690060095691, 10487647768824266955, 10487647889083351243, 10487939276844581067, 10488208640013517003, 10488210839036772555, 10491879857799053515, 10492311965868769483, 10492414220450152651, 10503701875540377803, 10503971238709313739, 10503973437732569291, 10605022971014693067, 10620785569710489803]
theorem ready129387437828882635 : Closed 129387437828882635 := by
  intro r x y z mark
  exact kai56 mark
theorem ready1282186707666485451 : Closed 1282186707666485451 := by
  intro r x y z mark
  have a : Bank [129387439134625995] := add (fun t => kai57 t) empty
  have b := transport (images:=[(1282186707666485451,129387439134625995,54,[(1, 2)])]) a (by decide +kernel)
  exact b 1282186707666485451 (by decide +kernel) mark
theorem ready1282325246131585227 : Closed 1282325246131585227 := by
  intro r x y z mark
  have a : Bank [129387437020696779] := add (fun t => C24Far.donor55 t) empty
  have b := transport (images:=[(1282325246131585227,129387437020696779,54,[(1, 2)])]) a (by decide +kernel)
  exact b 1282325246131585227 (by decide +kernel) mark
theorem ready9279556189529587915 : Closed 9279556189529587915 := by
  intro r x y z mark
  exact C24Far.donor627 mark
theorem ready9279558388552843467 : Closed 9279558388552843467 := by
  intro r x y z mark
  exact C24Far.donor628 mark
theorem ready9304055524799561931 : Closed 9304055524799561931 := by
  intro r x y z mark
  exact C24Far.donor634 mark
theorem ready9334736297261023435 : Closed 9334736297261023435 := by
  intro r x y z mark
  have a : Bank [6362225559773168779] := add (fun t => C24Far.donor517 t) empty
  have b := transport (images:=[(9334736297261023435,6362225559773168779,20,[(1, 3)])]) a (by decide +kernel)
  exact b 9334736297261023435 (by decide +kernel) mark
theorem ready9338958421911683275 : Closed 9338958421911683275 := by
  intro r x y z mark
  exact C24Far.donor676 mark
theorem ready9339390529981399243 : Closed 9339390529981399243 := by
  intro r x y z mark
  exact C24Far.donor677 mark
theorem ready9339407984728490187 : Closed 9339407984728490187 := by
  intro r x y z mark
  exact C24Far.donor679 mark
theorem ready9339492784562782411 : Closed 9339492784562782411 := by
  intro r x y z mark
  exact C24Far.donor690 mark
theorem ready9423673576091828427 : Closed 9423673576091828427 := by
  intro r x y z mark
  exact C24Far.donor728 mark
theorem ready9483495821915742411 : Closed 9483495821915742411 := by
  intro r x y z mark
  exact C24Far.donor778 mark
theorem ready9483636421965144267 : Closed 9483636421965144267 := by
  intro r x y z mark
  exact C24Far.donor794 mark
theorem ready10420374218598269131 : Closed 10420374218598269131 := by
  intro r x y z mark
  have a : Bank [9846340293662655627] := add (fun t => C24Far.donor859 t) empty
  have b := transport (images:=[(10420374218598269131,9846340293662655627,48,[(0, 4), (1, 4)])]) a (by decide +kernel)
  exact b 10420374218598269131 (by decide +kernel) mark
theorem ready10456976960686932171 : Closed 10456976960686932171 := by
  intro r x y z mark
  have a : Bank [9918346330924958859] := add (fun t => C24Far.donor892 t) empty
  have b := transport (images:=[(10456976960686932171,9918346330924958859,38,[(0, 1), (2, 4)])]) a (by decide +kernel)
  exact b 10456976960686932171 (by decide +kernel) mark
theorem ready10485959056402956491 : Closed 10485959056402956491 := by
  intro r x y z mark
  have a : Bank [4711660643231781003] := add (fun t => C24Far.donor325 t) empty
  have b := transport (images:=[(10485959056402956491,4711660643231781003,62,[(0, 3), (1, 4)])]) a (by decide +kernel)
  exact b 10485959056402956491 (by decide +kernel) mark
theorem ready10487544346011779275 : Closed 10487544346011779275 := by
  intro r x y z mark
  have a : Bank [9478429546376384651] := add (fun t => C24Far.donor754 t) empty
  have b := transport (images:=[(10487544346011779275,9478429546376384651,63,[(0, 3), (1, 2)])]) a (by decide +kernel)
  exact b 10487544346011779275 (by decide +kernel) mark
theorem ready10487645690060095691 : Closed 10487645690060095691 := by
  intro r x y z mark
  have a : Bank [5307575105605645451] := add (fun t => C24Far.donor428 t) empty
  have b := transport (images:=[(10487645690060095691,5307575105605645451,56,[(0, 1), (1, 2), (2, 4)])]) a (by decide +kernel)
  exact b 10487645690060095691 (by decide +kernel) mark
theorem ready10487647768824266955 : Closed 10487647768824266955 := by
  intro r x y z mark
  exact C24Far.donor934 mark
theorem ready10487647889083351243 : Closed 10487647889083351243 := by
  intro r x y z mark
  exact C24Far.donor935 mark
theorem ready10487939276844581067 : Closed 10487939276844581067 := by
  intro r x y z mark
  have a : Bank [6362242962980652171] := add (fun t => C24Far.donor519 t) empty
  have b := transport (images:=[(10487939276844581067,6362242962980652171,20,[(1, 3)])]) a (by decide +kernel)
  exact b 10487939276844581067 (by decide +kernel) mark
theorem ready10488208640013517003 : Closed 10488208640013517003 := by
  intro r x y z mark
  have a : Bank [5307575106142512267] := add (fun t => C24Far.donor429 t) empty
  have b := transport (images:=[(10488208640013517003,5307575106142512267,56,[(0, 1), (1, 2), (2, 4)])]) a (by decide +kernel)
  exact b 10488208640013517003 (by decide +kernel) mark
theorem ready10488210839036772555 : Closed 10488210839036772555 := by
  intro r x y z mark
  exact C24Far.donor940 mark
theorem ready10491879857799053515 : Closed 10491879857799053515 := by
  intro r x y z mark
  exact C24Far.donor943 mark
theorem ready10492311965868769483 : Closed 10492311965868769483 := by
  intro r x y z mark
  exact C24Far.donor945 mark
theorem ready10492414220450152651 : Closed 10492414220450152651 := by
  intro r x y z mark
  have a : Bank [9846340293427774603] := add (fun t => C24Far.donor858 t) empty
  have b := transport (images:=[(10492414220450152651,9846340293427774603,48,[(0, 4), (1, 4)])]) a (by decide +kernel)
  exact b 10492414220450152651 (by decide +kernel) mark
theorem ready10503701875540377803 : Closed 10503701875540377803 := by
  intro r x y z mark
  have a : Bank [6362208878120191115] := add (fun t => C24Far.donor514 t) empty
  have b := transport (images:=[(10503701875540377803,6362208878120191115,20,[(1, 3)])]) a (by decide +kernel)
  exact b 10503701875540377803 (by decide +kernel) mark
theorem ready10503971238709313739 : Closed 10503971238709313739 := by
  intro r x y z mark
  have a : Bank [5307575108289987723] := add (fun t => C24Far.donor432 t) empty
  have b := transport (images:=[(10503971238709313739,5307575108289987723,56,[(0, 1), (1, 2), (2, 4)])]) a (by decide +kernel)
  exact b 10503971238709313739 (by decide +kernel) mark
theorem ready10503973437732569291 : Closed 10503973437732569291 := by
  intro r x y z mark
  exact C24Far.donor954 mark
theorem ready10605022971014693067 : Closed 10605022971014693067 := by
  intro r x y z mark
  exact C24Far.donor967 mark
theorem ready10620785569710489803 : Closed 10620785569710489803 := by
  intro r x y z mark
  exact C24Far.donor971 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready129387437828882635 h) ?_
  refine add (fun h => ready1282186707666485451 h) ?_
  refine add (fun h => ready1282325246131585227 h) ?_
  refine add (fun h => ready9279556189529587915 h) ?_
  refine add (fun h => ready9279558388552843467 h) ?_
  refine add (fun h => ready9304055524799561931 h) ?_
  refine add (fun h => ready9334736297261023435 h) ?_
  refine add (fun h => ready9338958421911683275 h) ?_
  refine add (fun h => ready9339390529981399243 h) ?_
  refine add (fun h => ready9339407984728490187 h) ?_
  refine add (fun h => ready9339492784562782411 h) ?_
  refine add (fun h => ready9423673576091828427 h) ?_
  refine add (fun h => ready9483495821915742411 h) ?_
  refine add (fun h => ready9483636421965144267 h) ?_
  refine add (fun h => ready10420374218598269131 h) ?_
  refine add (fun h => ready10456976960686932171 h) ?_
  refine add (fun h => ready10485959056402956491 h) ?_
  refine add (fun h => ready10487544346011779275 h) ?_
  refine add (fun h => ready10487645690060095691 h) ?_
  refine add (fun h => ready10487647768824266955 h) ?_
  refine add (fun h => ready10487647889083351243 h) ?_
  refine add (fun h => ready10487939276844581067 h) ?_
  refine add (fun h => ready10488208640013517003 h) ?_
  refine add (fun h => ready10488210839036772555 h) ?_
  refine add (fun h => ready10491879857799053515 h) ?_
  refine add (fun h => ready10492311965868769483 h) ?_
  refine add (fun h => ready10492414220450152651 h) ?_
  refine add (fun h => ready10503701875540377803 h) ?_
  refine add (fun h => ready10503971238709313739 h) ?_
  refine add (fun h => ready10503973437732569291 h) ?_
  refine add (fun h => ready10605022971014693067 h) ?_
  refine add (fun h => ready10620785569710489803 h) ?_
  exact empty
end C24Bank.F050
