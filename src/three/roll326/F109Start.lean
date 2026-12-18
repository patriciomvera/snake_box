import Extra452
import Far0190
import Far0204
import Far0211
import Far0212
import Far0218
import Far0228
import Far0233
import Far0230
namespace C24Bank.F109
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def root : State × Nat := (⟨25,12970155219839090688,1308672139,5⟩,12826040031226363904)
def values : List Nat := [129246975218466955, 129248023190487179, 129248074730094731, 129265477937578123, 129265529477185675, 1210129388506497163, 1246158185525461131, 1264137468382331019, 1264172584034943115, 1279935182730739851, 1281624032591003787, 1281905507567714443, 1282151798172336267, 1282165181290430603, 1282169390358380683, 1282176124867100811, 1282178186451402891, 1282182584497913995, 1282184783521169547, 1282186707666518155, 1282186965364555915, 2435089984430063755, 9267043970543829131, 9267051667125223563, 9267059363706617995, 9267069121872314507, 9334593635627352203, 9334595834650607755, 9339390529981431947, 9339407984728522891, 10419709151502450827, 10476285621820244107, 10487507306213851275, 10487544346011811979, 10487796615210909835, 10492300146118803595, 10492311965868802187, 10502744269632094347]
theorem ready129246975218466955 : Closed 129246975218466955 := by
  intro r x y z mark
  exact kai43 mark
theorem ready129248023190487179 : Closed 129248023190487179 := by
  intro r x y z mark
  exact kai48 mark
theorem ready129248074730094731 : Closed 129248074730094731 := by
  intro r x y z mark
  exact kai50 mark
theorem ready129265477937578123 : Closed 129265477937578123 := by
  intro r x y z mark
  exact kai52 mark
theorem ready129265529477185675 : Closed 129265529477185675 := by
  intro r x y z mark
  exact kai53 mark
theorem ready1210129388506497163 : Closed 1210129388506497163 := by
  intro r x y z mark
  exact C24Far.donor190 mark
theorem ready1246158185525461131 : Closed 1246158185525461131 := by
  intro r x y z mark
  exact kai197 mark
theorem ready1264137468382331019 : Closed 1264137468382331019 := by
  intro r x y z mark
  exact kai201 mark
theorem ready1264172584034943115 : Closed 1264172584034943115 := by
  intro r x y z mark
  exact C24Far.donor204 mark
theorem ready1279935182730739851 : Closed 1279935182730739851 := by
  intro r x y z mark
  exact C24Far.donor211 mark
theorem ready1281624032591003787 : Closed 1281624032591003787 := by
  intro r x y z mark
  have a : Bank [241695954842177739] := add (fun t => kai74 t) empty
  have b := transport (images:=[(1281624032591003787,241695954842177739,54,[(0, 2), (1, 2), (2, 4)])]) a (by decide +kernel)
  exact b 1281624032591003787 (by decide +kernel) mark
theorem ready1281905507567714443 : Closed 1281905507567714443 := by
  intro r x y z mark
  exact C24Far.donor212 mark
theorem ready1282151798172336267 : Closed 1282151798172336267 := by
  intro r x y z mark
  exact C24Far.donor218 mark
theorem ready1282165181290430603 : Closed 1282165181290430603 := by
  intro r x y z mark
  exact kai221 mark
theorem ready1282169390358380683 : Closed 1282169390358380683 := by
  intro r x y z mark
  exact kai225 mark
theorem ready1282176124867100811 : Closed 1282176124867100811 := by
  intro r x y z mark
  exact C24Far.donor228 mark
theorem ready1282178186451402891 : Closed 1282178186451402891 := by
  intro r x y z mark
  have a : Bank [277715955768119499] := add (fun t => kai123 t) empty
  have b := transport (images:=[(1282178186451402891,277715955768119499,42,[(0, 2), (1, 2), (2, 4)])]) a (by decide +kernel)
  exact b 1282178186451402891 (by decide +kernel) mark
theorem ready1282182584497913995 : Closed 1282182584497913995 := by
  intro r x y z mark
  exact kai231 mark
theorem ready1282184783521169547 : Closed 1282184783521169547 := by
  intro r x y z mark
  exact kai232 mark
theorem ready1282186707666518155 : Closed 1282186707666518155 := by
  intro r x y z mark
  have a : Bank [273221152233771211] := add (fun t => kai115 t) empty
  have b := transport (images:=[(1282186707666518155,273221152233771211,54,[(1, 2)])]) a (by decide +kernel)
  exact b 1282186707666518155 (by decide +kernel) mark
theorem ready1282186965364555915 : Closed 1282186965364555915 := by
  intro r x y z mark
  exact C24Far.donor233 mark
theorem ready2435089984430063755 : Closed 2435089984430063755 := by
  intro r x y z mark
  exact kai273 mark
theorem ready9267043970543829131 : Closed 9267043970543829131 := by
  intro r x y z mark
  exact C24Far.donor599 mark
theorem ready9267051667125223563 : Closed 9267051667125223563 := by
  intro r x y z mark
  exact C24Far.donor605 mark
theorem ready9267059363706617995 : Closed 9267059363706617995 := by
  intro r x y z mark
  exact C24Far.donor607 mark
theorem ready9267069121872314507 : Closed 9267069121872314507 := by
  intro r x y z mark
  exact C24Far.donor609 mark
theorem ready9334593635627352203 : Closed 9334593635627352203 := by
  intro r x y z mark
  have a : Bank [1282165180216689803] := add (fun t => kai220 t) empty
  have b := transport (images:=[(9334593635627352203,1282165180216689803,20,[(1, 3)])]) a (by decide +kernel)
  exact b 9334593635627352203 (by decide +kernel) mark
theorem ready9334595834650607755 : Closed 9334595834650607755 := by
  intro r x y z mark
  have a : Bank [5857822401625113739] := add (fun t => C24Far.donor463 t) empty
  have b := transport (images:=[(9334595834650607755,5857822401625113739,43,[(0, 3), (1, 3), (2, 3)])]) a (by decide +kernel)
  exact b 9334595834650607755 (by decide +kernel) mark
theorem ready9339390529981431947 : Closed 9339390529981431947 := by
  intro r x y z mark
  exact C24Far.donor678 mark
theorem ready9339407984728522891 : Closed 9339407984728522891 := by
  intro r x y z mark
  exact C24Far.donor680 mark
theorem ready10419709151502450827 : Closed 10419709151502450827 := by
  intro r x y z mark
  exact C24Far.donor905 mark
theorem ready10476285621820244107 : Closed 10476285621820244107 := by
  intro r x y z mark
  have a : Bank [6415494701234032779] := add (fun t => C24Far.donor526 t) empty
  have b := transport (images:=[(10476285621820244107,6415494701234032779,51,[(0, 4), (1, 2), (2, 3), (3, 4)])]) a (by decide +kernel)
  exact b 10476285621820244107 (by decide +kernel) mark
theorem ready10487507306213851275 : Closed 10487507306213851275 := by
  intro r x y z mark
  have a : Bank [9334595833842421899] := add (fun t => C24Far.donor652 t) empty
  have b := transport (images:=[(10487507306213851275,9334595833842421899,63,[(0, 3), (1, 2)])]) a (by decide +kernel)
  exact b 10487507306213851275 (by decide +kernel) mark
theorem ready10487544346011811979 : Closed 10487544346011811979 := by
  intro r x y z mark
  have a : Bank [9334595833277239435] := add (fun t => C24Far.donor651 t) empty
  have b := transport (images:=[(10487544346011811979,9334595833277239435,63,[(0, 3), (1, 2)])]) a (by decide +kernel)
  exact b 10487544346011811979 (by decide +kernel) mark
theorem ready10487796615210909835 : Closed 10487796615210909835 := by
  intro r x y z mark
  have a : Bank [1282182583424173195] := add (fun t => C24Far.donor230 t) empty
  have b := transport (images:=[(10487796615210909835,1282182583424173195,20,[(1, 3)])]) a (by decide +kernel)
  exact b 10487796615210909835 (by decide +kernel) mark
theorem ready10492300146118803595 : Closed 10492300146118803595 := by
  intro r x y z mark
  exact C24Far.donor944 mark
theorem ready10492311965868802187 : Closed 10492311965868802187 := by
  intro r x y z mark
  exact C24Far.donor946 mark
theorem ready10502744269632094347 : Closed 10502744269632094347 := by
  intro r x y z mark
  exact C24Far.donor952 mark
theorem haveAll : Bank values := by
  unfold values
  refine add (fun h => ready129246975218466955 h) ?_
  refine add (fun h => ready129248023190487179 h) ?_
  refine add (fun h => ready129248074730094731 h) ?_
  refine add (fun h => ready129265477937578123 h) ?_
  refine add (fun h => ready129265529477185675 h) ?_
  refine add (fun h => ready1210129388506497163 h) ?_
  refine add (fun h => ready1246158185525461131 h) ?_
  refine add (fun h => ready1264137468382331019 h) ?_
  refine add (fun h => ready1264172584034943115 h) ?_
  refine add (fun h => ready1279935182730739851 h) ?_
  refine add (fun h => ready1281624032591003787 h) ?_
  refine add (fun h => ready1281905507567714443 h) ?_
  refine add (fun h => ready1282151798172336267 h) ?_
  refine add (fun h => ready1282165181290430603 h) ?_
  refine add (fun h => ready1282169390358380683 h) ?_
  refine add (fun h => ready1282176124867100811 h) ?_
  refine add (fun h => ready1282178186451402891 h) ?_
  refine add (fun h => ready1282182584497913995 h) ?_
  refine add (fun h => ready1282184783521169547 h) ?_
  refine add (fun h => ready1282186707666518155 h) ?_
  refine add (fun h => ready1282186965364555915 h) ?_
  refine add (fun h => ready2435089984430063755 h) ?_
  refine add (fun h => ready9267043970543829131 h) ?_
  refine add (fun h => ready9267051667125223563 h) ?_
  refine add (fun h => ready9267059363706617995 h) ?_
  refine add (fun h => ready9267069121872314507 h) ?_
  refine add (fun h => ready9334593635627352203 h) ?_
  refine add (fun h => ready9334595834650607755 h) ?_
  refine add (fun h => ready9339390529981431947 h) ?_
  refine add (fun h => ready9339407984728522891 h) ?_
  refine add (fun h => ready10419709151502450827 h) ?_
  refine add (fun h => ready10476285621820244107 h) ?_
  refine add (fun h => ready10487507306213851275 h) ?_
  refine add (fun h => ready10487544346011811979 h) ?_
  refine add (fun h => ready10487796615210909835 h) ?_
  refine add (fun h => ready10492300146118803595 h) ?_
  refine add (fun h => ready10492311965868802187 h) ?_
  refine add (fun h => ready10502744269632094347 h) ?_
  exact empty
end C24Bank.F109
