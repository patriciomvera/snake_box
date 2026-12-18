import F268Start
namespace C24Bank.F268
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨57,58352679820197888,3602879704530452619,6⟩,57787530843521024)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨53,58352679820197888,3467771715709337739,6⟩,21760795406761984)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨45,58352679820197888,3458799700826685579,6⟩,58350343357988864)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨54,193425484269223936,5782621924177772683,6⟩,156270512461316096)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨46,193425484269223936,5764677894412468363,6⟩,193420811344805888)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨53,184207110062473216,1166432306123014283,6⟩,147615225649037312)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨54,184207110062473216,1175439505377755275,6⟩,147052138254565376)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨48,184207110062473216,1157706581844983947,6⟩,182518260202209280)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨36,184207110062473216,1157425175587750027,6⟩,184206697745612800)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨45,211403530175512576,1152974283799036043,6⟩,211401193713303552)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F268
