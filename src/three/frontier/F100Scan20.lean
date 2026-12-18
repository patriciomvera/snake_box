import F100Start
namespace C24Bank.F100
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨54,938190543148810240,2368893405875978379,6⟩,937064368364060672)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨51,938190543148810240,2353130807180181643,6⟩,360603890938544128)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨48,955923466681581568,2315694635277664395,6⟩,882739972736811008)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨51,955923466681581568,2317664960114638987,6⟩,378336814471315456)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨36,958456672752500736,2314850416505962635,6⟩,958438805688549376)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨40,999531128631328768,2305896887162552459,6⟩,927469136546889728)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨36,999531128631328768,2305895856370401419,6⟩,995027254126051328)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨40,999522401257783296,2305881493999763595,6⟩,927460409173344256)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨43,999522401257783296,2305889190581158027,6⟩,423057250907848704)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨36,999532228142956544,2305878401623310475,6⟩,995028353637679104)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F100
