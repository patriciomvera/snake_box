import F091Start
namespace C24Bank.F091
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨36,16755706615346233344,76842737445422219,6⟩,16755688610843328512)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨20,16755706615346233344,76842668726994059,6⟩,16755706615339941888)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨43,16788856959644205056,72069688749769867,6⟩,16212396207340781568)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
def v33 : State × Nat := (⟨45,16788856959644205056,72096077028836491,6⟩,14483013812991557632)
theorem scan33 : (Fast.scan 12 v33.1 v33.2).all values.contains = true := by decide +kernel
def v34 : State × Nat := (⟨45,16788865687017750528,72111470191625355,6⟩,14483022540365103104)
theorem scan34 : (Fast.scan 12 v34.1 v34.2).all values.contains = true := by decide +kernel
def v35 : State × Nat := (⟨36,16788865687017750528,72076354539013259,6⟩,16784361675073519616)
theorem scan35 : (Fast.scan 12 v35.1 v35.2).all values.contains = true := by decide +kernel
end C24Bank.F091
