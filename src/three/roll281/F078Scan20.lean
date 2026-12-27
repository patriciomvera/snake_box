import F078Start
namespace C24Bank.F078
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨40,11744018317736673280,288235874062225547,6⟩,11744016118713417728)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨34,11744018317736673280,288234791730466955,6⟩,11744018042858766336)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
end C24Bank.F078
