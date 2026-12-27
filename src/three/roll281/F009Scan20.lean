import F009Start
namespace C24Bank.F009
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨40,11744158782490411008,288235874062192843,6⟩,11744156583467155456)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨34,11744158782490411008,288234791730434251,6⟩,11744158782490411008)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
end C24Bank.F009
