import F119Start
namespace C24Bank.F119
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨45,12650063814394380288,4556445984014475,6⟩,10344218606157430784)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨40,12650063814394380288,4522361123553419,6⟩,12577999623286685696)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
end C24Bank.F119
