import F170Start
namespace C24Bank.F170
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨36,15295452782242563072,153685544012914827,6⟩,15295434915178611712)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
end C24Bank.F170
