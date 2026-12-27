import F044Start
namespace C24Bank.F044
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨45,10326084360327143424,9042522411122891,6⟩,10325923831629479936)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
end C24Bank.F044
