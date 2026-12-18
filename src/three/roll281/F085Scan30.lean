import F085Start
namespace C24Bank.F085
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨34,9866859499265196032,1224984613651271819,6⟩,9865733324480446464)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
end C24Bank.F085
