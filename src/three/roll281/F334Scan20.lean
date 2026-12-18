import F334Start
namespace C24Bank.F334
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨24,1238621220752068608,9803210491110391947,6⟩,1166563626412150784)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨10,1238621220752068608,9803210491093615755,6⟩,1238616822705557504)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
end C24Bank.F334
