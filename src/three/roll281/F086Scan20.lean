import F086Start
namespace C24Bank.F086
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨34,10272199477366620160,1157425465279959179,6⟩,10271069179413266432)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
end C24Bank.F086
