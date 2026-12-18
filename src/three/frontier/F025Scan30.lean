import F025Start
namespace C24Bank.F025
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨36,11599733481435832320,360306730673915083,6⟩,11595229744369508352)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
end C24Bank.F025
