import F169Start
namespace C24Bank.F169
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨10,5833586966697082880,720589135089280139,6⟩,5833586966629974016)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
end C24Bank.F169
