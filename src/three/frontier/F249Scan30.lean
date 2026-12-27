import F249Start
namespace C24Bank.F249
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨46,5695943039147836416,13598831218294923,6⟩,1084252622673937408)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
def v31 : State × Nat := (⟨40,5695943039147836416,13529561985745035,6⟩,5623878848040141824)
theorem scan31 : (Fast.scan 12 v31.1 v31.2).all values.contains = true := by decide +kernel
def v32 : State × Nat := (⟨12,5695943039147836416,13528462474121355,6⟩,5695943039147836416)
theorem scan32 : (Fast.scan 12 v32.1 v32.2).all values.contains = true := by decide +kernel
end C24Bank.F249
