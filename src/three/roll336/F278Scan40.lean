import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v40 : State × Nat := (⟨36,6989032897322943488,72076356787142795,6⟩,6984528885378712576)
theorem scan40 : (Fast.scan 12 v40.1 v40.2).all values.contains = true := by decide +kernel
def v41 : State × Nat := (⟨12,6989032897322943488,72076288067670155,6⟩,6989032897322943488)
theorem scan41 : (Fast.scan 12 v41.1 v41.2).all values.contains = true := by decide +kernel
end C24Bank.F278
