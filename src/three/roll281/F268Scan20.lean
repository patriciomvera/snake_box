import F268Start
namespace C24Bank.F268
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨46,211403530175512576,1153009468171124875,6⟩,211398857251094528)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨40,211403530175512576,1152940198938574987,6⟩,211396933105745920)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨36,211403530175512576,1152939168146423947,6⟩,211403117858652160)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
end C24Bank.F268
