import F241Start
namespace C24Bank.F241
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨40,1223627180384194560,288235876511678603,6⟩,1223607389174894592)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨46,1223627180384194560,288305145744228491,6⟩,1223609313320243200)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨34,1223627180384194560,288234794179920011,6⟩,1223626905506287616)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
end C24Bank.F241
