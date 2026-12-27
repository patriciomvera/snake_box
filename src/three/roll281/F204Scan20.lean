import F204Start
namespace C24Bank.F204
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨46,4261037604154118144,19210945327038603,6⟩,4261015613921562624)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨36,4301565602753941504,1126263972724875,6⟩,4297044273501573120)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨46,4301565602753941504,1196563997425803,6⟩,4301548010567897088)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨43,4301555775868768256,1139114514874507,6⟩,3725092824542089216)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨40,4301555775868768256,1131417933480075,6⟩,4229478390621540352)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨46,4301555775868768256,1200687166029963,6⟩,4301538183682723840)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
end C24Bank.F204
