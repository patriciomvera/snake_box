import F125Start
namespace C24Bank.F125
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨36,80797904212852736,16140936456100167819,6⟩,76294029707575296)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨24,80817901393936384,16140901066156851339,6⟩,8760307356008448)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨27,80817901393936384,16140901066274291851,6⟩,80817901393936384)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨20,80817901543882752,16140901066109665419,6⟩,76314301916512256)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
end C24Bank.F125
