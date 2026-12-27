import F280Start
namespace C24Bank.F280
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨20,4921692583417353216,2458965398862725259,6⟩,4921692583144723456)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨46,4962135850905502720,2450081344907149451,6⟩,350445159553696768)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨40,4962135850905502720,2450012075674599563,6⟩,4962131452858991616)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨36,4962135850905502720,2450011044882448523,6⟩,4957631976400225280)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨12,4962135850905502720,2450010976162975883,6⟩,4962135850637067264)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨36,4962207319161312256,2449993590135357579,6⟩,4957703444656034816)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
end C24Bank.F280
