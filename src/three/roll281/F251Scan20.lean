import F251Start
namespace C24Bank.F251
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨40,6072070917444604928,153688638505386123,6⟩,6072048927212049408)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨43,6072070917444604928,153696335086780555,6⟩,6072066519398093824)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨45,6072070917444604928,153722723365847179,6⟩,6072053325258560512)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
end C24Bank.F251
