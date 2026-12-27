import F308Start
namespace C24Bank.F308
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨48,220124444476310528,13839931161683460235,6⟩,146378000578118656)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨20,220124444476310528,13839649686707798155,6⟩,220124444201583616)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨24,233916855488873472,13835146018645119115,6⟩,161859261350282240)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨20,233916855488873472,13835146018629390475,6⟩,229413255855211520)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
end C24Bank.F308
