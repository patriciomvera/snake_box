import F121Start
namespace C24Bank.F121
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨57,1225884220642033664,9997991173840486539,6⟩,1153261477593874432)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨43,1225884220642033664,9853884781857652875,6⟩,1225877623572267008)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨27,1225884220642033664,9853875985898848395,6⟩,1225884220608479232)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
end C24Bank.F121
