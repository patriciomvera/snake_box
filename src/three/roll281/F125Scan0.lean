import F125Start
namespace C24Bank.F125
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨48,7912584027308032,16357355322660143243,6⟩,2283084493094912)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨40,7912584027308032,16357074947195060363,6⟩,7890593794752512)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨24,7912584027308032,16357073847700209803,6⟩,7912584027308032)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨48,5661883742027776,16285860678575636619,6⟩,32384207814656)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨51,5661883742027776,16287831003412611211,6⟩,4535983835185152)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨40,8185262927773696,16285019552180387979,6⟩,8163272695218176)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨43,8185262927773696,16285027248761782411,6⟩,8180864881262592)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨24,8195158381428736,16285016253695836299,6⟩,8195158381428736)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨27,8195158381428736,16285016253813276811,6⟩,8195158381428736)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨48,75469670861504512,16154693339428470923,6⟩,2286176916733952)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F125
