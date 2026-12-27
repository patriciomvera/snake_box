import F036Start
namespace C24Bank.F036
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨48,505035532122988544,9282200310208544971,6⟩,432414988131639296)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨60,505035532122988544,10434840339838681291,6⟩,432960345899016192)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨36,505035532122988544,9281918903951311051,6⟩,505017802497990656)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨20,505035532122988544,9281918835232882891,6⟩,505035532120891392)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨48,1369726712118517760,9278822610488017099,6⟩,1297106168127168512)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨58,1369726712118517760,9566771511663018187,6⟩,1297664720034078720)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨34,1369726712118517760,9278541152691175627,6⟩,1369722314072006656)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨18,1369726712118517760,9278541135511568587,6⟩,1369726712118517760)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨48,505598344635359232,9273193110953803979,6⟩,432414850690588672)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨60,505598344635359232,10425833140583940299,6⟩,433523158411386880)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F036
