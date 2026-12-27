import F079Start
namespace C24Bank.F079
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨63,4680405993386147840,10016005571557249163,6⟩,32691177939795968)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨51,4680405993386147840,794885334516158603,6⟩,4643251296460341248)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨43,4680405993386147840,792642330795495563,6⟩,4680401595339636736)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨27,4680405993386147840,792633534836691083,6⟩,4680405993386147840)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨63,4673624205800243200,11745387828467519627,6⟩,25909390353891328)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨53,4673624205800243200,2531022990867484811,6⟩,4633091671712858112)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨45,4673624205800243200,2522050975984832651,6⟩,4673624068361289728)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨51,13894779627213422592,218987532166156427,6⟩,13857624930287616000)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨53,13894779627213422592,225742931607212171,6⟩,13854247093126037504)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨43,13905994645816737792,216183777515327627,6⟩,13905990247770226688)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F079
