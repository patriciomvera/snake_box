import F010Start
namespace C24Bank.F010
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨63,4680546458139885568,10016005571557216459,6⟩,32690903057694720)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨51,4680546458139885568,794885334516125899,6⟩,4643391761214078976)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨43,4680546458139885568,792642330795462859,6⟩,4680401322605019136)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨27,4680546458139885568,792633534836658379,6⟩,4680546455992401920)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨63,4673764670553980928,11745387828467486923,6⟩,25909115471790080)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨53,4673764670553980928,2531022990867452107,6⟩,4633232136466595840)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨45,4673764670553980928,2522050975984799947,6⟩,4673623795626672128)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨51,13894920091967160320,218987532166123723,6⟩,13857765395041353728)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨53,13894920091967160320,225742931607179467,6⟩,13854387557879775232)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨43,13906135110570475520,216183777515294923,6⟩,13905989975035609088)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F010
