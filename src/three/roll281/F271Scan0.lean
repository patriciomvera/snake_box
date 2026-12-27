import F271Start
namespace C24Bank.F271
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨53,8147151845197877248,12947851277795467,6⟩,5836805098915762176)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨57,8147151845197877248,148055840098910347,6⟩,5769249042922999808)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨53,8291267033273733120,48413698343338123,6⟩,5980920286991618048)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨53,8106619448551542784,10977526440820875,6⟩,5764747504877834240)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨57,8106619448551542784,146085515261935755,6⟩,5800774240314593280)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨53,7097813063300026368,14918176114770059,6⟩,4755941119626317824)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨60,7097813063300026368,1158832481466876043,6⟩,180266443204464640)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨36,7097813063300026368,5911045579505803,6⟩,7097795058797121536)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨20,7097813063300026368,5910976861077643,6⟩,7097813063029493760)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨57,6962704043687809024,217580159346442379,6⟩,4656858835450859520)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F271
