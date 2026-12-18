import F151Start
namespace C24Bank.F151
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨63,64251559770588160,11168927076147310731,6⟩,28222762751624192)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨51,64251559770588160,1947806839106220171,6⟩,27096862844781568)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨43,64251559770588160,1945563835385557131,6⟩,64247161724077056)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨27,64251559770588160,1945555039426752651,6⟩,64251559703479296)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨51,9278625193597862912,1371909036756217995,6⟩,9241470496672056320)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨53,9278625193597862912,1378664436197273739,6⟩,9242596259137848320)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨43,9289875396573266944,1369105282105389195,6⟩,9289870998526755840)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨27,9289884192532071424,1369094287156883595,6⟩,9289884192464962560)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨63,63686410760356864,11313042264223166603,6⟩,27657613741392896)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨51,63686410760356864,2091922027182076043,6⟩,27094663787971584)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F151
