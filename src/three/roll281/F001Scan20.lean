import F001Start
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨48,15336037885649616896,144959613576442059,6⟩,15330408386115403776)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨51,15336037885649616896,146929938413416651,6⟩,15298883188723810304)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨53,15336037885649616896,153685337854472395,6⟩,15295505351564328960)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨40,15347568464090103808,144118487181193419,6⟩,15347564066043592704)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨43,15347568464090103808,144126183762587851,6⟩,15347423328555237376)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
end C24Bank.F001
