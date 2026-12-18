import F335Start
namespace C24Bank.F335
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨20,72188728369746944,9816158339955982475,6⟩,72188728097117184)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨36,1243089447115035648,9811654946485993611,6⟩,1243071580051084288)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨45,1243089447115035648,9811690062138605707,6⟩,1243069655905735680)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨20,1243124700205552640,9811654740330709131,6⟩,1243124699932922880)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
end C24Bank.F335
