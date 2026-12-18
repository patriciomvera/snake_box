import F037Start
namespace C24Bank.F037
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨40,1548974612416831488,9223524872192278731,6⟩,1476899426192859136)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨57,1548974612416831488,9367638960756506827,6⟩,1476354068391927808)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
end C24Bank.F037
