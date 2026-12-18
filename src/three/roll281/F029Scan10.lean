import F029Start
namespace C24Bank.F029
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨48,2109020618153525248,9851627945083083,6⟩,2035837124208754688)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨51,2109020618153525248,11821952782057675,6⟩,1531433965943259136)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨57,2109020618153525248,153685341044228299,6⟩,1460500072788918272)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨36,2255633827928211456,9007409173381323,6⟩,2255616235742167040)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨45,2255633827928211456,9042524825993419,6⟩,2255473299230556160)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
end C24Bank.F029
