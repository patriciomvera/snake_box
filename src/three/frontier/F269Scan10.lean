import F269Start
namespace C24Bank.F269
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨53,40090822474993664,1238489899892506763,6⟩,3498938061557760)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨54,40090822474993664,1247497099147247755,6⟩,2935850667085824)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨36,40090822474993664,1229482769357242507,6⟩,40090410158133248)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨20,40090822474993664,1229482700638814347,6⟩,40090822468702208)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨45,67006867123994624,1225031877568528523,6⟩,67004530661785600)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨46,67006867123994624,1225067061940617355,6⟩,67002194199576576)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨36,67006867123994624,1224996761915916427,6⟩,67006454807134208)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨12,67006867123994624,1224996693196443787,6⟩,67006867123994624)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨51,6971711259858178048,75153821147365515,6⟩,6935682462839214080)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨53,6971711259858178048,81909220588421259,6⟩,4629839316184469504)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F269
