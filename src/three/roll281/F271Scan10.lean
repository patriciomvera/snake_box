import F271Start
namespace C24Bank.F271
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨60,6962704043687809024,1226386475877433483,6⟩,45157423592247296)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨40,6962704043687809024,73466070782214283,6⟩,6962679854431997952)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨53,3675640090294489088,64176297039134859,6⟩,1369233993686323200)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨53,2522718516967116800,32651099647541387,6⟩,216312420358950912)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨60,2522718516967116800,1176565404999647371,6⟩,144800321261015040)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨36,2522718516967116800,23643969112277131,6⟩,2522700787342118912)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨20,2522718516967116800,23643900393848971,6⟩,2522718516696584192)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨60,2531655416198205440,5783747823799664779,6⟩,153737220492103680)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨46,2531655416198205440,4630896687936995467,6⟩,2531633425965649920)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨36,3684576852085575680,19140644362813579,6⟩,3684559122460577792)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F271
