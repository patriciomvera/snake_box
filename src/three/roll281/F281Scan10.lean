import F281Start
namespace C24Bank.F281
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨34,5769249042927195136,148055857244962955,6⟩,5769244370002777088)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨18,5769249042927195136,148055840065355915,6⟩,5769249042923000832)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨54,6057479436259038208,200973135686697099,6⟩,1441289543322178560)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨54,4901180025770087424,176203337736159371,6⟩,288367832553755648)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨60,4901180025770087424,1311110443833524363,6⟩,289476414888219648)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨36,4901180025770087424,158189007946154123,6⟩,4901162158706136064)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨20,4901180025770087424,158188939227725963,6⟩,4901180025497457664)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨54,6054101599097459712,207728535127752843,6⟩,1441289405881127936)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨36,6072080744515376128,153685545757737099,6⟩,6072062877451424768)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨45,6072080744515376128,153720661410349195,6⟩,6072063152329331712)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F281
