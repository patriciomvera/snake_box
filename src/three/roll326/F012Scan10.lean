import F012Start
namespace C24Bank.F012
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨51,12322604084795277312,25895698126885067,6⟩,11745580382538432512)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨58,12322604084795277312,311874274464911563,6⟩,11674081340340305920)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨34,12322604084795277312,23643915493069003,6⟩,12322599686748766208)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨18,12322604084795277312,23643898313461963,6⟩,12322604084728168448)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨63,3101483864934318080,13857576053688520907,6⟩,219039363781361664)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨58,3101483864934318080,4922434392985456843,6⟩,2452961120479346688)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨51,17041813561506267136,7599824640692427,6⟩,16429324012183879680)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨57,17041813561506267136,149463212902863051,6⟩,14159507600932339712)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨51,16897698356250279936,8162774594113739,6⟩,16285208806927892480)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨58,16897698356250279936,294141350932140235,6⟩,11709547187405848576)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F012
