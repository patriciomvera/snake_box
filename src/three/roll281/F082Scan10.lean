import F082Start
namespace C24Bank.F082
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨51,12322463345159438336,25895698126917771,6⟩,11745439642902593536)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨58,12322463345159438336,311874274464944267,6⟩,11673940600704466944)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨34,12322463345159438336,23643915493101707,6⟩,12322458947112927232)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨18,12322463345159438336,23643898313494667,6⟩,12322463345092329472)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨63,3101343125298479104,13857576053688553611,6⟩,219039363781361664)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨58,3101343125298479104,4922434392985489547,6⟩,2452820380843507712)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨34,12612945521125097472,22518290464166027,6⟩,12612941123078586368)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨51,17041673096748335104,7599824640725131,6⟩,16429183547425947648)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨57,17041673096748335104,149463212902895755,6⟩,14159367136174407680)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨51,16897557891492347904,8162774594146443,6⟩,16285068342169960448)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F082
