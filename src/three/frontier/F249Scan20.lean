import F249Start
namespace C24Bank.F249
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨58,579959690432353280,1526720276365082763,6⟩,2368640108467200)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨40,579959690432353280,1238490999724998795,6⟩,579953093362586624)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨24,579959690432353280,1238489900230148235,6⟩,579959690365244416)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨45,1012199701560427520,1166485082733576331,6⟩,1012197502537171968)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨46,1012199701560427520,1166520267105665163,6⟩,1012195028636009472)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨40,1012199701560427520,1166450997873115275,6⟩,1012193104490660864)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨12,1012199701560427520,1166449898361491595,6⟩,1012199701560427520)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨34,5695979305851687936,13511162345848971,6⟩,5694849007898334208)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨46,5695979305851687936,13581513910157451,6⟩,1084288889377788928)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨45,5695943039147836416,13563646846206091,6⟩,5695940840124580864)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F249
