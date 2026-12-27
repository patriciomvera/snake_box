import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨58,11169594685813425152,307370675112288395,6⟩,10521071941358453760)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨34,11169594685813425152,19140316140445835,6⟩,11169590287766914048)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨63,795764067577889792,13853072454335897739,6⟩,219303315274466304)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨60,795764067577889792,5782621922087968907,6⟩,723688881353917440)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨58,795764067577889792,4917930793632833675,6⟩,147241323122918400)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨46,795764067577889792,4629770786225299595,6⟩,795742077345334272)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨36,11460287899291878400,18014742651117707,6⟩,11460270169666880512)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨34,11460287899291878400,18014691111510155,6⟩,11460283501245367296)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨46,11460287899291878400,18085042675818635,6⟩,11460265909059322880)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
end C24Bank.F172
