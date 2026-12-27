import F119Start
namespace C24Bank.F119
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨45,904677497503744000,3463303298899034251,6⟩,904675161041534976)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨29,904677497503744000,3463268115063816331,6⟩,904677497470189568)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨57,9839853243587362816,1373597887427035275,6⟩,9262827342273708032)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨58,9839853243587362816,1517713075502891147,6⟩,9262262193330585600)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨40,9839853243587362816,1229483798862807179,6⟩,9839846646517596160)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨24,9839853243587362816,1229482699367956619,6⟩,9839853243553808384)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨45,10272163623459618816,1157477881871384715,6⟩,10272161286997409792)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨40,10272163623459618816,1157443797010923659,6⟩,10272157026389852160)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨45,12650064913906008064,4538991236923531,6⟩,10344219705669058560)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨34,12650100081098227712,4503961483657355,6⟩,12648969783144873984)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F119
