import F043Start
namespace C24Bank.F043
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨45,9294466682181656576,216210166868099275,6⟩,9294308215068295168)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨63,2374155889988083712,10160120760706810059,6⟩,32143346267070464)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨51,2374155889988083712,939000523665719499,6⟩,2337564143015698432)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨43,2374155889988083712,936757519945056459,6⟩,2374012953476472832)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨27,2374155889988083712,936748723986251979,6⟩,2374155889988083712)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨51,11579522307380486144,363665671269138635,6⟩,11542930560408100864)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨54,11579522307380486144,379428269964935371,6⟩,11538989910734151680)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨34,11579522307380486144,361413888635322571,6⟩,11579522307380486144)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨18,11579522307380486144,361413871455715531,6⟩,11579522307380486144)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨43,11599779709610893312,360301165688144075,6⟩,11599636773099282432)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F043
