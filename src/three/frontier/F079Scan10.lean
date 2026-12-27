import F079Start
namespace C24Bank.F079
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨45,13905994645816737792,216210165794394251,6⟩,13905994508377784320)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨63,2373997835195777024,10160120759633105035,6⟩,32126028963119104)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨51,2373997835195777024,939000522592014475,6⟩,2337406088223391744)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨43,2373997835195777024,936757518871351435,6⟩,2373995636172521472)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨27,2373997835195777024,936748722912546955,6⟩,2373997835195777024)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨63,2358244032727220224,14195346025757069451,6⟩,16372226494562304)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨54,2358244032727220224,4989988387411775627,6⟩,2317711361198784512)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨51,11579364252588179456,363665670195433611,6⟩,11542772505615794176)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨54,11579364252588179456,379428268891230347,6⟩,11538831581059743744)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨34,11579364252588179456,361413887561617547,6⟩,11579363977710272512)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F079
