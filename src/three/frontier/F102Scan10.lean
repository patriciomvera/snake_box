import F102Start
namespace C24Bank.F102
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨45,9294326219571200000,216210166868131979,6⟩,9294308489946202112)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨63,2374015427377627136,10160120760706842763,6⟩,32143621144969216)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨51,2374015427377627136,939000523665752203,6⟩,2337423680405241856)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨43,2374015427377627136,936757519945089163,6⟩,2374013228354371584)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨27,2374015427377627136,936748723986284683,6⟩,2374015427377627136)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨51,11579381844770029568,363665671269171339,6⟩,11542790097797644288)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨54,11579381844770029568,379428269964968075,6⟩,11538849173245788160)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨34,11579381844770029568,361413888635355275,6⟩,11579381569892122624)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨18,11579381844770029568,361413871455748235,6⟩,11579381844770029568)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨43,11599639247000436736,360301165688176779,6⟩,11599637047977181184)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F102
