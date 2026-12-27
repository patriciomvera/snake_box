import F178Start
namespace C24Bank.F178
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨10,39127701978873856,8358685306983064715,6⟩,39127701978873856)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨27,39137614612135936,8358680909137879179,6⟩,39137614612135936)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨24,39137614612135936,8358680909020438667,6⟩,39137614612135936)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨18,39137614612135936,8358680909003923595,6⟩,39137614607941632)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨10,39137614612135936,8358680909003662475,6⟩,39137614612135936)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨51,577321893465687040,8126745528126972043,6⟩,298191208842240)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨51,577040401308845056,8091842631014850699,6⟩,16699052000256)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨48,577040401308845056,8089872306177876107,6⟩,576477451355423744)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨34,577040401308845056,8089590848381034635,6⟩,577036003262333952)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨18,577040401308845056,8089590831201427595,6⟩,577040401241736192)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F178
