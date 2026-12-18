import F234Start
namespace C24Bank.F234
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨58,802343527827637248,307370677526102155,6⟩,153820783372665856)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨34,802343527827637248,19140318554259595,6⟩,802339129781126144)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨58,804806451053724672,4917930796046647435,6⟩,156283706598753280)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨46,804806451053724672,4629770788639113355,6⟩,804784460821169152)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨36,1093036741306090496,18014745064931467,6⟩,1093019011681092608)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨34,1093036741306090496,18014693525323915,6⟩,1093032343259579392)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨46,1093036741306090496,18085045089632395,6⟩,1093014751073534976)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
end C24Bank.F234
