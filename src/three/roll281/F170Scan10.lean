import F170Start
namespace C24Bank.F170
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨34,14992585896280196096,148055855500140683,6⟩,14992581223355778048)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨18,14992585896280196096,148055838320533643,6⟩,14992585896208892928)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨54,6057444252757263360,200973133941874827,6⟩,1441254359820403712)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨63,6057444252757263360,9406330772287168651,6⟩,1445758234329875456)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨54,14124516879125185536,176203335991337099,6⟩,9511704685908853760)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨60,14124516879125185536,1311110442088702091,6⟩,9512813268511753216)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨36,14124516879125185536,158189006201331851,6⟩,14124499012061234176)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨20,14124516879125185536,158188937482903691,6⟩,14124516879120991232)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨54,6054066415597782016,207728533382930571,6⟩,1441254222381450240)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨63,6054066415597782016,9413086171728224395,6⟩,1442380397170394112)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F170
