import F036Start
namespace C24Bank.F036
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨36,505598344635359232,9272911704696570059,6⟩,505580752449314816)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨20,505598344635359232,9272911635978141899,6⟩,505598344635359232)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨48,1514404729886875648,9269252461279854795,6⟩,1441221235942105088)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨57,1514404729886875648,9413086174379000011,6⟩,1442344936792137728)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨36,1658766139847876608,9268408242508153035,6⟩,1658748547661832192)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨45,1658766139847876608,9268443358160765131,6⟩,1658746348638568448)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨20,1658801392938393600,9268408036352868555,6⟩,1658801392938393600)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨48,1373667361792466944,9263060011792220363,6⟩,1297106168127168512)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨58,1373667361792466944,9551008912967221451,6⟩,1301605369708027904)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨34,1373667361792466944,9262778553995378891,6⟩,1373662963745955840)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F036
