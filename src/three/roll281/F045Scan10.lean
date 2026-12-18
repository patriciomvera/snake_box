import F045Start
namespace C24Bank.F045
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨51,12322621674766737408,25895699200622795,6⟩,11745597972509892608)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨58,12322621674766737408,311874275538649291,6⟩,11674098930378874880)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨34,12322621674766737408,23643916566806731,6⟩,12322617276720226304)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨18,12322621674766737408,23643899387199691,6⟩,12322621674766737408)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨51,12430145133050339328,7599825714430155,6⟩,11817655583727951872)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨57,12430145133050339328,149463213976600779,6⟩,9547839172476411904)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨51,12286029927794352128,8162775667851467,6⟩,11673540378471964672)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨58,12286029927794352128,294141352005877963,6⟩,11709564777444417536)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨34,12286029927794352128,5910993034035403,6⟩,12286025529747841024)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨18,12286029927794352128,5910975854428363,6⟩,12286029927794352128)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F045
