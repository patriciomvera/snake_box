import F339Start
namespace C24Bank.F339
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨40,1297654824697860096,9566777008147431563,6⟩,1297635033488560128)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨46,1297654824697860096,9566846277379981451,6⟩,1297637232511815680)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨10,1297654824697860096,9566775908635804811,6⟩,1297654824697860096)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨24,1297735089029910528,9566771510673178763,6⟩,1297735088727920640)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨10,1297735089029910528,9566771510656402571,6⟩,1297735089029910528)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨43,1369712418802896896,9278554345756983435,6⟩,1369710219779641344)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨40,1369712418802896896,9278546649175589003,6⟩,1297635033555668992)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨46,1369712418802896896,9278615918408138891,6⟩,1369694826616852480)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨10,1369712418802896896,9278545549663962251,6⟩,1369712418735788032)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨24,1369797081114349568,9278541134521729163,6⟩,1297739486774431744)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F339
