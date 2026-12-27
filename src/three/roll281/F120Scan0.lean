import F120Start
namespace C24Bank.F120
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨53,12758767495333019648,12947850006937739,6⟩,10448420749050904576)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨57,12758767495333019648,148055838828052619,6⟩,10380864693024587776)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨53,3679510646554099712,48413697072480395,6⟩,1369163900271984640)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨63,3679510646554099712,9262778534672515211,6⟩,1373667637340405760)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨57,3544393861505744896,723953641178054795,6⟩,1166491059197313024)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨63,3544393861505744896,9803210489956974731,6⟩,1238550852292050944)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
def v6 : State × Nat := (⟨43,3544393861505744896,579847249195221131,6⟩,3544387264435978240)
theorem scan6 : (Fast.scan 12 v6.1 v6.2).all values.contains = true := by decide +kernel
def v7 : State × Nat := (⟨27,3544393861505744896,579838453236416651,6⟩,3544393861472190464)
theorem scan7 : (Fast.scan 12 v7.1 v7.2).all values.contains = true := by decide +kernel
def v8 : State × Nat := (⟨53,13294695850990108672,10977525169963147,6⟩,10952823907316400128)
theorem scan8 : (Fast.scan 12 v8.1 v8.2).all values.contains = true := by decide +kernel
def v9 : State × Nat := (⟨57,13294695850990108672,146085513991078027,6⟩,10412389890416181248)
theorem scan9 : (Fast.scan 12 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F120
