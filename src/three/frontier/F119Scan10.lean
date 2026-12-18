import F119Start
namespace C24Bank.F119
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨57,12430004670993268736,149463213712392331,6⟩,9547698710419341312)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨51,12285889465737543680,8162775403643019,6⟩,11673399916415156224)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨58,12285889465737543680,294141351741669515,6⟩,11709424315387609088)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨34,12285889465737543680,5910992769826955,6⟩,12285884792813125632)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨57,12144024995126837248,220957857796898955,6⟩,9261719034552909824)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨58,12144024995126837248,365073045872754827,6⟩,11567559844776902656)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨40,12144024995126837248,76843769232670859,6⟩,12144000805871026176)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨24,12144024995126837248,76842669737820299,6⟩,12144024995093282816)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨63,904677497503744000,12686640151381721227,6⟩,292187948181356544)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨57,904677497503744000,3607383302602801291,6⟩,327651596190089216)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F119
