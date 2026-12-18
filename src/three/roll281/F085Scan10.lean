import F085Start
namespace C24Bank.F085
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨51,63651226388267008,2091922027182084235,6⟩,27059479415881728)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨43,63651226388267008,2089679023461421195,6⟩,63649027365011456)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨27,63651226388267008,2089670227502616715,6⟩,63651226354712576)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨51,9269017643780669440,1516587174785503371,6⟩,9232425896808284160)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨54,9269017643780669440,1532349773481300107,6⟩,9232988571879604224)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨34,9269017643780669440,1514335392151687307,6⟩,9269017368902762496)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨18,9269017643780669440,1514335374972080267,6⟩,9269017643776475136)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨43,9289275046011076608,1513222669204508811,6⟩,9289272846987821056)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨34,9289275046011076608,1513213890291355787,6⟩,9289274771133169664)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨27,9289283859149488128,1513209475266302091,6⟩,9289283859115933696)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F085
