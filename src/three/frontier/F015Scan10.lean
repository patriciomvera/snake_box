import F015Start
namespace C24Bank.F015
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨51,63791691142004736,2091922027182051531,6⟩,27199944169619456)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
def v11 : State × Nat := (⟨43,63791691142004736,2089679023461388491,6⟩,63648754630393856)
theorem scan11 : (Fast.scan 12 v11.1 v11.2).all values.contains = true := by decide +kernel
def v12 : State × Nat := (⟨27,63791691142004736,2089670227502584011,6⟩,63791688960966656)
theorem scan12 : (Fast.scan 12 v12.1 v12.2).all values.contains = true := by decide +kernel
def v13 : State × Nat := (⟨51,9269158108534407168,1516587174785470667,6⟩,9232566361562021888)
theorem scan13 : (Fast.scan 12 v13.1 v13.2).all values.contains = true := by decide +kernel
def v14 : State × Nat := (⟨54,9269158108534407168,1532349773481267403,6⟩,9233129311515443200)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
def v15 : State × Nat := (⟨34,9269158108534407168,1514335392151654603,6⟩,9269158108534407168)
theorem scan15 : (Fast.scan 12 v15.1 v15.2).all values.contains = true := by decide +kernel
def v16 : State × Nat := (⟨18,9269158108534407168,1514335374972047563,6⟩,9269158108534407168)
theorem scan16 : (Fast.scan 12 v16.1 v16.2).all values.contains = true := by decide +kernel
def v17 : State × Nat := (⟨43,9289415510764814336,1513222669204476107,6⟩,9289272574253203456)
theorem scan17 : (Fast.scan 12 v17.1 v17.2).all values.contains = true := by decide +kernel
def v18 : State × Nat := (⟨34,9289415510764814336,1513213890291323083,6⟩,9289415510764814336)
theorem scan18 : (Fast.scan 12 v18.1 v18.2).all values.contains = true := by decide +kernel
def v19 : State × Nat := (⟨27,9289424323903225856,1513209475266269387,6⟩,9289424321722187776)
theorem scan19 : (Fast.scan 12 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F015
