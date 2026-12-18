import F015Start
namespace C24Bank.F015
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨18,9289424323903225856,1513209475132313803,6⟩,9289424323903225856)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨51,9854067525432901632,1228075323657048267,6⟩,9241577976110514176)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨53,9854067525432901632,1234830723098104011,6⟩,9818038590972887040)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨51,9845060308998029312,1228638273610469579,6⟩,9232570759675641856)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨54,9845060308998029312,1244400872306266315,6⟩,9809031511979065344)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨34,9845060308998029312,1226386490976653515,6⟩,9845055910951518208)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨18,9845060308998029312,1226386473797046475,6⟩,9845060308930920448)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨43,9866964796826714112,1224991193541136587,6⟩,9290363307034935296)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨45,9866964796826714112,1225017581820203211,6⟩,9866823921899405312)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨43,9866999964018933760,1224993392564392139,6⟩,9290398474227154944)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F015
