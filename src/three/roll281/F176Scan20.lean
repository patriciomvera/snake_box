import F176Start
namespace C24Bank.F176
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨58,5783841641878258688,1018376466278162571,6⟩,1171025325430408192)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨63,5783841641878258688,9953518126981226635,6⟩,1172155623450870784)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨43,5783841641878258688,730154886219473035,6⟩,5783837243831747584)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨27,5783841641878258688,730146090260668555,6⟩,5783841641811149824)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨40,15295442955507336192,153688636357910667,6⟩,15295420965274780672)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨43,15295442955507336192,153696332939305099,6⟩,15295438557460825088)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
end C24Bank.F176
