import F085Start
namespace C24Bank.F085
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨18,9289283859149488128,1513209475132346507,6⟩,9289283859145293824)
theorem scan20 : (Fast.scan 12 v20.1 v20.2).all values.contains = true := by decide +kernel
def v21 : State × Nat := (⟨51,9853927060679163904,1228075323657080971,6⟩,9241437511356776448)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
def v22 : State × Nat := (⟨53,9853927060679163904,1234830723098136715,6⟩,9817898126219149312)
theorem scan22 : (Fast.scan 12 v22.1 v22.2).all values.contains = true := by decide +kernel
def v23 : State × Nat := (⟨51,9844919844244291584,1228638273610502283,6⟩,9232430294921904128)
theorem scan23 : (Fast.scan 12 v23.1 v23.2).all values.contains = true := by decide +kernel
def v24 : State × Nat := (⟨54,9844919844244291584,1244400872306299019,6⟩,9808890772343226368)
theorem scan24 : (Fast.scan 12 v24.1 v24.2).all values.contains = true := by decide +kernel
def v25 : State × Nat := (⟨34,9844919844244291584,1226386490976686219,6⟩,9844915171319873536)
theorem scan25 : (Fast.scan 12 v25.1 v25.2).all values.contains = true := by decide +kernel
def v26 : State × Nat := (⟨18,9844919844244291584,1226386473797079179,6⟩,9844919844172988416)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
def v27 : State × Nat := (⟨43,9866824332072976384,1224991193541169291,6⟩,9290363579769552896)
theorem scan27 : (Fast.scan 12 v27.1 v27.2).all values.contains = true := by decide +kernel
def v28 : State × Nat := (⟨45,9866824332072976384,1225017581820235915,6⟩,9866824194634022912)
theorem scan28 : (Fast.scan 12 v28.1 v28.2).all values.contains = true := by decide +kernel
def v29 : State × Nat := (⟨43,9866859499265196032,1224993392564424843,6⟩,9290398746961772544)
theorem scan29 : (Fast.scan 12 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F085
