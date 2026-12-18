import F177Start
namespace C24Bank.F177
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨34,16072519139125888000,9007698009956491,6⟩,16071388841172534272)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
def v1 : State × Nat := (⟨46,16072519139125888000,9078049574264971,6⟩,11460828722651988992)
theorem scan1 : (Fast.scan 12 v1.1 v1.2).all values.contains = true := by decide +kernel
def v2 : State × Nat := (⟨54,16072519139125888000,27022079339569291,6⟩,11459707220787463168)
theorem scan2 : (Fast.scan 12 v2.1 v2.2).all values.contains = true := by decide +kernel
def v3 : State × Nat := (⟨46,14937610950696764416,9095366882402443,6⟩,10325920534222865408)
theorem scan3 : (Fast.scan 12 v3.1 v3.2).all values.contains = true := by decide +kernel
def v4 : State × Nat := (⟨40,14937610950696764416,9026097649852555,6⟩,14865546759589069824)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
def v5 : State × Nat := (⟨60,14937610950696764416,1161946502745071755,6⟩,10253867338231448576)
theorem scan5 : (Fast.scan 12 v5.1 v5.2).all values.contains = true := by decide +kernel
end C24Bank.F177
