import F080Start
namespace C24Bank.F080
open C24 SnakePairProgram C3Affine
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨45,14937612324025139200,9042521337417867,6⟩,14937610125001883648)
theorem scan10 : (Fast.scan 12 v10.1 v10.2).all values.contains = true := by decide +kernel
end C24Bank.F080
