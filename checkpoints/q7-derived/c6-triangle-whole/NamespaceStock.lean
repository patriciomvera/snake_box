import Lean
namespace Triangle6
def candidates : Array Nat := #[3,5,6,7,9,10,11,12]
end Triangle6
namespace Triangle6
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
theorem exactLength : candidates.size=8 := by decide
end Triangle6
#print axioms Triangle6.exactLength
