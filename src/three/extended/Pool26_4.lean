import ExtendRule
namespace Q7Extend
set_option maxRecDepth 40000
set_option maxHeartbeats 200000000
theorem tested4 : pool64.all acceptedAt = true := by decide +kernel
#print axioms tested4
end Q7Extend
