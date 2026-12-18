import ExtendRule
namespace Q7Extend
set_option maxRecDepth 40000
set_option maxHeartbeats 200000000
theorem tested12 : pool192.all acceptedAt = true := by decide +kernel
#print axioms tested12
end Q7Extend
