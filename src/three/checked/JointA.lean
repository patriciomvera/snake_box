import Joint23
namespace C3Joint
set_option maxHeartbeats 200000000
set_option maxRecDepth 10000
theorem first : possible 9267043763581407371 34 0 22 = false := by decide +kernel
#print axioms first
end C3Joint
