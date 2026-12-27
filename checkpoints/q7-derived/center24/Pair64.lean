import ColorArms
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem pair64 : Joint24.verify 192615129602625675 12 = true := by decide +kernel
#print axioms pair64
