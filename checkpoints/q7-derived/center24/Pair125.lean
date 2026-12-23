import ColorArms
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem pair125 : Joint24.verify 5307575106929991819 18 = true := by decide +kernel
#print axioms pair125
