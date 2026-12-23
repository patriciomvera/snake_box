import ColorArms
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem pair25 : Joint24.verify 9479063949368657035 10 = true := by decide +kernel
#print axioms pair25
