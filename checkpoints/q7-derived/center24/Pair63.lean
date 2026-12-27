import ColorArms
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
theorem pair63 : Joint24.verify 192607433021231243 12 = true := by decide +kernel
#print axioms pair63
