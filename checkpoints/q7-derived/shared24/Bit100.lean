import Join
open DepthNine Proof9
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 50000 in
theorem checked100 : pass ((⟨61,10376081834068148224,2305843011092791435,6⟩,999552225510686720),[]) = true := by decide +kernel
#print axioms checked100
