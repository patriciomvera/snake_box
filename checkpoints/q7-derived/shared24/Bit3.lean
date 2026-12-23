import Join
open DepthNine Proof9
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 50000 in
theorem checked3 : pass ((⟨61,16140777043239632896,2305843009750593739,6⟩,5611361114447413248),[]) = true := by decide +kernel
#print axioms checked3
