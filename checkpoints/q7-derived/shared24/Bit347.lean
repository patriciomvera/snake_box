import Join
open DepthNine Proof9
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 50000 in
theorem checked347 : pass ((⟨49,1662249874062840832,9262215585788362891,6⟩,1517853211010274304),[10487516240419259531,10487526943477761163,10487586591983568011]) = true := by decide +kernel
#print axioms checked347
