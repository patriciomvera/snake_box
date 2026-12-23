import Quick
section
namespace C3Low
open C3Affine C3Rows SnakeCross3PortColor C24Far
def bank240 : List (Nat × Nat) := [(43671726726631563,1044697227),(43671864165585035,1044697227),(43679423308025995,1044697227),(43679560746979467,1044697227),(43697085976187019,43628624197484683),(47036369747362955,1045480587),(47070454607824011,1045480587),(47074837034992779,47006323716685963)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank240 : bank240.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
end C3Low
end
#print axioms C3Low.okbank240
