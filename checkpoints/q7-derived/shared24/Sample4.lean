import Quick
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
section
namespace C3Low
open C3Affine C3Rows SnakeCross3PortColor C24Far
theorem first : C24Far.accepted 12 120835711268069515 1850777739 = true := by decide +kernel
end C3Low
end
#print axioms C3Low.first
