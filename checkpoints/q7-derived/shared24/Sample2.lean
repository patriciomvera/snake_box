import Quick
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
section
namespace C3Low
open C3Affine C3Rows SnakeCross3PortColor C24Far
theorem first : C24Far.accepted 0 93219278638060683 93219278638056587 = true := by decide +kernel
end C3Low
end
#print axioms C3Low.first
