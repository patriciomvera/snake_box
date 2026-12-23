import Light
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
section
namespace C3Low
open C3Affine C3Rows SnakeCross3PortColor C24Far
theorem first : C24Far.Light.accepted 1 9339494965315662027 4503806325846219 = true := by decide +kernel
end C3Low
end
#print axioms C3Low.first
