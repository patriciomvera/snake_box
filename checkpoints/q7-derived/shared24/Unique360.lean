import Pool
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
section
namespace Donor360
open C3Affine C3Rows SnakeCross3PortColor C24Far
theorem first : Pool.accepted 1 9339494965315662027 4503806325846219 = true := by decide +kernel
end Donor360
end
#print axioms Donor360.first
