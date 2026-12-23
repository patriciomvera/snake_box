import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept23 : List Joint24.Entry := [(14024287511624593547, 36), (14024295208205987979, 36)]
theorem counted23 : part23.filter CenterDegree.pass = kept23 := by decide +kernel
#print axioms counted23
