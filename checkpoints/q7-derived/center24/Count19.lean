import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept19 : List Joint24.Entry := [(2388436469606023307, 36)]
theorem counted19 : part19.filter CenterDegree.pass = kept19 := by decide +kernel
#print axioms counted19
