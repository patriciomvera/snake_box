import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept24 : List Joint24.Entry := [(14511506264803034251, 36)]
theorem counted24 : part24.filter CenterDegree.pass = kept24 := by decide +kernel
#print axioms counted24
