import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept18 : List Joint24.Entry := []
theorem counted18 : part18.filter CenterDegree.pass = kept18 := by decide +kernel
#print axioms counted18
