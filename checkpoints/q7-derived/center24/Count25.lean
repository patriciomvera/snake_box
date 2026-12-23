import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept25 : List Joint24.Entry := []
theorem counted25 : part25.filter CenterDegree.pass = kept25 := by decide +kernel
#print axioms counted25
