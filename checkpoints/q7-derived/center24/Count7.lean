import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept7 : List Joint24.Entry := []
theorem counted7 : part7.filter CenterDegree.pass = kept7 := by decide +kernel
#print axioms counted7
