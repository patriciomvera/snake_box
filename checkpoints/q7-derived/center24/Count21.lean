import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept21 : List Joint24.Entry := []
theorem counted21 : part21.filter CenterDegree.pass = kept21 := by decide +kernel
#print axioms counted21
