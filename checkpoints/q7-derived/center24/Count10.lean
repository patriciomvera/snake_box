import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept10 : List Joint24.Entry := []
theorem counted10 : part10.filter CenterDegree.pass = kept10 := by decide +kernel
#print axioms counted10
