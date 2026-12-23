import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept15 : List Joint24.Entry := []
theorem counted15 : part15.filter CenterDegree.pass = kept15 := by decide +kernel
#print axioms counted15
