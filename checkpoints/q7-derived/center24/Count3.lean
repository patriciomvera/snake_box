import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept3 : List Joint24.Entry := []
theorem counted3 : part3.filter CenterDegree.pass = kept3 := by decide +kernel
#print axioms counted3
