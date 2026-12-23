import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept30 : List Joint24.Entry := []
theorem counted30 : part30.filter CenterDegree.pass = kept30 := by decide +kernel
#print axioms counted30
