import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept16 : List Joint24.Entry := []
theorem counted16 : part16.filter CenterDegree.pass = kept16 := by decide +kernel
#print axioms counted16
