import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept17 : List Joint24.Entry := []
theorem counted17 : part17.filter CenterDegree.pass = kept17 := by decide +kernel
#print axioms counted17
