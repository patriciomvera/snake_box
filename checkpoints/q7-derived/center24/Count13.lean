import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept13 : List Joint24.Entry := []
theorem counted13 : part13.filter CenterDegree.pass = kept13 := by decide +kernel
#print axioms counted13
