import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept12 : List Joint24.Entry := []
theorem counted12 : part12.filter CenterDegree.pass = kept12 := by decide +kernel
#print axioms counted12
