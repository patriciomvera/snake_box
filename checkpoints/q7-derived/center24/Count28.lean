import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept28 : List Joint24.Entry := []
theorem counted28 : part28.filter CenterDegree.pass = kept28 := by decide +kernel
#print axioms counted28
