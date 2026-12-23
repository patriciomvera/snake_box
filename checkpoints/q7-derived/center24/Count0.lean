import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept0 : List Joint24.Entry := []
theorem counted0 : part0.filter CenterDegree.pass = kept0 := by decide +kernel
#print axioms counted0
