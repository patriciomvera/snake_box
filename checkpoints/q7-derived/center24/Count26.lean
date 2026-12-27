import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept26 : List Joint24.Entry := []
theorem counted26 : part26.filter CenterDegree.pass = kept26 := by decide +kernel
#print axioms counted26
