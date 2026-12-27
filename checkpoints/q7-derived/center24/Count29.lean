import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept29 : List Joint24.Entry := []
theorem counted29 : part29.filter CenterDegree.pass = kept29 := by decide +kernel
#print axioms counted29
