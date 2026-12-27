import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept27 : List Joint24.Entry := []
theorem counted27 : part27.filter CenterDegree.pass = kept27 := by decide +kernel
#print axioms counted27
