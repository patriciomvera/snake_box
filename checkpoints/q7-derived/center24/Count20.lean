import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept20 : List Joint24.Entry := []
theorem counted20 : part20.filter CenterDegree.pass = kept20 := by decide +kernel
#print axioms counted20
