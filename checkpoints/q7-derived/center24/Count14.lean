import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept14 : List Joint24.Entry := []
theorem counted14 : part14.filter CenterDegree.pass = kept14 := by decide +kernel
#print axioms counted14
