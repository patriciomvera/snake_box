import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept5 : List Joint24.Entry := [(5307575106929991819, 18)]
theorem counted5 : part5.filter CenterDegree.pass = kept5 := by decide +kernel
#print axioms counted5
