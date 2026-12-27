import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept6 : List Joint24.Entry := [(15177146636121190539, 18), (15177146636121198731, 18)]
theorem counted6 : part6.filter CenterDegree.pass = kept6 := by decide +kernel
#print axioms counted6
