import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept8 : List Joint24.Entry := [(5849734052056432779, 20)]
theorem counted8 : part8.filter CenterDegree.pass = kept8 := by decide +kernel
#print axioms counted8
