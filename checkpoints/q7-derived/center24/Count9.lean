import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept9 : List Joint24.Entry := [(5885199899121975435, 20)]
theorem counted9 : part9.filter CenterDegree.pass = kept9 := by decide +kernel
#print axioms counted9
