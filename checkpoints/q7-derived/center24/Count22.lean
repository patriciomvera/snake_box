import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept22 : List Joint24.Entry := []
theorem counted22 : part22.filter CenterDegree.pass = kept22 := by decide +kernel
#print axioms counted22
