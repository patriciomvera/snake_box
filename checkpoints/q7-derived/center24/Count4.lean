import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept4 : List Joint24.Entry := []
theorem counted4 : part4.filter CenterDegree.pass = kept4 := by decide +kernel
#print axioms counted4
