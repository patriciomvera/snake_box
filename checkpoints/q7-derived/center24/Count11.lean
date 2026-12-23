import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept11 : List Joint24.Entry := [(6416620601073762443, 24), (6423375948572557451, 24), (7578515218998009995, 24)]
theorem counted11 : part11.filter CenterDegree.pass = kept11 := by decide +kernel
#print axioms counted11
