import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept31 : List Joint24.Entry := [(14439428141183193227, 48), (14439428141703286923, 48)]
theorem counted31 : part31.filter CenterDegree.pass = kept31 := by decide +kernel
#print axioms counted31
