import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept1 : List Joint24.Entry := [(9479063949368657035, 10), (10631985453958726795, 10)]
theorem counted1 : part1.filter CenterDegree.pass = kept1 := by decide +kernel
#print axioms counted1
