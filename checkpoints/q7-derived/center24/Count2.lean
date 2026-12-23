import DegreeWitness
import Residual
open CenterDegree
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def kept2 : List Joint24.Entry := [(192607433021231243, 12), (192615129602625675, 12)]
theorem counted2 : part2.filter CenterDegree.pass = kept2 := by decide +kernel
#print axioms counted2
