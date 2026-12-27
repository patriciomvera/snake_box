import FiveJoin
import P1231Closed
import P1221Closed
import P127Closed
import P409Closed
import P4033Closed
import P4025Closed
import P4035Closed
import P4011Closed
import P407Closed
namespace Higher
theorem five_crossings_impossible : ¬ SnakeAllCrossings.CaseWitness 5 :=
  fiveOfGroups checkedP1231 checkedP1221 checkedP127 checkedP409 checkedP4033 checkedP4025 checkedP4035 checkedP4011 checkedP407
#print axioms five_crossings_impossible
