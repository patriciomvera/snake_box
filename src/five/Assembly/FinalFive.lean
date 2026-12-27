import Done409
import Done4033
import FiveJoin
import Subsets
import P1231Closed
import P1221Closed
import P127Closed
import P409Closed
import P40331Closed
import P40332Closed
import P40333Closed
import P40334Closed
import P40251Closed
import P40252Closed
import P40351Closed
import P40352Closed
import P40353Closed
import P40111Closed
import P40112Closed
import P407Closed

namespace Higher
theorem root4025 : Banned 5 [0, 40, 48, 25] :=
  Fifth.cover4025 root409 root4033 (Fifth.combine4025 checkedP40251 checkedP40252)
#print axioms root4025

theorem root4035 : Banned 5 [0, 40, 48, 35] :=
  Fifth.cover4035 root409 root4025 root4033 (Fifth.combine4035 checkedP40351 checkedP40352 checkedP40353)
#print axioms root4035

theorem root4011 : Banned 5 [0, 40, 48, 11] :=
  Fifth.cover4011 root409 root4035 root4025 root4033 (Fifth.combine4011 checkedP40111 checkedP40112)
#print axioms root4011

theorem root407 : Banned 5 [0, 40, 48, 7] :=
  Fifth.cover407 root409 root4011 root4025 root4033 root4035 checkedP407
#print axioms root407

theorem five_crossings_impossible : ¬ SnakeAllCrossings.CaseWitness 5 :=
  fiveOfGroups
    checkedP1231
    checkedP1221
    checkedP127
    checkedP409
    (Fifth.combine4033 checkedP40331 checkedP40332 checkedP40333 checkedP40334)
    (Fifth.combine4025 checkedP40251 checkedP40252)
    (Fifth.combine4035 checkedP40351 checkedP40352 checkedP40353)
    (Fifth.combine4011 checkedP40111 checkedP40112)
    checkedP407
#print axioms five_crossings_impossible
end Higher
