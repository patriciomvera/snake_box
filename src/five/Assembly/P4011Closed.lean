import Subsets
import P40111Closed
import P40112Closed
theorem Higher.checkedP4011 : Higher.Fifth.Done [0, 40, 48, 11] [7, 13, 19, 21, 31, 55] :=
  Higher.Fifth.combine4011 Higher.checkedP40111 Higher.checkedP40112
#print axioms Higher.checkedP4011
