import Subsets
import P40331Closed
import P40332Closed
import P40333Closed
import P40334Closed
theorem Higher.checkedP4033 : Higher.Fifth.Done [0, 40, 48, 33] [7, 11, 25, 31, 34, 38] :=
  Higher.Fifth.combine4033 Higher.checkedP40331 Higher.checkedP40332 Higher.checkedP40333 Higher.checkedP40334
#print axioms Higher.checkedP4033
