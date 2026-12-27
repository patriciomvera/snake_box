import Subsets
import P40251Closed
import P40252Closed
theorem Higher.checkedP4025 : Higher.Fifth.Done [0, 40, 48, 25] [7, 11, 14, 26, 31, 35, 38] :=
  Higher.Fifth.combine4025 Higher.checkedP40251 Higher.checkedP40252
#print axioms Higher.checkedP4025
