import AxisAdapter
import FinalFive
import FinishSix
import FinalSeven

-- For a separate native environment with all three banks. Not executed here.
theorem upperMinimum : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H2 :=
  AxisAdapter.high Higher.five_crossings_impossible
    Higher.six_crossings_impossible Higher.seven_crossings_impossible
#oma_guard proof upperMinimum OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H2
#check upperMinimum
#print axioms upperMinimum
