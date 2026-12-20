import AxisAdapter
import ThreeClosed
import Q7TwoCrossingsFinal
open SnakeAllCrossings
theorem low_from_four (c4 : ¬ CaseWitness 4) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H1 :=
  AxisAdapter.low two_crossings_impossible Q7Extend.three_crossings_impossible c4
#check low_from_four
#print axioms low_from_four
