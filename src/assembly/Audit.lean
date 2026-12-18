import Bound
open OMA.R_SnakeInBox_snake_small_dimensions_R1
example : SnakeInBox.LongestSnakeInTheBox 7 ≤ 50 := q7_bound
set_option pp.width 240 in
#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1.q7_bound
