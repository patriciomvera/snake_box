module
public import Bound
public theorem checkedBound : SnakeInBox.LongestSnakeInTheBox 7 ≤ 50 := fullBound
#oma_guard proof checkedBound OMA.R_SnakeInBox_snake_small_dimensions_R1.H2
#check checkedBound
#print axioms checkedBound
