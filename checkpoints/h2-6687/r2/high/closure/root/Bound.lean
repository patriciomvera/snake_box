module
public import ParentCheck
import HighClosed
import LowerCheck

public theorem verifiedH2 : OMA.R_SnakeInBox_snake_small_dimensions_R1.H2 :=
  fromMinimumClasses lowerChecked upperMinimum
#oma_guard proof verifiedH2 OMA.R_SnakeInBox_snake_small_dimensions_R1.H2
#print axioms verifiedH2

public theorem fullBound : SnakeInBox.LongestSnakeInTheBox 7 ≤ 50 := verifiedH2
#check fullBound
#print axioms fullBound
