import BoardTarget
import Q7TwoCrossingsFinal
import ThreeClosed
import Four
import FinalFive
import FinishSix
import FinalSeven

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1

theorem q7_bound : H2 :=
  H2_of_exclusions two_crossings_impossible Q7Extend.three_crossings_impossible
    Census.four_crossings_impossible Higher.five_crossings_impossible
    Higher.six_crossings_impossible Higher.seven_crossings_impossible

end OMA.R_SnakeInBox_snake_small_dimensions_R1
