import ChartApplication
import G1_End
import G22_End
import G8201_End
import G268435465_End
import G134217750_End
import G268443657_End

namespace Q6TwoAxis.Mid25
theorem completedCharts (hc : SnakeInBox.LongestSnakeInTheBox 5 ≤ 13) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H1 :=
  chartApplication hc D1.route1 D22.route22 D8201.route8201
    D268435465.route268435465 D134217750.route134217750 D268443657.route268443657
#print axioms completedCharts
end Q6TwoAxis.Mid25
