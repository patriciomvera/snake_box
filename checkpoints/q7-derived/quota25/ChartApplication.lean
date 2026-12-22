import ExactAssembly25
import TwoSites
import Seal278
import GridEnd
import G105_End
import G16777238_End
import G24585_End
import G32790_End
import G2105353_End

namespace Q6TwoAxis.Mid25
theorem chartApplication
    (hc : SnakeInBox.LongestSnakeInTheBox 5 ≤ 13)
    (one : RoutedChart 1 1)
    (a : RoutedChart 22 3)
    (b : RoutedChart 8201 3)
    (c : RoutedChart 268435465 3)
    (x : RoutedChart 134217750 4)
    (y : RoutedChart 268443657 4) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H1 := by
  apply assemble25 hc
  intro k lo hi d hd
  have cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · simp [charts] at hd
    subst d
    exact one
  · exact twoSites d hd
  · simp [charts] at hd
    rcases hd with rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
  · simp [charts,charts4] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact route278
    · exact D105.route105
    · exact D32790.route32790
    · exact D16777238.route16777238
    · exact x
    · exact D24585.route24585
    · exact D2105353.route2105353
    · exact y
    · exact route2415919113
#print axioms chartApplication
end Q6TwoAxis.Mid25
