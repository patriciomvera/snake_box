import RouteUnion
import G9_End
import G129_End
namespace Q6TwoAxis.Mid25
theorem twoSites (d : Nat) (h : d ∈ charts 2) : RoutedChart d 2 := by
  have dd : d = 9 ∨ d = 129 ∨ d = 2147483649 := by
    simpa [charts] using h
  rcases dd with rfl|rfl|rfl
  · exact D9.route9
  · exact D129.route129
  · exact excludedSite
#print axioms twoSites
end Q6TwoAxis.Mid25
