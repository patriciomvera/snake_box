import Holes
namespace Q6TwoAxis.Pair26
def Pool105_14L : List (List N) := [[1, 2, 4, 7]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool105_14 : pool 105 true 4 = Pool105_14L := by decide +kernel
end Q6TwoAxis.Pair26
