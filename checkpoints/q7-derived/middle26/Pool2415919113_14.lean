import Holes
namespace Q6TwoAxis.Pair26
def Pool2415919113_14L : List (List N) := [[1, 2, 4, 7], [1, 2, 4, 11], [1, 2, 4, 19], [1, 2, 7, 8], [1, 2, 7, 16], [1, 2, 8, 11], [1, 2, 8, 19], [1, 2, 11, 16], [1, 2, 16, 19]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool2415919113_14 : pool 2415919113 true 4 = Pool2415919113_14L := by decide +kernel
end Q6TwoAxis.Pair26
