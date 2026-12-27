import Holes
namespace Q6TwoAxis.Pair26
def Pool2105353_04L : List (List N) := [[5, 9, 17, 29], [5, 9, 20, 29], [5, 9, 23, 29], [5, 12, 17, 29], [5, 12, 20, 29], [5, 12, 23, 29], [5, 15, 17, 29], [5, 15, 20, 29], [5, 15, 23, 29]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool2105353_04 : pool 2105353 false 4 = Pool2105353_04L := by decide +kernel
end Q6TwoAxis.Pair26
