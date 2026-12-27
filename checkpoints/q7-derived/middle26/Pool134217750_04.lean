import Holes
namespace Q6TwoAxis.Pair26
def Pool134217750_04L : List (List N) := [[0, 3, 5, 6]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool134217750_04 : pool 134217750 false 4 = Pool134217750_04L := by decide +kernel
end Q6TwoAxis.Pair26
