import Holes
namespace Q6TwoAxis.Pair26
def Pool32790_04L : List (List N) := [[0, 3, 5, 6]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool32790_04 : pool 32790 false 4 = Pool32790_04L := by decide +kernel
end Q6TwoAxis.Pair26
