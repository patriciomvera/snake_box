import Holes
namespace Q6TwoAxis.Pair26
def Pool16777238_04L : List (List N) := [[0, 3, 5, 6]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool16777238_04 : pool 16777238 false 4 = Pool16777238_04L := by decide +kernel
end Q6TwoAxis.Pair26
