import Holes
namespace Q6TwoAxis.Pair26
def Pool2415919113_04L : List (List N) := [[12, 15, 29, 30], [12, 23, 29, 30], [12, 27, 29, 30], [15, 20, 29, 30], [15, 24, 29, 30], [20, 23, 29, 30], [20, 27, 29, 30], [23, 24, 29, 30], [24, 27, 29, 30]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool2415919113_04 : pool 2415919113 false 4 = Pool2415919113_04L := by decide +kernel
end Q6TwoAxis.Pair26
