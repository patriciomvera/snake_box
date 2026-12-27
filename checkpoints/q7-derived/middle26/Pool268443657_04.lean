import Holes
namespace Q6TwoAxis.Pair26
def Pool268443657_04L : List (List N) := [[5, 12, 20, 29], [5, 12, 24, 29], [5, 12, 29, 30], [9, 12, 20, 29], [9, 12, 24, 29], [9, 12, 29, 30], [12, 15, 20, 29], [12, 15, 24, 29], [12, 15, 29, 30]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool268443657_04 : pool 268443657 false 4 = Pool268443657_04L := by decide +kernel
end Q6TwoAxis.Pair26
