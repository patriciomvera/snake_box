import Holes
namespace Q6TwoAxis.Pair26
def Pool24585_04L : List (List N) := [[5, 6, 12, 15], [5, 10, 12, 15], [5, 12, 15, 30], [6, 9, 12, 15], [6, 12, 15, 29], [9, 10, 12, 15], [9, 12, 15, 30], [10, 12, 15, 29], [12, 15, 29, 30]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool24585_04 : pool 24585 false 4 = Pool24585_04L := by decide +kernel
end Q6TwoAxis.Pair26
