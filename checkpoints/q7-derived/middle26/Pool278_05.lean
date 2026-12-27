import Holes
namespace Q6TwoAxis.Pair26
def Pool278_05L : List (List N) := [[0, 3, 5, 10, 12], [0, 3, 6, 9, 12], [0, 5, 6, 9, 10]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 120000000 in
theorem Pool278_05 : pool 278 false 5 = Pool278_05L := by decide +kernel
end Q6TwoAxis.Pair26
