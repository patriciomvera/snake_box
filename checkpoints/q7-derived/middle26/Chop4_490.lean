import Chop
namespace Q6TwoAxis.Pair26
def Chop4_490L : List (List N) := [[23, 24, 27, 29], [23, 24, 27, 30], [23, 24, 29, 30], [23, 27, 29, 30], [24, 27, 29, 30]]
def Chop4_490R : List Nat := [35, 35, 41, 35, 35, 35, 41, 35, 35, 35, 41, 35, 33, 33, 33, 38, 33, 33, 33, 38, 33, 33, 38, 33, 21, 21, 21, 47, 21, 21, 21, 47, 21, 47, 21, 21, 35, 35, 41, 38, 35, 35, 41, 38, 35, 33, 21, 35, 0, 1, 2, 3, 31, 35, 30, 36, 30, 36, 31, 35]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
theorem Chop4_490 : Block ids105 ts105 (Chop4_490L.flatMap fun l => Pool105_15L.map (l ++ ·)) Chop4_490R := by decide +kernel
end Q6TwoAxis.Pair26
