import ClassD8201
namespace Q6TwoAxis.Pair26.Solo
def SetD8201A0 : List (List N) := [[5, 9, 12], [5, 9, 15], [5, 9, 29], [5, 12, 15], [5, 12, 29], [5, 15, 29], [9, 12, 15], [9, 12, 29], [9, 15, 29], [12, 15, 29]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
theorem SetD8201A : pool 8201 false 3 = SetD8201A0 := by decide +kernel
end Q6TwoAxis.Pair26.Solo
