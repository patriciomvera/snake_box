import ClassD268435465
namespace Q6TwoAxis.Pair26.Solo
def SetD268435465A0 : List (List N) := [[12, 20, 24], [12, 20, 29], [12, 20, 30], [12, 24, 29], [12, 24, 30], [12, 29, 30], [20, 24, 29], [20, 24, 30], [20, 29, 30], [24, 29, 30]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
theorem SetD268435465A : pool 268435465 false 3 = SetD268435465A0 := by decide +kernel
end Q6TwoAxis.Pair26.Solo
