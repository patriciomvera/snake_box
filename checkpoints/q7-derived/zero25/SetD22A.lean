import ClassD22
namespace Q6TwoAxis.Pair26.Solo
def SetD22A0 : List (List N) := [[0, 3, 5, 6, 9], [0, 3, 5, 6, 10], [0, 3, 5, 6, 12], [0, 3, 5, 6, 15]]
def SetD22A1 : List (List N) := [[0, 3, 5, 6, 17], [0, 3, 5, 6, 18], [0, 3, 5, 6, 20], [0, 3, 5, 6, 23]]
def SetD22A2 : List (List N) := [[0, 3, 5, 6, 24], [0, 3, 5, 6, 27], [0, 3, 5, 6, 29], [0, 3, 5, 6, 30]]
def SetD22A3 : List (List N) := [[0, 3, 5, 10, 12], [0, 3, 5, 10, 20], [0, 3, 5, 12, 18], [0, 3, 5, 18, 20]]
def SetD22A4 : List (List N) := [[0, 3, 6, 9, 12], [0, 3, 6, 9, 20], [0, 3, 6, 12, 17], [0, 3, 6, 17, 20]]
def SetD22A5 : List (List N) := [[0, 5, 6, 9, 10], [0, 5, 6, 9, 18], [0, 5, 6, 10, 17], [0, 5, 6, 17, 18]]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
theorem SetD22A : pool 22 false 5 = SetD22A0 ++ SetD22A1 ++ SetD22A2 ++ SetD22A3 ++ SetD22A4 ++ SetD22A5 := by decide +kernel
end Q6TwoAxis.Pair26.Solo
