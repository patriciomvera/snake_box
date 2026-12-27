import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root264 : State × Nat := (⟨37,5570213128598459392,2314850348591775883,6⟩,5570213059878982656)
def list264 : List Nat := []
theorem cover264 : (collect 15 root264.1 root264.2).all list264.contains = true := by
  decide +kernel
#print axioms cover264
def root265 : State × Nat := (⟨44,5611288683988915200,2305895788456214667,6⟩,5611217147013628928)
def list265 : List Nat := [7569209932974948491]
theorem cover265 : (collect 15 root265.1 root265.2).all list265.contains = true := by
  decide +kernel
#print axioms cover265
def root266 : State × Nat := (⟨41,5611288683988915200,2305880395293425803,6⟩,5611278788384265216)
def list266 : List Nat := []
theorem cover266 : (collect 15 root266.1 root266.2).all list266.contains = true := by
  decide +kernel
#print axioms cover266
def root267 : State × Nat := (⟨37,5611288683988915200,2305878333709123723,6⟩,5611288615269438464)
def list267 : List Nat := [2957506459800473739, 2957576811364782219, 7569192478227857547]
theorem cover267 : (collect 15 root267.1 root267.2).all list267.contains = true := by
  decide +kernel
#print axioms cover267
end C24
