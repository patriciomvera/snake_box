import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root304 : State × Nat := (⟨52,228345699072480256,13857576055566532747,6⟩,219056956120503296)
def list304 : List Nat := []
theorem cover304 : (collect 15 root304.1 root304.2).all list304.contains = true := by
  decide +kernel
#print axioms cover304
def root305 : State × Nat := (⟨50,228345699072480256,13854198355846004875,6⟩,225812407101953024)
def list305 : List Nat := []
theorem cover305 : (collect 15 root305.1 root305.2).all list305.contains = true := by
  decide +kernel
#print axioms cover305
def root306 : State × Nat := (⟨38,228345699072480256,13853072730817069195,6⟩,228345613173134336)
def list306 : List Nat := [13935015003447137419, 13935041340186596491, 13935050136027959435, 13935050136279617675, 13935050187819222155, 14078549786822481035, 14078567241569571979, 14078576123561940107, 14078593578309031051]
theorem cover306 : (collect 15 root306.1 root306.2).all list306.contains = true := by
  decide +kernel
#print axioms cover306
def root307 : State × Nat := (⟨22,228345699072480256,13853072455943356555,6⟩,228345699071169536)
def list307 : List Nat := [14078567104133764235]
theorem cover307 : (collect 15 root307.1 root307.2).all list307.contains = true := by
  decide +kernel
#print axioms cover307
end C24
