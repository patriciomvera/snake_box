import FastSplit
namespace C24.Fast
open C3Rank12 SnakeForestExtremalFast SnakeForestSearch SnakePairProgram SnakePairLiteral SnakeForestCert
def Good (k : Nat) (v : C3Rank12.Node) (xs : List Nat) :=
  (scan k v.1 v.2).all xs.contains = true

theorem branch {k : Nat} {v : C3Rank12.Node} {xs : List Nat}
    (here : (extremalMasks literal6 (k+1) 24 0 v.1 v.2).all xs.contains = true)
    (kids : ∀ w ∈ front 1 v, Good k w xs) : Good (k+1) v xs := by
  unfold Good
  rw [scan]
  dsimp only
  split
  · rw [List.all_append, Bool.and_eq_true]
    constructor
    · split
      · exact here
      · rfl
    · apply List.all_eq_true.mpr
      intro m hm
      obtain ⟨t,ht,hit⟩ := List.mem_flatMap.mp hm
      have step := kids (t,excludeSite literal6 t.x v.2)
        (by rw [front]; exact List.mem_flatMap.mpr ⟨t,ht,by rw [front]; exact List.mem_cons_self⟩)
      exact List.all_eq_true.mp step m hit
  · rfl
#print axioms branch
end C24.Fast
