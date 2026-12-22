import JoinGrid
namespace Q6TwoAxis.Mid25
theorem joinRight {ids ts : List Nat} {l r s : List (List N)} {i j : List Nat}
    (a : Segment ids ts (grid l r) i) (b : Segment ids ts (grid l s) j) (hl : l.length = 1) :
    Segment ids ts (grid l (r ++ s)) (i ++ j) := by
  have e : grid l (r ++ s) = grid l r ++ grid l s := by
    obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hl
    simp [hx,grid]
  rw [e]
  exact joinGrid a b
#print axioms joinRight
end Q6TwoAxis.Mid25
