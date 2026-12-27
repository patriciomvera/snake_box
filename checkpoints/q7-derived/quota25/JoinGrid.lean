import Split25
namespace Q6TwoAxis.Mid25
theorem joinGrid {ids ts : List Nat} {l k : List (List N)} {r s : List Nat}
    (a : Segment ids ts l r) (b : Segment ids ts k s) :
    Segment ids ts (l ++ k) (r ++ s) := by
  unfold Segment at *
  rw [List.length_append,List.length_append,List.zip_append a.1,List.all_append,a.1,b.1,a.2,b.2]
  exact ⟨rfl,rfl⟩
#print axioms joinGrid
end Q6TwoAxis.Mid25
