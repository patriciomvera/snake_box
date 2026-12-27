import PackedMaps
namespace Q6TwoAxis.Mid25
def Segment (ids ts : List Nat) (l : List (List N)) (refs : List Nat) : Prop :=
  l.length = refs.length ∧ (l.zip refs).all (fun a => rowM ids ts a.1 a.2)
instance (ids ts : List Nat) (l : List (List N)) (refs : List Nat) : Decidable (Segment ids ts l refs) := by
  unfold Segment; infer_instance
def grid (l r : List (List N)) := l.flatMap (fun a => r.map (a ++ ·))
theorem together {ids ts : List Nat} {l k rhs : List (List N)} {r s : List Nat}
    (a : Segment ids ts (grid l rhs) r) (b : Segment ids ts (grid k rhs) s) :
    Segment ids ts (grid (l ++ k) rhs) (r ++ s) := by
  unfold Segment grid at *
  rw [List.flatMap_append,List.length_append,List.length_append,List.zip_append a.1,List.all_append,a.1,b.1,a.2,b.2]
  exact ⟨rfl,rfl⟩
end Q6TwoAxis.Mid25
