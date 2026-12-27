import Census7
namespace Higher.Seven
open Q7.Orbit001247 SnakeForestOrbit
def Done (r : List Nat) (ps : List (Nat × Nat)) :=
  ∀ a ∈ ps, Banned 7 (r ++ [a.1,a.2])
theorem capacity {s t : List Nat} (sub : t ⊆ s) (b : Bool)
    (col : ∀ x ∈ t, odd6 x = b) (big : 2*t.length + 10 < cube.countP (Higher.near t)) :
    Banned 7 s := by
  intro p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  exact Nat.not_lt.mpr (h.cut t (fun x hx => (h.ports x).mpr (dbl x (sub hx))) b col) big
theorem joint {s : List Nat} (big : 2*s.length + 19 < cube.countP (Higher.near s)) :
    Banned 7 s := by
  intro p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  have a := h.union s (fun x hx => (h.ports x).mpr (dbl x hx))
  have b := h.split (near s)
  have c := h.capacity.1
  have u := List.countP_le_length (l := emptyCols w) (p := near s)
  omega
def options (l : List Nat) (x : Nat) :=
  l.filter fun y => decide (x < y) && !(adjacent x y)
theorem pairs {s l : List Nat}
    (h : ∀ x ∈ l, ∀ y ∈ options l x, Banned 7 (s++[x,y])) :
    ∀ x ∈ l, ∀ y ∈ l, x<y → adjacent x y = false → Banned 7 (s++[x,y]) := by
  intro x hx y hy lt a
  exact h x hx y (List.mem_filter.mpr ⟨hy,by simp [lt,a]⟩)
#print axioms capacity
#print axioms joint
