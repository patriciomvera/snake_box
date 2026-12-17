import PickExtra
namespace Higher.Fifth
open Q7.Orbit001247
def Done (r xs : List Nat) := ∀ x ∈ xs, Banned 5 (r ++ [x])
theorem capacity {s t : List Nat} (sub : t ⊆ s) (b : Bool)
    (col : ∀ x ∈ t, odd6 x = b) (big : 2*t.length + 9 < cube.countP (Higher.near t)) :
    Banned 5 s := by
  intro p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  exact Nat.not_lt.mpr (h.cut t (fun x hx => (h.ports x).mpr (dbl x (sub hx))) b col) big
#print axioms capacity
