import Cover
namespace Higher.Seven
def dropped (r l : List Nat) := (nextSlots r).filter (fun x => !l.contains x)
theorem lift {s l : List Nat} (lt : s.length+1 < 7)
    (f : ∀ x ∈ l, ∀ y ∈ options l x, Banned 7 (s++[x,y]))
    (g : ∀ x ∈ dropped s l, Banned 7 (s++[x])) : Banned 7 s := by
  apply pickExtra 7 s l (.inr ⟨lt,pairs f⟩)
  intro x hx no
  exact g x (List.mem_filter.mpr ⟨hx,by simp [no]⟩)
