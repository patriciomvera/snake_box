import Ledger
namespace Higher
open Q7.Orbit001247 SnakeForestOrbit
def nextSlots (r : List Nat) := cube.filter (fun x => !r.contains x && !(r.any (fun y => adjacent y x)))
theorem pick7 (r skip : List Nat) (few : (r++skip).length < 7)
    (all : ∀ x ∈ nextSlots r, x ∉ skip → Banned 7 (r++[x])) : Banned 7 r := by
  intro p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  have sub : r ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have small : d ⊆ r++skip := by
    intro x hx
    by_cases a : x ∈ r
    · exact List.mem_append.mpr (.inl a)
    by_cases b : x ∈ skip
    · exact List.mem_append.mpr (.inr b)
    have no : r.any (fun y => adjacent y x) = false := by
      apply Bool.eq_false_iff.mpr
      intro test
      obtain ⟨y,hy,ay⟩ := List.any_eq_true.mp test
      rw [(compatible h).2.2.2.1 y (sub hy) x hx] at ay
      exact Bool.false_ne_true ay
    have m : x ∈ nextSlots r := List.mem_filter.mpr ⟨List.mem_range.mpr
      ((compatible h).2.2.1 x hx),by simp [no,a]⟩
    exfalso
    apply all x m b p g e
    intro y hy
    rcases List.mem_append.mp hy with h1|h2
    · exact dbl y h1
    · rw [List.mem_singleton.mp h2]
      exact (h.ports x).mp hx
  have := h.distinct.length_le_of_subset small
  rw [h.size] at this
  omega
#print axioms pick7
