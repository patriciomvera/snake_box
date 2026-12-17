import NextChoice
import Reduced
namespace Higher
open Q7.Orbit001247 SnakeForestOrbit
def Free (d r : List Nat) (x : Nat) := x ∈ d ∧ x ∉ r

theorem witnessPair (d r : List Nat) (nd : d.Nodup) (size : r.length + 1 < d.length) :
    ∃ x y, Free d r x ∧ Free d r y ∧ x < y := by
  have more (s : List Nat) (lt : s.length < d.length) : ∃ x ∈ d, x ∉ s := by
    apply Classical.byContradiction
    intro no
    have a : d ⊆ s := fun x h => Classical.byContradiction (fun z => no ⟨x,h,z⟩)
    exact Nat.not_lt_of_ge (nd.length_le_of_subset a) lt
  obtain ⟨x,u,l⟩ := more r (by omega)
  obtain ⟨y,v,m⟩ := more (x::r) (by simpa using size)
  simp only [List.mem_cons,not_or] at m
  rcases Nat.lt_or_gt_of_ne m.1 with h|h
  · exact ⟨y,x,⟨v,m.2⟩,⟨u,l⟩,h⟩
  · exact ⟨x,y,⟨u,l⟩,⟨v,m.2⟩,h⟩

theorem pickExtra (k : Nat) (r skip : List Nat)
    (few : (r++skip).length < k ∨
      (r.length+1 < k ∧ ∀ x ∈ skip, ∀ y ∈ skip, x<y →
        adjacent x y = false → Banned k (r++[x,y])))
    (all : ∀ x ∈ nextSlots r, x ∉ skip → Banned k (r++[x])) : Banned k r := by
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
  rcases few with lt|⟨z,cut⟩
  · have := h.distinct.length_le_of_subset small
    rw [h.size] at this
    omega
  obtain ⟨x,y,⟨u,nu⟩,⟨v,nv⟩,xy⟩ := witnessPair d r h.distinct (h.size.symm ▸ z)
  apply cut x ((List.mem_append.mp (small u)).resolve_left nu)
    y ((List.mem_append.mp (small v)).resolve_left nv) xy ((compatible h).2.2.2.1 x u y v) p g e
  intro a ha
  rcases List.mem_append.mp ha with hr|m
  · exact dbl a hr
  simp at m
  rcases m with rfl|rfl
  · exact (h.ports _).mp u
  · exact (h.ports _).mp v
#print axioms pickExtra
