import Region
namespace RankBand24
open SFE SPL SPP SFS SnakeForestCert C3Rows C3Rank12
abbrev Row := C3Rank12.Node × List Nat
def sub (e : Row) (i : Nat) :=
  match (next l6 e.1.1)[i]? with
  | none => true
  | some t => (eM l6 12 24 2 t (xS l6 t.x e.1.2)).all e.2.contains
theorem join (e : Row) (h : (next l6 e.1.1).length ≤ 6)
    (p0 : sub e 0 = true) (p1 : sub e 1 = true) (p2 : sub e 2 = true)
    (p3 : sub e 3 = true) (p4 : sub e 4 = true) (p5 : sub e 5 = true) :
    (eM l6 12 24 3 e.1.1 e.1.2).all e.2.contains = true := by
  apply List.all_eq_true.mpr
  intro m hm
  rw [eM] at hm
  split at hm
  · obtain ⟨t,ht,u⟩ := List.mem_flatMap.mp hm
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ht
    have bound : i < (next l6 e.1.1).length := by
      by_contra no
      rw [List.getElem?_eq_none (by omega)] at hi
      contradiction
    have ok : sub e i = true := by
      have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    simp only [sub,hi] at ok
    exact List.all_eq_true.mp ok m u
  · simp at hm
end RankBand24
#print axioms RankBand24.join
