import Side
import Frame
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26 Cert26.L
theorem pinTable : ∀ i : Fin 64, host.testBit i.val →
    (deg host i.val = 1 → i.val = 52 ∨ i.val = 56) := by decide +kernel

theorem pinsHeavy (z : X) (hz : ordered 27 z) (f : Word → Nat) (hf : Iso f)
    (hm : ∀ a, host.testBit (f a) = true ↔ ∃ i, z i = a) :
    ((f (z 0) = 52 ∧ f (z 26) = 56) ∨ (f (z 0) = 56 ∧ f (z 26) = 52)) := by
  let w := f ∘ z
  have hit (i) : host.testBit (w i) := (hm _).mpr ⟨i,rfl⟩
  have cover (a) (ha : host.testBit a) : ∃ i, w i = a := by
    have nd := (List.nodup_finRange 27).map (hf.inj.comp hz.1)
    have sub : (List.finRange 27).map w ⊆ Cert26.bits host := by
      intro x h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _),hit i⟩
    have eq : ((List.finRange 27).map w).length = (Cert26.bits host).length := by rw [List.length_map]; decide +kernel
    have bd : a < 64 := by
      by_contra! l
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : host < 2^64) (Nat.pow_le_pow_right (by decide) l))
      simp [this] at ha
    have h : a ∈ Cert26.bits host := List.mem_filter.mpr ⟨List.mem_range.mpr bd,ha⟩
    by_contra no
    have no' : a ∉ (List.finRange 27).map w := fun e => no (by simpa using e)
    have n : (a :: (List.finRange 27).map w).Nodup := List.nodup_cons.mpr ⟨no',nd⟩
    have big := n.length_le_of_subset (show a :: (List.finRange 27).map w ⊆ Cert26.bits host by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hh
      · exact h
      · exact sub hh)
    simp only [List.length_cons] at big; omega
  have iff (i : Fin 27) (a : Nat) :
      a ∈ (Cert26.adj (w i)).filter host.testBit ↔ ∃ j, seq 27 i j ∧ w j = a := by
    rw [List.mem_filter]
    constructor
    · rintro ⟨e,t⟩
      obtain ⟨j,rfl⟩ := cover _ t
      exact ⟨j,(hz.2 _ _).mp ((hf.link _ _).mp e),rfl⟩
    · rintro ⟨j,e,rfl⟩
      exact ⟨(hf.link _ _).mpr ((hz.2 _ _).mpr e),hit j⟩
  have n : ∀ i : Fin 64, (Cert26.adj i.val).Nodup := by decide +kernel
  have one (i j : Fin 27) (e : ∀ k, seq 27 i k ↔ k = j) : w i = 52 ∨ w i = 56 := by
    apply (pinTable ⟨_,hf.bd _⟩ (hit i))
    exact lengths ((n ⟨_,hf.bd _⟩).filter host.testBit) (List.nodup_singleton (w j)) (by
      intro x; exact (iff i x).trans (by simp [e,eq_comm]))
  have a := one 0 1 (by intro k; unfold seq; omega)
  have b := one 26 25 (by intro k; unfold seq; omega)
  have ne : w 0 ≠ w 26 := (hf.inj.comp hz.1).ne (by decide)
  exact show (w 0 = 52 ∧ w 26 = 56) ∨ (w 0 = 56 ∧ w 26 = 52) by omega
end Q6TwoAxis.Pair26
end
