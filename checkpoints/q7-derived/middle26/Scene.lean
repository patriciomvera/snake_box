import Pins
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26 Cert26.L

def touch (b : Nat) (i : Fin 27) (j : Fin 25) :=
  (i.val = 0 ∧ j.val = b) ∨ (i.val = 26 ∧ j.val = b+1)

def hiMask (m : Nat) := ((2^64-1) ^^^ host) ||| m

theorem sceneFit (b : Nat) (bb : b ≤ 23)
    (z : X)  (y : Fin 25 → Word) (hy : Function.Injective y)
    (ey : ∀ i j, edge6 (y i) (y j) ↔ along b i j)
    (meet : ∀ i j, z i = y j ↔ touch b i j)
    (f : Word → Nat) (hf : Iso f) (hm : ∀ a, host.testBit (f a) = true ↔ ∃ i, z i = a)
    (m : Nat)
    (pin : ∀ i, m.testBit i = true ↔ i=f (z 0) ∨ i=f (z 26)) :
    Fits (light (f ∘ y)) m (hiMask m) := by
  let t := f ∘ y
  have eq (i j) : t j = f (z i) ↔ touch b i j := by
    rw [←meet,←hf.inj.eq_iff,eq_comm]
    rfl
  have p (j) : m.testBit (t j) = true ↔ mark b j := by
    rw [pin,eq,eq]
    unfold touch mark
    omega
  constructor
  · intro i h
    apply decide_eq_true
    rw [pin] at h
    rcases h with h|h
    · exact ⟨⟨b,by omega⟩,((eq 0 _).mpr (by unfold touch; dsimp; omega)).trans h.symm⟩
    · exact ⟨⟨b+1,by omega⟩,((eq 26 _).mpr (by unfold touch; dsimp; omega)).trans h.symm⟩
  · intro i h
    obtain ⟨j,rfl⟩ := of_decide_eq_true h
    change (((2^64-1) ^^^ host) ||| m).testBit (f (y j)) = true
    rw [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true (hf.bd _)]
    cases he : host.testBit (f (y j))
    · rfl
    obtain ⟨i,hi⟩ := (hm _).mp he
    have a := (meet i j).mp hi
    exact Bool.or_eq_true_iff.mpr (.inr ((p j).mpr (by unfold touch at a; unfold mark; omega)))

theorem scene (cap : Cap) (b : Nat) (bb : b ≤ 23)
    (z : X) (hz : ordered 27 z) (y : Fin 25 → Word) (hy : Function.Injective y)
    (ey : ∀ i j, edge6 (y i) (y j) ↔ along b i j)
    (meet : ∀ i j, z i = y j ↔ touch b i j)
    (cut : ∀ {v : Nat → Bool} {a c : Nat}, Valid 76561193665298432 v a c →
      Fits v 76561193665298432 (hiMask 76561193665298432) → False) : False := by
  obtain ⟨f,hf,hm⟩ := classify26 cap z hz
  have ends := pinsHeavy z hz f hf hm
  let m : Nat := 76561193665298432
  have pin (i : Nat) : m.testBit i = true ↔ i=f (z 0) ∨ i=f (z 26) := by
    have aux : m.testBit i = true ↔ i=52 ∨ i=56 := by
      by_cases h : i < 64
      · have checked : ∀ j : Fin 64, m.testBit j.val = true ↔ j.val=52 ∨ j.val=56 := by unfold m; decide +kernel
        exact checked ⟨i,h⟩
      have lt : m < 2^i := lt_of_lt_of_le (by decide : 76561193665298432 < 2^64) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow lt]
      simp; omega
    rw [aux]; omega
  let t := f ∘ y
  have eq (i j) : t j = f (z i) ↔ touch b i j := by
    rw [←meet,←hf.inj.eq_iff,eq_comm]
    rfl
  have p (j) : m.testBit (t j) = true ↔ mark b j := by
    rw [pin,eq,eq]
    unfold touch mark
    omega
  have valid := good t b m bb (hf.inj.comp hy) (fun i => hf.bd _) (fun i j => (hf.link _ _).trans (ey _ _)) p
  exact cut valid (sceneFit b bb z y hy ey meet f hf hm m pin)

theorem upper (m : Nat) (hm : m < 2^64) (i : Nat) (hi : 64 ≤ i) : m.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hi))

end Q6TwoAxis.Pair26
end
