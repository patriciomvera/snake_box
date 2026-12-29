import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Conditional transport only. No sibling module is imported.
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem transportH2 (h3 : H3) (h4 : H4) : H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  dsimp only
  intro _hn h64
  let T : Fin 64 → Fin 64 := fun x =>
    ⟨(x.val % 16 + (1 - x.val / 32) * 16 + (1 - x.val / 16 % 2) * 32) % 64,
      Nat.mod_lt _ (by decide)⟩
  have inv : ∀ x, T (T x) = x := by unfold T; decide
  have ti : Function.Injective T := fun x y h => (inv x).symm.trans ((congrArg T h).trans (inv y))
  have iso : ∀ x y : Fin 64,
      [1,2,4,8,16,32].contains ((T x).val ^^^ (T y).val) =
      [1,2,4,8,16,32].contains (x.val ^^^ y.val) := by
    unfold T
    decide
  have ports : ∀ x : Fin 64, (T x).val ∈ ([0,42,44,48] : List Nat) ↔
      x.val ∈ ([0,42,44,48] : List Nat) := by unfold T; decide
  let q : Fin 52 → Bool × Fin 64 := fun i => ((z i).1,T (z i).2)
  have iq : Function.Injective q := by
    intro i j h
    exact inj (Prod.ext (congrArg Prod.fst h) (ti (congrArg Prod.snd h)))
  have aq : ∀ i j, ((q i).1=(q j).1 ∧ [1,2,4,8,16,32].contains ((q i).2.val ^^^ (q j).2.val)) ∨
      ((q i).1≠(q j).1 ∧ (q i).2=(q j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val := by
    intro i j
    simp only [q, iso, ti.eq_iff]
    exact adj i j
  have pq : ∀ w, w ∈ [(q ⟨a,by omega⟩).2.val,(q ⟨a+1+b+1,by omega⟩).2.val,
      (q ⟨a+1+b+1+c,by omega⟩).2.val,(q ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔
      w ∈ ([0,42,44,48] : List Nat) := by
    intro w
    by_cases hw : w < 64
    · let u : Fin 64 := ⟨w,hw⟩
      have cv (v : Fin 64) : w = (T v).val ↔ (T u).val = v.val := by
        change u.val = (T v).val ↔ (T u).val = v.val
        rw [Fin.val_inj, Fin.val_inj]
        exact ⟨fun h => (congrArg T h).trans (inv v), fun h => (inv u).symm.trans (congrArg T h)⟩
      refine Iff.trans ?_ ((he (T u).val).trans (ports u))
      simp only [q, List.mem_cons, cv, List.not_mem_nil]
    · have ne (x : Fin 64) : w ≠ x.val := by omega
      simp [ne, show w ≠ 0 by omega, show w ≠ 42 by omega, show w ≠ 44 by omega, show w ≠ 48 by omega]
  have h16 : ∃ i, (q i).2.val=15 ∧ (if (q i).1=(q 0).1 then 0 else 1 : Nat)=0 := by
    change ∃ i, (z i).2.val=63 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at h64
    obtain ⟨i, hi, hl⟩ := h64
    refine ⟨i, ?_, hl⟩
    change (T (z i).2).val = 15
    exact congrArg (fun v => (T v).val) (show (z i).2 = (63 : Fin 64) from Fin.ext hi)
  by_cases hp : ∃ i, (q i).2.val=13 ∧ (if (q i).1=(q 0).1 then 0 else 1 : Nat)=1
  · exact h4 q iq aq a b c d e len hb hc hd sh pq h16 hp
  · exact h3 q iq aq a b c d e len hb hc hd sh pq h16 hp

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
