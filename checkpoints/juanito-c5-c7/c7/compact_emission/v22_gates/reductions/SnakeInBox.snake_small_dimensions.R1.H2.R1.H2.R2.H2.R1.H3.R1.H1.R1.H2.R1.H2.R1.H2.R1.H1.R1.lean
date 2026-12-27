import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
def H1 : Prop :=
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ ([0,36,40,48,33,31,34]:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → False
def H2 : Prop :=
∀ ls ∈ ([[0,60,12,48,21,22,25],[0,60,12,48,21,25,37]] : List (List Nat)), ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ (ls:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → False
def H3 : Prop :=
let groups : List (List Nat × List Nat) := [([0,24,40,48,7],[590,593,595,598,607,631,633,635,638,717,723,725,735,759,761,763,764,2031,3710]),([0,24,40,48,9],[913,915,918,1121,1123,1237,1238,1251,1253,1254,1446]),([0,24,40,48,11],[846,851,1251]),([0,36,40,48,7],[717,723,725,735,737,739,751,759,846,853,854,857,860,863,865,867,1631,1633,1634,1823,2017,2019,2043,2146,2299]),([0,36,40,48,13],[917,924,927,1369,1372,1375,1377,1436,1439,1823,2017]),([0,20,40,48,7],[716,717,723,729,735,759,764,793,799,803,805,815,827,828,829,846,851,857,863,867,869,870,879,887,892,893,1241,1247,1251,1253,1263,1271,1275,1631,1660,2019,2021,2031,2039,2043,2045,2277,2287,2295,2406,2415,2423,2428,2429,3063,3068,3069]),([0,20,40,48,13],[921,927,956,957,1241,1247,1626,1631,1637,1647,1660,1661,1695,1724,2031,2045,2046]),([0,20,40,48,19],[1626,1631,1635,2019,2031]),([0,20,40,48,25],[794,805,806,828,1695,2031]),([0,60,12,48,7],[723,725,759,1237,1241,1247,1263,1366,1369,1381,1382,1399])]
∀ (b : List Nat) (cs : List Nat), (b,cs) ∈ groups → ∀ k ∈ cs,
  ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ b ++ [k/64,k%64] ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → False
theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1
  dsimp only
  intro b cs hb k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with e|e|e|e|e|e|e|e|e|e|e|e
  all_goals have eb := (Prod.mk.inj e).1; have ecs := (Prod.mk.inj e).2; subst b; subst cs
  all_goals first
    | exact h3 _ _ (by decide) k hk
    | simp only [List.mem_singleton] at hk; subst k; exact h1
    | simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl
      · exact h2 _ (by decide)
      · exact h2 _ (by decide)

-- Shared theorem-only certified replay soundness lemmas (over built-in Nat; no extra defs/inductives).
-- Reused transitively by all descendant group proofs.
theorem replay_lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

theorem replay_evenMaskSmall_even (n : Nat) : ∀ k, ((4 ^ n - 1) / 3).testBit k = true → k % 2 = 0 := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  have hsucc : ∀ t, (4 ^ (t + 1) - 1) / 3 = 1 + 4 * ((4 ^ t - 1) / 3) := by
    intro t
    have h4 : 4 ^ (t + 1) = 4 * 4 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    have hge : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by decide)
    obtain ⟨q, hq⟩ := hdiv t
    omega
  induction n with
  | zero => intro k hk; simp at hk
  | succ n ih =>
    intro k hk
    rw [hsucc n] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * ((4 ^ n - 1) / 3)).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * ((4 ^ n - 1) / 3)) / 2 = 2 * ((4 ^ n - 1) / 3) := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * ((4 ^ n - 1) / 3)) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv2 : (1 + 4 * ((4 ^ n - 1) / 3)) / 2 / 2 = (4 ^ n - 1) / 3 := by omega
      rw [hdiv2] at hk
      have := ih k hk
      omega

theorem replay_or_sat {f : Nat → Bool} {x y : Nat}
    (a : ∃ i, x.testBit i = true ∧ f (i / 2) = (i % 2 == 1)) :
    ∃ i, (x ||| y).testBit i = true ∧ f (i / 2) = (i % 2 == 1) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem replay_resolve_sat {f : Nat → Bool} {x y : Nat}
    (a : ∃ i, x.testBit i = true ∧ f (i / 2) = (i % 2 == 1))
    (b : ∃ i, y.testBit i = true ∧ f (i / 2) = (i % 2 == 1))
    (v : Nat) :
    ∃ i, ((x ^^^ (2 ^ (2 * v))) ||| (y ^^^ (2 ^ (2 * v + 1)))).testBit i = true ∧ f (i / 2) = (i % 2 == 1) := by
  obtain ⟨i, hx, ei⟩ := a
  obtain ⟨j, hy, ej⟩ := b
  by_cases hi : i = 2 * v
  · by_cases hj : j = 2 * v + 1
    · rw [hi] at ei; rw [hj] at ej
      have h1 : (2 * v) / 2 = v := by omega
      have h2 : (2 * v + 1) / 2 = v := by omega
      have h3 : (2 * v) % 2 = 0 := by omega
      have h4 : (2 * v + 1) % 2 = 1 := by omega
      rw [h1, h3] at ei; rw [h2, h4] at ej
      simp [ei] at ej
    · refine ⟨j, ?_, ej⟩
      simp [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, hy, Ne.symm hj]
  · refine ⟨i, ?_, ei⟩
    simp [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, hx, Ne.symm hi]

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

