import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,19,44,48] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 21 → f 76 → ¬f 106 → False)
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,19,44,48] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 21 → f 76 → ¬f 106 → False)
section
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro g1 g2 z inj adj a b c d e len hb hc hd sh he
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  intro in76 in106
  have h76 : f 76 := by
    have t : ((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1)) := in76.mpr trivial
    simpa [f] using t
  have h106 : ¬f 106 := by
    have t : ¬((∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1)) := fun t => in106.mp t
    simpa [f] using t
  by_cases h21 : f 21
  · exact g2 z inj adj a b c d e len hb hc hd sh he h21 h76 h106
  · exact g1 z inj adj a b c d e len hb hc hd sh he h21 h76 h106
end
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1

namespace Q7.Orbit112256
theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


end Q7.Orbit112256
namespace ReplayFast
theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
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

end ReplayFast

set_option maxHeartbeats 8000000 in
theorem C4Bank4242233x1 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*1)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0,19,44,48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*1) ^^^ 2^(2*1)) ||| (mask x s ns ^^^ 2^(2*1+1)))
    ((((D 0 0 [1,2] ∧ (D 0 0 [1,4] ∧ D 0 0 [1,8])) ∧ ((D 0 0 [1,16] ∧ D 0 0 [1,32]) ∧ (D 0 0 [2,4] ∧ D 0 0 [2,8]))) ∧ (((D 0 0 [2,16] ∧ D 0 0 [2,32]) ∧ (D 0 0 [4,8] ∧ D 0 0 [4,16])) ∧ ((D 0 0 [4,32] ∧ D 0 0 [8,16]) ∧ (D 1 0 [0,3,5] ∧ D 1 0 [0,3,9])))) ∧ ((((D 1 0 [0,3,33] ∧ D 1 0 [0,5,9]) ∧ (D 1 0 [0,5,33] ∧ D 1 0 [0,9,33])) ∧ ((D 2 0 [0,6,10] ∧ D 2 0 [0,6,34]) ∧ (D 2 0 [0,10,34] ∧ D 4 0 [5,6,0]))) ∧ (((D 4 0 [5,0,20] ∧ D 4 0 [6,0,12]) ∧ (D 4 0 [6,0,20] ∧ D 8 0 [9,10,0])) ∧ ((D 8 0 [9,0,24] ∧ D 8 0 [10,0,24]) ∧ (D 16 0 [24,0,48] ∧ D 32 0 [34,48,0]))))) := by
  exact ⟨⟨⟨⟨resolve unit (up 0 0 [1,2] (by decide)) 1,⟨resolve unit (up 0 0 [1,4] (by decide)) 1,resolve unit (up 0 0 [1,8] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 0 0 [1,16] (by decide)) 1,resolve unit (up 0 0 [1,32] (by decide)) 1⟩,⟨resolve unit (up 0 0 [2,4] (by decide)) 1,resolve unit (up 0 0 [2,8] (by decide)) 1⟩⟩⟩,⟨⟨⟨resolve unit (up 0 0 [2,16] (by decide)) 1,resolve unit (up 0 0 [2,32] (by decide)) 1⟩,⟨resolve unit (up 0 0 [4,8] (by decide)) 1,resolve unit (up 0 0 [4,16] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 0 0 [4,32] (by decide)) 1,resolve unit (up 0 0 [8,16] (by decide)) 1⟩,⟨resolve unit (up 1 0 [0,3,5] (by decide)) 1,resolve unit (up 1 0 [0,3,9] (by decide)) 1⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 1 0 [0,3,33] (by decide)) 1,resolve unit (up 1 0 [0,5,9] (by decide)) 1⟩,⟨resolve unit (up 1 0 [0,5,33] (by decide)) 1,resolve unit (up 1 0 [0,9,33] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 2 0 [0,6,10] (by decide)) 1,resolve unit (up 2 0 [0,6,34] (by decide)) 1⟩,⟨resolve unit (up 2 0 [0,10,34] (by decide)) 1,resolve unit (up 4 0 [5,6,0] (by decide)) 1⟩⟩⟩,⟨⟨⟨resolve unit (up 4 0 [5,0,20] (by decide)) 1,resolve unit (up 4 0 [6,0,12] (by decide)) 1⟩,⟨resolve unit (up 4 0 [6,0,20] (by decide)) 1,resolve unit (up 8 0 [9,10,0] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 8 0 [9,0,24] (by decide)) 1,resolve unit (up 8 0 [10,0,24] (by decide)) 1⟩,⟨resolve unit (up 16 0 [24,0,48] (by decide)) 1,resolve unit (up 32 0 [34,48,0] (by decide)) 1⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank4242233x20 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*20)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0,19,44,48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*20) ^^^ 2^(2*20)) ||| (mask x s ns ^^^ 2^(2*20+1)))
    ((((D 3 0 [1,7,19] ∧ D 3 0 [1,19,35]) ∧ (D 3 0 [7,19,35] ∧ (D 17 0 [19,21,1] ∧ D 17 0 [19,25,1]))) ∧ ((D 19 0 [18,27] ∧ (D 19 0 [23,27] ∧ D 19 0 [23,3])) ∧ (D 19 0 [23,51] ∧ (D 19 0 [27,3] ∧ D 19 0 [27,51])))) ∧ (((D 19 0 [3,51] ∧ (D 23 0 [22,19,7] ∧ D 23 0 [19,31,55])) ∧ (D 23 0 [19,7,55] ∧ (D 27 0 [26,25,19] ∧ D 27 0 [26,31,19]))) ∧ ((D 27 0 [26,19,59] ∧ (D 27 0 [25,31,19] ∧ D 27 0 [31,19,59])) ∧ (D 51 0 [55,59,19] ∧ (D 51 0 [55,35,19] ∧ D 51 0 [59,35,19]))))) := by
  exact ⟨⟨⟨⟨resolve unit (up 3 0 [1,7,19] (by decide)) 20,resolve unit (up 3 0 [1,19,35] (by decide)) 20⟩,⟨resolve unit (up 3 0 [7,19,35] (by decide)) 20,⟨resolve unit (up 17 0 [19,21,1] (by decide)) 20,resolve unit (up 17 0 [19,25,1] (by decide)) 20⟩⟩⟩,⟨⟨resolve unit (up 19 0 [18,27] (by decide)) 20,⟨resolve unit (up 19 0 [23,27] (by decide)) 20,resolve unit (up 19 0 [23,3] (by decide)) 20⟩⟩,⟨resolve unit (up 19 0 [23,51] (by decide)) 20,⟨resolve unit (up 19 0 [27,3] (by decide)) 20,resolve unit (up 19 0 [27,51] (by decide)) 20⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 19 0 [3,51] (by decide)) 20,⟨resolve unit (up 23 0 [22,19,7] (by decide)) 20,resolve unit (up 23 0 [19,31,55] (by decide)) 20⟩⟩,⟨resolve unit (up 23 0 [19,7,55] (by decide)) 20,⟨resolve unit (up 27 0 [26,25,19] (by decide)) 20,resolve unit (up 27 0 [26,31,19] (by decide)) 20⟩⟩⟩,⟨⟨resolve unit (up 27 0 [26,19,59] (by decide)) 20,⟨resolve unit (up 27 0 [25,31,19] (by decide)) 20,resolve unit (up 27 0 [31,19,59] (by decide)) 20⟩⟩,⟨resolve unit (up 51 0 [55,59,19] (by decide)) 20,⟨resolve unit (up 51 0 [55,35,19] (by decide)) 20,resolve unit (up 51 0 [59,35,19] (by decide)) 20⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank4242233x45 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*45)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0,19,44,48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*45) ^^^ 2^(2*45)) ||| (mask x s ns ^^^ 2^(2*45+1)))
    ((((D 12 0 [13,14,44] ∧ (D 12 0 [13,28,44] ∧ D 12 0 [14,4,44])) ∧ (D 12 0 [14,28,44] ∧ (D 36 0 [37,38,44] ∧ D 40 0 [41,42,44]))) ∧ ((D 44 0 [45,46] ∧ (D 44 0 [46,60] ∧ D 44 0 [46,12])) ∧ (D 44 0 [60,12] ∧ (D 45 0 [44,47,41] ∧ D 45 0 [44,47,37])))) ∧ (((D 45 0 [44,47,61] ∧ (D 45 0 [44,47,13] ∧ D 45 0 [44,61,13])) ∧ (D 46 0 [47,44,42] ∧ (D 46 0 [47,44,38] ∧ D 46 0 [47,44,62]))) ∧ ((D 46 0 [47,44,14] ∧ (D 46 0 [44,42,62] ∧ D 46 0 [44,42,14])) ∧ ((D 46 0 [44,38,62] ∧ D 46 0 [44,38,14]) ∧ (D 60 0 [61,62,44] ∧ D 60 0 [62,44,28]))))) := by
  exact ⟨⟨⟨⟨resolve unit (up 12 0 [13,14,44] (by decide)) 45,⟨resolve unit (up 12 0 [13,28,44] (by decide)) 45,resolve unit (up 12 0 [14,4,44] (by decide)) 45⟩⟩,⟨resolve unit (up 12 0 [14,28,44] (by decide)) 45,⟨resolve unit (up 36 0 [37,38,44] (by decide)) 45,resolve unit (up 40 0 [41,42,44] (by decide)) 45⟩⟩⟩,⟨⟨resolve unit (up 44 0 [45,46] (by decide)) 45,⟨resolve unit (up 44 0 [46,60] (by decide)) 45,resolve unit (up 44 0 [46,12] (by decide)) 45⟩⟩,⟨resolve unit (up 44 0 [60,12] (by decide)) 45,⟨resolve unit (up 45 0 [44,47,41] (by decide)) 45,resolve unit (up 45 0 [44,47,37] (by decide)) 45⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 45 0 [44,47,61] (by decide)) 45,⟨resolve unit (up 45 0 [44,47,13] (by decide)) 45,resolve unit (up 45 0 [44,61,13] (by decide)) 45⟩⟩,⟨resolve unit (up 46 0 [47,44,42] (by decide)) 45,⟨resolve unit (up 46 0 [47,44,38] (by decide)) 45,resolve unit (up 46 0 [47,44,62] (by decide)) 45⟩⟩⟩,⟨⟨resolve unit (up 46 0 [47,44,14] (by decide)) 45,⟨resolve unit (up 46 0 [44,42,62] (by decide)) 45,resolve unit (up 46 0 [44,42,14] (by decide)) 45⟩⟩,⟨⟨resolve unit (up 46 0 [44,38,62] (by decide)) 45,resolve unit (up 46 0 [44,38,14] (by decide)) 45⟩,⟨resolve unit (up 60 0 [61,62,44] (by decide)) 45,resolve unit (up 60 0 [62,44,28] (by decide)) 45⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank4242233x49 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*49)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0,19,44,48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*49) ^^^ 2^(2*49)) ||| (mask x s ns ^^^ 2^(2*49+1)))
    ((((D 48 0 [49,50] ∧ (D 48 0 [49,52] ∧ D 48 0 [49,56])) ∧ (D 48 0 [49,32] ∧ (D 48 0 [49,16] ∧ D 48 0 [50,52]))) ∧ ((D 48 0 [50,56] ∧ (D 48 0 [50,32] ∧ D 48 0 [50,16])) ∧ (D 48 0 [52,56] ∧ (D 48 0 [52,32] ∧ D 48 0 [52,16])))) ∧ (((D 48 0 [56,32] ∧ (D 48 0 [56,16] ∧ D 49 0 [48,53,57])) ∧ (D 50 0 [51,48,58] ∧ (D 50 0 [48,54,58] ∧ D 50 0 [48,54,34]))) ∧ ((D 50 0 [48,58,34] ∧ (D 52 0 [53,54,48] ∧ D 56 0 [57,58,48])) ∧ ((D 56 0 [57,48,24] ∧ D 56 0 [58,48,24]) ∧ (D 56 0 [60,48,24] ∧ D 56 0 [48,40,24]))))) := by
  exact ⟨⟨⟨⟨resolve unit (up 48 0 [49,50] (by decide)) 49,⟨resolve unit (up 48 0 [49,52] (by decide)) 49,resolve unit (up 48 0 [49,56] (by decide)) 49⟩⟩,⟨resolve unit (up 48 0 [49,32] (by decide)) 49,⟨resolve unit (up 48 0 [49,16] (by decide)) 49,resolve unit (up 48 0 [50,52] (by decide)) 49⟩⟩⟩,⟨⟨resolve unit (up 48 0 [50,56] (by decide)) 49,⟨resolve unit (up 48 0 [50,32] (by decide)) 49,resolve unit (up 48 0 [50,16] (by decide)) 49⟩⟩,⟨resolve unit (up 48 0 [52,56] (by decide)) 49,⟨resolve unit (up 48 0 [52,32] (by decide)) 49,resolve unit (up 48 0 [52,16] (by decide)) 49⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 48 0 [56,32] (by decide)) 49,⟨resolve unit (up 48 0 [56,16] (by decide)) 49,resolve unit (up 49 0 [48,53,57] (by decide)) 49⟩⟩,⟨resolve unit (up 50 0 [51,48,58] (by decide)) 49,⟨resolve unit (up 50 0 [48,54,58] (by decide)) 49,resolve unit (up 50 0 [48,54,34] (by decide)) 49⟩⟩⟩,⟨⟨resolve unit (up 50 0 [48,58,34] (by decide)) 49,⟨resolve unit (up 52 0 [53,54,48] (by decide)) 49,resolve unit (up 56 0 [57,58,48] (by decide)) 49⟩⟩,⟨⟨resolve unit (up 56 0 [57,48,24] (by decide)) 49,resolve unit (up 56 0 [58,48,24] (by decide)) 49⟩,⟨resolve unit (up 56 0 [60,48,24] (by decide)) 49,resolve unit (up 56 0 [48,40,24] (by decide)) 49⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank4242233x65 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*65)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0,19,44,48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*65) ^^^ 2^(2*65)) ||| (mask x s ns ^^^ 2^(2*65+1)))
    (((((D 0 1 [1,2] ∧ (D 0 1 [1,4] ∧ D 0 1 [1,8])) ∧ (D 0 1 [1,16] ∧ (D 0 1 [1,32] ∧ D 0 1 [2,4]))) ∧ ((D 0 1 [2,8] ∧ (D 0 1 [2,16] ∧ D 0 1 [2,32])) ∧ ((D 0 1 [4,8] ∧ D 0 1 [4,16]) ∧ (D 0 1 [4,32] ∧ D 0 1 [8,16])))) ∧ (((D 0 1 [8,32] ∧ (D 1 1 [0,3,5] ∧ D 1 1 [0,3,9])) ∧ ((D 1 1 [0,3,33] ∧ D 1 1 [0,5,9]) ∧ (D 1 1 [0,5,17] ∧ D 1 1 [0,5,33]))) ∧ ((D 1 1 [0,9,17] ∧ (D 1 1 [0,9,33] ∧ D 1 1 [0,17,33])) ∧ ((D 2 1 [3,0,6] ∧ D 2 1 [3,0,10]) ∧ (D 2 1 [3,0,34] ∧ D 2 1 [0,6,10]))))) ∧ ((((D 2 1 [0,6,18] ∧ (D 2 1 [0,6,34] ∧ D 2 1 [0,10,18])) ∧ ((D 2 1 [0,10,34] ∧ D 2 1 [0,18,34]) ∧ (D 4 1 [5,6,0] ∧ D 4 1 [5,0,12]))) ∧ ((D 4 1 [5,0,20] ∧ (D 4 1 [5,0,36] ∧ D 4 1 [6,0,12])) ∧ ((D 4 1 [6,0,20] ∧ D 4 1 [6,0,36]) ∧ (D 4 1 [0,12,20] ∧ D 4 1 [0,20,36])))) ∧ (((D 8 1 [9,10,0] ∧ (D 8 1 [9,12,0] ∧ D 8 1 [9,0,24])) ∧ ((D 8 1 [9,0,40] ∧ D 8 1 [10,12,0]) ∧ (D 8 1 [10,0,24] ∧ D 8 1 [10,0,40]))) ∧ ((D 8 1 [12,0,24] ∧ (D 8 1 [0,24,40] ∧ D 16 1 [17,0,48])) ∧ ((D 16 1 [18,0,48] ∧ D 16 1 [24,0,48]) ∧ (D 32 1 [36,48,0] ∧ D 32 1 [40,48,0])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 0 1 [1,2] (by decide)) 65,⟨resolve unit (up 0 1 [1,4] (by decide)) 65,resolve unit (up 0 1 [1,8] (by decide)) 65⟩⟩,⟨resolve unit (up 0 1 [1,16] (by decide)) 65,⟨resolve unit (up 0 1 [1,32] (by decide)) 65,resolve unit (up 0 1 [2,4] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 0 1 [2,8] (by decide)) 65,⟨resolve unit (up 0 1 [2,16] (by decide)) 65,resolve unit (up 0 1 [2,32] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 0 1 [4,8] (by decide)) 65,resolve unit (up 0 1 [4,16] (by decide)) 65⟩,⟨resolve unit (up 0 1 [4,32] (by decide)) 65,resolve unit (up 0 1 [8,16] (by decide)) 65⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 0 1 [8,32] (by decide)) 65,⟨resolve unit (up 1 1 [0,3,5] (by decide)) 65,resolve unit (up 1 1 [0,3,9] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 1 1 [0,3,33] (by decide)) 65,resolve unit (up 1 1 [0,5,9] (by decide)) 65⟩,⟨resolve unit (up 1 1 [0,5,17] (by decide)) 65,resolve unit (up 1 1 [0,5,33] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 1 1 [0,9,17] (by decide)) 65,⟨resolve unit (up 1 1 [0,9,33] (by decide)) 65,resolve unit (up 1 1 [0,17,33] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 2 1 [3,0,6] (by decide)) 65,resolve unit (up 2 1 [3,0,10] (by decide)) 65⟩,⟨resolve unit (up 2 1 [3,0,34] (by decide)) 65,resolve unit (up 2 1 [0,6,10] (by decide)) 65⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 2 1 [0,6,18] (by decide)) 65,⟨resolve unit (up 2 1 [0,6,34] (by decide)) 65,resolve unit (up 2 1 [0,10,18] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 2 1 [0,10,34] (by decide)) 65,resolve unit (up 2 1 [0,18,34] (by decide)) 65⟩,⟨resolve unit (up 4 1 [5,6,0] (by decide)) 65,resolve unit (up 4 1 [5,0,12] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 4 1 [5,0,20] (by decide)) 65,⟨resolve unit (up 4 1 [5,0,36] (by decide)) 65,resolve unit (up 4 1 [6,0,12] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 4 1 [6,0,20] (by decide)) 65,resolve unit (up 4 1 [6,0,36] (by decide)) 65⟩,⟨resolve unit (up 4 1 [0,12,20] (by decide)) 65,resolve unit (up 4 1 [0,20,36] (by decide)) 65⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 8 1 [9,10,0] (by decide)) 65,⟨resolve unit (up 8 1 [9,12,0] (by decide)) 65,resolve unit (up 8 1 [9,0,24] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 8 1 [9,0,40] (by decide)) 65,resolve unit (up 8 1 [10,12,0] (by decide)) 65⟩,⟨resolve unit (up 8 1 [10,0,24] (by decide)) 65,resolve unit (up 8 1 [10,0,40] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 8 1 [12,0,24] (by decide)) 65,⟨resolve unit (up 8 1 [0,24,40] (by decide)) 65,resolve unit (up 16 1 [17,0,48] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 16 1 [18,0,48] (by decide)) 65,resolve unit (up 16 1 [24,0,48] (by decide)) 65⟩,⟨resolve unit (up 32 1 [36,48,0] (by decide)) 65,resolve unit (up 32 1 [40,48,0] (by decide)) 65⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank4242233x76 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*76)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0,19,44,48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*76) ^^^ 2^(2*76)) ||| (mask x s ns ^^^ 2^(2*76+1)))
    (((((D 3 1 [2,11,19] ∧ (D 3 1 [1,11,19] ∧ D 3 1 [7,11,19])) ∧ (D 3 1 [11,19,35] ∧ (D 9 1 [8,11,13] ∧ D 9 1 [8,11,25]))) ∧ ((D 9 1 [11,13,1] ∧ (D 9 1 [11,13,25] ∧ D 9 1 [11,1,25])) ∧ ((D 10 1 [11,8,14] ∧ D 10 1 [11,8,26]) ∧ (D 10 1 [11,8,42] ∧ D 10 1 [11,14,26])))) ∧ (((D 10 1 [11,14,42] ∧ (D 10 1 [11,2,26] ∧ D 10 1 [11,2,42])) ∧ (D 10 1 [11,26,42] ∧ (D 11 1 [10,9,15] ∧ D 11 1 [10,9,3]))) ∧ ((D 11 1 [10,9,27] ∧ (D 11 1 [10,9,43] ∧ D 11 1 [10,15,3])) ∧ ((D 11 1 [10,15,27] ∧ D 11 1 [10,15,43]) ∧ (D 11 1 [10,3,43] ∧ D 11 1 [10,27,43]))))) ∧ ((((D 11 1 [9,15,3] ∧ (D 11 1 [9,15,27] ∧ D 11 1 [9,15,43])) ∧ (D 11 1 [9,3,43] ∧ (D 11 1 [9,27,43] ∧ D 11 1 [15,3,43]))) ∧ ((D 11 1 [15,27,43] ∧ (D 15 1 [14,13,11] ∧ D 15 1 [14,11,7])) ∧ ((D 15 1 [14,11,31] ∧ D 15 1 [14,11,47]) ∧ (D 15 1 [13,11,7] ∧ D 15 1 [13,11,31])))) ∧ (((D 15 1 [13,11,47] ∧ (D 15 1 [11,7,31] ∧ D 15 1 [11,7,47])) ∧ ((D 15 1 [11,31,47] ∧ D 27 1 [26,19,11]) ∧ (D 27 1 [25,19,11] ∧ D 27 1 [31,19,11]))) ∧ ((D 27 1 [19,11,59] ∧ (D 43 1 [42,47,11] ∧ D 43 1 [42,35,11])) ∧ ((D 43 1 [42,59,11] ∧ D 43 1 [47,35,11]) ∧ (D 43 1 [47,59,11] ∧ D 43 1 [35,59,11])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 3 1 [2,11,19] (by decide)) 76,⟨resolve unit (up 3 1 [1,11,19] (by decide)) 76,resolve unit (up 3 1 [7,11,19] (by decide)) 76⟩⟩,⟨resolve unit (up 3 1 [11,19,35] (by decide)) 76,⟨resolve unit (up 9 1 [8,11,13] (by decide)) 76,resolve unit (up 9 1 [8,11,25] (by decide)) 76⟩⟩⟩,⟨⟨resolve unit (up 9 1 [11,13,1] (by decide)) 76,⟨resolve unit (up 9 1 [11,13,25] (by decide)) 76,resolve unit (up 9 1 [11,1,25] (by decide)) 76⟩⟩,⟨⟨resolve unit (up 10 1 [11,8,14] (by decide)) 76,resolve unit (up 10 1 [11,8,26] (by decide)) 76⟩,⟨resolve unit (up 10 1 [11,8,42] (by decide)) 76,resolve unit (up 10 1 [11,14,26] (by decide)) 76⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 10 1 [11,14,42] (by decide)) 76,⟨resolve unit (up 10 1 [11,2,26] (by decide)) 76,resolve unit (up 10 1 [11,2,42] (by decide)) 76⟩⟩,⟨resolve unit (up 10 1 [11,26,42] (by decide)) 76,⟨resolve unit (up 11 1 [10,9,15] (by decide)) 76,resolve unit (up 11 1 [10,9,3] (by decide)) 76⟩⟩⟩,⟨⟨resolve unit (up 11 1 [10,9,27] (by decide)) 76,⟨resolve unit (up 11 1 [10,9,43] (by decide)) 76,resolve unit (up 11 1 [10,15,3] (by decide)) 76⟩⟩,⟨⟨resolve unit (up 11 1 [10,15,27] (by decide)) 76,resolve unit (up 11 1 [10,15,43] (by decide)) 76⟩,⟨resolve unit (up 11 1 [10,3,43] (by decide)) 76,resolve unit (up 11 1 [10,27,43] (by decide)) 76⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 11 1 [9,15,3] (by decide)) 76,⟨resolve unit (up 11 1 [9,15,27] (by decide)) 76,resolve unit (up 11 1 [9,15,43] (by decide)) 76⟩⟩,⟨resolve unit (up 11 1 [9,3,43] (by decide)) 76,⟨resolve unit (up 11 1 [9,27,43] (by decide)) 76,resolve unit (up 11 1 [15,3,43] (by decide)) 76⟩⟩⟩,⟨⟨resolve unit (up 11 1 [15,27,43] (by decide)) 76,⟨resolve unit (up 15 1 [14,13,11] (by decide)) 76,resolve unit (up 15 1 [14,11,7] (by decide)) 76⟩⟩,⟨⟨resolve unit (up 15 1 [14,11,31] (by decide)) 76,resolve unit (up 15 1 [14,11,47] (by decide)) 76⟩,⟨resolve unit (up 15 1 [13,11,7] (by decide)) 76,resolve unit (up 15 1 [13,11,31] (by decide)) 76⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 15 1 [13,11,47] (by decide)) 76,⟨resolve unit (up 15 1 [11,7,31] (by decide)) 76,resolve unit (up 15 1 [11,7,47] (by decide)) 76⟩⟩,⟨⟨resolve unit (up 15 1 [11,31,47] (by decide)) 76,resolve unit (up 27 1 [26,19,11] (by decide)) 76⟩,⟨resolve unit (up 27 1 [25,19,11] (by decide)) 76,resolve unit (up 27 1 [31,19,11] (by decide)) 76⟩⟩⟩,⟨⟨resolve unit (up 27 1 [19,11,59] (by decide)) 76,⟨resolve unit (up 43 1 [42,47,11] (by decide)) 76,resolve unit (up 43 1 [42,35,11] (by decide)) 76⟩⟩,⟨⟨resolve unit (up 43 1 [42,59,11] (by decide)) 76,resolve unit (up 43 1 [47,35,11] (by decide)) 76⟩,⟨resolve unit (up 43 1 [47,59,11] (by decide)) 76,resolve unit (up 43 1 [35,59,11] (by decide)) 76⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank4242233x84 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*84)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0,19,44,48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*84) ^^^ 2^(2*84)) ||| (mask x s ns ^^^ 2^(2*84+1)))
    (((((D 3 1 [2,7,19] ∧ (D 3 1 [2,19,35] ∧ D 3 1 [1,7,19])) ∧ (D 3 1 [1,19,35] ∧ (D 3 1 [7,19,35] ∧ D 17 1 [19,21,25]))) ∧ ((D 17 1 [19,21,1] ∧ (D 17 1 [19,21,49] ∧ D 17 1 [19,25,1])) ∧ ((D 17 1 [19,25,49] ∧ D 18 1 [19,22,26]) ∧ (D 18 1 [19,22,2] ∧ D 18 1 [19,22,50])))) ∧ (((D 18 1 [19,26,2] ∧ (D 18 1 [19,26,50] ∧ D 19 1 [18,17])) ∧ ((D 19 1 [18,23] ∧ D 19 1 [18,27]) ∧ (D 19 1 [18,3] ∧ D 19 1 [18,51]))) ∧ ((D 19 1 [17,23] ∧ (D 19 1 [17,27] ∧ D 19 1 [17,3])) ∧ ((D 19 1 [17,51] ∧ D 19 1 [23,27]) ∧ (D 19 1 [23,3] ∧ D 19 1 [23,51]))))) ∧ ((((D 19 1 [27,3] ∧ (D 19 1 [27,51] ∧ D 19 1 [3,51])) ∧ ((D 23 1 [22,21,19] ∧ D 23 1 [22,19,31]) ∧ (D 23 1 [22,19,7] ∧ D 23 1 [22,19,55]))) ∧ ((D 23 1 [21,19,31] ∧ (D 23 1 [21,19,7] ∧ D 23 1 [21,19,55])) ∧ ((D 23 1 [19,31,7] ∧ D 23 1 [19,31,55]) ∧ (D 23 1 [19,7,55] ∧ D 27 1 [26,25,19])))) ∧ (((D 27 1 [26,31,19] ∧ (D 27 1 [26,19,59] ∧ D 27 1 [25,31,19])) ∧ ((D 27 1 [25,19,59] ∧ D 27 1 [31,19,59]) ∧ (D 51 1 [50,55,19] ∧ D 51 1 [50,59,19]))) ∧ ((D 51 1 [50,35,19] ∧ (D 51 1 [49,55,19] ∧ D 51 1 [49,59,19])) ∧ ((D 51 1 [49,35,19] ∧ D 51 1 [55,59,19]) ∧ (D 51 1 [55,35,19] ∧ D 51 1 [59,35,19])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 3 1 [2,7,19] (by decide)) 84,⟨resolve unit (up 3 1 [2,19,35] (by decide)) 84,resolve unit (up 3 1 [1,7,19] (by decide)) 84⟩⟩,⟨resolve unit (up 3 1 [1,19,35] (by decide)) 84,⟨resolve unit (up 3 1 [7,19,35] (by decide)) 84,resolve unit (up 17 1 [19,21,25] (by decide)) 84⟩⟩⟩,⟨⟨resolve unit (up 17 1 [19,21,1] (by decide)) 84,⟨resolve unit (up 17 1 [19,21,49] (by decide)) 84,resolve unit (up 17 1 [19,25,1] (by decide)) 84⟩⟩,⟨⟨resolve unit (up 17 1 [19,25,49] (by decide)) 84,resolve unit (up 18 1 [19,22,26] (by decide)) 84⟩,⟨resolve unit (up 18 1 [19,22,2] (by decide)) 84,resolve unit (up 18 1 [19,22,50] (by decide)) 84⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 18 1 [19,26,2] (by decide)) 84,⟨resolve unit (up 18 1 [19,26,50] (by decide)) 84,resolve unit (up 19 1 [18,17] (by decide)) 84⟩⟩,⟨⟨resolve unit (up 19 1 [18,23] (by decide)) 84,resolve unit (up 19 1 [18,27] (by decide)) 84⟩,⟨resolve unit (up 19 1 [18,3] (by decide)) 84,resolve unit (up 19 1 [18,51] (by decide)) 84⟩⟩⟩,⟨⟨resolve unit (up 19 1 [17,23] (by decide)) 84,⟨resolve unit (up 19 1 [17,27] (by decide)) 84,resolve unit (up 19 1 [17,3] (by decide)) 84⟩⟩,⟨⟨resolve unit (up 19 1 [17,51] (by decide)) 84,resolve unit (up 19 1 [23,27] (by decide)) 84⟩,⟨resolve unit (up 19 1 [23,3] (by decide)) 84,resolve unit (up 19 1 [23,51] (by decide)) 84⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 19 1 [27,3] (by decide)) 84,⟨resolve unit (up 19 1 [27,51] (by decide)) 84,resolve unit (up 19 1 [3,51] (by decide)) 84⟩⟩,⟨⟨resolve unit (up 23 1 [22,21,19] (by decide)) 84,resolve unit (up 23 1 [22,19,31] (by decide)) 84⟩,⟨resolve unit (up 23 1 [22,19,7] (by decide)) 84,resolve unit (up 23 1 [22,19,55] (by decide)) 84⟩⟩⟩,⟨⟨resolve unit (up 23 1 [21,19,31] (by decide)) 84,⟨resolve unit (up 23 1 [21,19,7] (by decide)) 84,resolve unit (up 23 1 [21,19,55] (by decide)) 84⟩⟩,⟨⟨resolve unit (up 23 1 [19,31,7] (by decide)) 84,resolve unit (up 23 1 [19,31,55] (by decide)) 84⟩,⟨resolve unit (up 23 1 [19,7,55] (by decide)) 84,resolve unit (up 27 1 [26,25,19] (by decide)) 84⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 27 1 [26,31,19] (by decide)) 84,⟨resolve unit (up 27 1 [26,19,59] (by decide)) 84,resolve unit (up 27 1 [25,31,19] (by decide)) 84⟩⟩,⟨⟨resolve unit (up 27 1 [25,19,59] (by decide)) 84,resolve unit (up 27 1 [31,19,59] (by decide)) 84⟩,⟨resolve unit (up 51 1 [50,55,19] (by decide)) 84,resolve unit (up 51 1 [50,59,19] (by decide)) 84⟩⟩⟩,⟨⟨resolve unit (up 51 1 [50,35,19] (by decide)) 84,⟨resolve unit (up 51 1 [49,55,19] (by decide)) 84,resolve unit (up 51 1 [49,59,19] (by decide)) 84⟩⟩,⟨⟨resolve unit (up 51 1 [49,35,19] (by decide)) 84,resolve unit (up 51 1 [55,59,19] (by decide)) 84⟩,⟨resolve unit (up 51 1 [55,35,19] (by decide)) 84,resolve unit (up 51 1 [59,35,19] (by decide)) 84⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank4242233x109 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*109)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0,19,44,48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*109) ^^^ 2^(2*109)) ||| (mask x s ns ^^^ 2^(2*109+1)))
    (((((D 12 1 [13,14,44] ∧ (D 12 1 [13,8,44] ∧ D 12 1 [13,4,44])) ∧ ((D 12 1 [13,28,44] ∧ D 12 1 [14,8,44]) ∧ (D 12 1 [14,4,44] ∧ D 12 1 [14,28,44]))) ∧ ((D 12 1 [8,28,44] ∧ (D 12 1 [4,28,44] ∧ D 36 1 [37,38,44])) ∧ ((D 36 1 [37,44,52] ∧ D 36 1 [37,44,4]) ∧ (D 36 1 [38,44,52] ∧ D 36 1 [38,44,4])))) ∧ (((D 40 1 [42,44,56] ∧ (D 40 1 [42,44,8] ∧ D 44 1 [45,46])) ∧ ((D 44 1 [45,40] ∧ D 44 1 [45,36]) ∧ (D 44 1 [45,60] ∧ D 44 1 [45,12]))) ∧ ((D 44 1 [46,40] ∧ (D 44 1 [46,36] ∧ D 44 1 [46,60])) ∧ ((D 44 1 [46,12] ∧ D 44 1 [40,36]) ∧ (D 44 1 [40,60] ∧ D 44 1 [40,12]))))) ∧ ((((D 44 1 [36,60] ∧ (D 44 1 [36,12] ∧ D 44 1 [60,12])) ∧ ((D 45 1 [44,47,37] ∧ D 45 1 [44,47,61]) ∧ (D 45 1 [44,47,13] ∧ D 45 1 [44,37,61]))) ∧ ((D 45 1 [44,37,13] ∧ (D 45 1 [44,61,13] ∧ D 46 1 [47,44,42])) ∧ ((D 46 1 [47,44,38] ∧ D 46 1 [47,44,62]) ∧ (D 46 1 [47,44,14] ∧ D 46 1 [44,42,38])))) ∧ (((D 46 1 [44,42,62] ∧ (D 46 1 [44,42,14] ∧ D 46 1 [44,38,62])) ∧ ((D 46 1 [44,38,14] ∧ D 46 1 [44,62,14]) ∧ (D 60 1 [61,62,44] ∧ D 60 1 [61,56,44]))) ∧ ((D 60 1 [61,52,44] ∧ (D 60 1 [61,44,28] ∧ D 60 1 [62,56,44])) ∧ ((D 60 1 [62,52,44] ∧ D 60 1 [62,44,28]) ∧ (D 60 1 [56,44,28] ∧ D 60 1 [52,44,28])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 12 1 [13,14,44] (by decide)) 109,⟨resolve unit (up 12 1 [13,8,44] (by decide)) 109,resolve unit (up 12 1 [13,4,44] (by decide)) 109⟩⟩,⟨⟨resolve unit (up 12 1 [13,28,44] (by decide)) 109,resolve unit (up 12 1 [14,8,44] (by decide)) 109⟩,⟨resolve unit (up 12 1 [14,4,44] (by decide)) 109,resolve unit (up 12 1 [14,28,44] (by decide)) 109⟩⟩⟩,⟨⟨resolve unit (up 12 1 [8,28,44] (by decide)) 109,⟨resolve unit (up 12 1 [4,28,44] (by decide)) 109,resolve unit (up 36 1 [37,38,44] (by decide)) 109⟩⟩,⟨⟨resolve unit (up 36 1 [37,44,52] (by decide)) 109,resolve unit (up 36 1 [37,44,4] (by decide)) 109⟩,⟨resolve unit (up 36 1 [38,44,52] (by decide)) 109,resolve unit (up 36 1 [38,44,4] (by decide)) 109⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 40 1 [42,44,56] (by decide)) 109,⟨resolve unit (up 40 1 [42,44,8] (by decide)) 109,resolve unit (up 44 1 [45,46] (by decide)) 109⟩⟩,⟨⟨resolve unit (up 44 1 [45,40] (by decide)) 109,resolve unit (up 44 1 [45,36] (by decide)) 109⟩,⟨resolve unit (up 44 1 [45,60] (by decide)) 109,resolve unit (up 44 1 [45,12] (by decide)) 109⟩⟩⟩,⟨⟨resolve unit (up 44 1 [46,40] (by decide)) 109,⟨resolve unit (up 44 1 [46,36] (by decide)) 109,resolve unit (up 44 1 [46,60] (by decide)) 109⟩⟩,⟨⟨resolve unit (up 44 1 [46,12] (by decide)) 109,resolve unit (up 44 1 [40,36] (by decide)) 109⟩,⟨resolve unit (up 44 1 [40,60] (by decide)) 109,resolve unit (up 44 1 [40,12] (by decide)) 109⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 44 1 [36,60] (by decide)) 109,⟨resolve unit (up 44 1 [36,12] (by decide)) 109,resolve unit (up 44 1 [60,12] (by decide)) 109⟩⟩,⟨⟨resolve unit (up 45 1 [44,47,37] (by decide)) 109,resolve unit (up 45 1 [44,47,61] (by decide)) 109⟩,⟨resolve unit (up 45 1 [44,47,13] (by decide)) 109,resolve unit (up 45 1 [44,37,61] (by decide)) 109⟩⟩⟩,⟨⟨resolve unit (up 45 1 [44,37,13] (by decide)) 109,⟨resolve unit (up 45 1 [44,61,13] (by decide)) 109,resolve unit (up 46 1 [47,44,42] (by decide)) 109⟩⟩,⟨⟨resolve unit (up 46 1 [47,44,38] (by decide)) 109,resolve unit (up 46 1 [47,44,62] (by decide)) 109⟩,⟨resolve unit (up 46 1 [47,44,14] (by decide)) 109,resolve unit (up 46 1 [44,42,38] (by decide)) 109⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 46 1 [44,42,62] (by decide)) 109,⟨resolve unit (up 46 1 [44,42,14] (by decide)) 109,resolve unit (up 46 1 [44,38,62] (by decide)) 109⟩⟩,⟨⟨resolve unit (up 46 1 [44,38,14] (by decide)) 109,resolve unit (up 46 1 [44,62,14] (by decide)) 109⟩,⟨resolve unit (up 60 1 [61,62,44] (by decide)) 109,resolve unit (up 60 1 [61,56,44] (by decide)) 109⟩⟩⟩,⟨⟨resolve unit (up 60 1 [61,52,44] (by decide)) 109,⟨resolve unit (up 60 1 [61,44,28] (by decide)) 109,resolve unit (up 60 1 [62,56,44] (by decide)) 109⟩⟩,⟨⟨resolve unit (up 60 1 [62,52,44] (by decide)) 109,resolve unit (up 60 1 [62,44,28] (by decide)) 109⟩,⟨resolve unit (up 60 1 [56,44,28] (by decide)) 109,resolve unit (up 60 1 [52,44,28] (by decide)) 109⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank4242233x113 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*113)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0,19,44,48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*113) ^^^ 2^(2*113)) ||| (mask x s ns ^^^ 2^(2*113+1)))
    (((((D 48 1 [49,50] ∧ D 48 1 [49,52]) ∧ (D 48 1 [49,56] ∧ (D 48 1 [49,32] ∧ D 48 1 [49,16]))) ∧ ((D 48 1 [50,52] ∧ D 48 1 [50,56]) ∧ (D 48 1 [50,32] ∧ (D 48 1 [50,16] ∧ D 48 1 [52,56])))) ∧ (((D 48 1 [52,32] ∧ D 48 1 [52,16]) ∧ (D 48 1 [56,32] ∧ (D 48 1 [56,16] ∧ D 49 1 [48,51,53]))) ∧ ((D 49 1 [48,51,57] ∧ (D 49 1 [48,53,57] ∧ D 49 1 [48,53,17])) ∧ (D 49 1 [48,57,17] ∧ (D 50 1 [51,48,54] ∧ D 50 1 [51,48,58]))))) ∧ ((((D 50 1 [51,48,34] ∧ D 50 1 [48,54,58]) ∧ (D 50 1 [48,54,34] ∧ (D 50 1 [48,54,18] ∧ D 50 1 [48,58,34]))) ∧ ((D 50 1 [48,58,18] ∧ D 50 1 [48,34,18]) ∧ (D 52 1 [53,54,48] ∧ (D 52 1 [53,48,60] ∧ D 52 1 [53,48,36])))) ∧ (((D 52 1 [54,48,60] ∧ D 52 1 [54,48,36]) ∧ (D 56 1 [57,58,48] ∧ (D 56 1 [57,60,48] ∧ D 56 1 [57,48,40]))) ∧ ((D 56 1 [57,48,24] ∧ (D 56 1 [58,60,48] ∧ D 56 1 [58,48,40])) ∧ (D 56 1 [58,48,24] ∧ (D 56 1 [60,48,24] ∧ D 56 1 [48,40,24])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 48 1 [49,50] (by decide)) 113,resolve unit (up 48 1 [49,52] (by decide)) 113⟩,⟨resolve unit (up 48 1 [49,56] (by decide)) 113,⟨resolve unit (up 48 1 [49,32] (by decide)) 113,resolve unit (up 48 1 [49,16] (by decide)) 113⟩⟩⟩,⟨⟨resolve unit (up 48 1 [50,52] (by decide)) 113,resolve unit (up 48 1 [50,56] (by decide)) 113⟩,⟨resolve unit (up 48 1 [50,32] (by decide)) 113,⟨resolve unit (up 48 1 [50,16] (by decide)) 113,resolve unit (up 48 1 [52,56] (by decide)) 113⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 48 1 [52,32] (by decide)) 113,resolve unit (up 48 1 [52,16] (by decide)) 113⟩,⟨resolve unit (up 48 1 [56,32] (by decide)) 113,⟨resolve unit (up 48 1 [56,16] (by decide)) 113,resolve unit (up 49 1 [48,51,53] (by decide)) 113⟩⟩⟩,⟨⟨resolve unit (up 49 1 [48,51,57] (by decide)) 113,⟨resolve unit (up 49 1 [48,53,57] (by decide)) 113,resolve unit (up 49 1 [48,53,17] (by decide)) 113⟩⟩,⟨resolve unit (up 49 1 [48,57,17] (by decide)) 113,⟨resolve unit (up 50 1 [51,48,54] (by decide)) 113,resolve unit (up 50 1 [51,48,58] (by decide)) 113⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 50 1 [51,48,34] (by decide)) 113,resolve unit (up 50 1 [48,54,58] (by decide)) 113⟩,⟨resolve unit (up 50 1 [48,54,34] (by decide)) 113,⟨resolve unit (up 50 1 [48,54,18] (by decide)) 113,resolve unit (up 50 1 [48,58,34] (by decide)) 113⟩⟩⟩,⟨⟨resolve unit (up 50 1 [48,58,18] (by decide)) 113,resolve unit (up 50 1 [48,34,18] (by decide)) 113⟩,⟨resolve unit (up 52 1 [53,54,48] (by decide)) 113,⟨resolve unit (up 52 1 [53,48,60] (by decide)) 113,resolve unit (up 52 1 [53,48,36] (by decide)) 113⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 52 1 [54,48,60] (by decide)) 113,resolve unit (up 52 1 [54,48,36] (by decide)) 113⟩,⟨resolve unit (up 56 1 [57,58,48] (by decide)) 113,⟨resolve unit (up 56 1 [57,60,48] (by decide)) 113,resolve unit (up 56 1 [57,48,40] (by decide)) 113⟩⟩⟩,⟨⟨resolve unit (up 56 1 [57,48,24] (by decide)) 113,⟨resolve unit (up 56 1 [58,60,48] (by decide)) 113,resolve unit (up 56 1 [58,48,40] (by decide)) 113⟩⟩,⟨resolve unit (up 56 1 [58,48,24] (by decide)) 113,⟨resolve unit (up 56 1 [60,48,24] (by decide)) 113,resolve unit (up 56 1 [48,40,24] (by decide)) 113⟩⟩⟩⟩⟩⟩
