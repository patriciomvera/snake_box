import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 26, 36, 56] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 8 → ¬f 38 → False)
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 26, 36, 56] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 8 → f 38 → False)
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 26, 36, 56] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 8 → ¬f 108 → False)
def H4 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 26, 36, 56] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 8 → f 108 → False)
section
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro g1 g2 g3 g4 z inj adj a b c d e len hb hc hd sh he
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h8 : f 8
  · by_cases h108 : f 108
    · exact g4 z inj adj a b c d e len hb hc hd sh he h8 h108
    · exact g3 z inj adj a b c d e len hb hc hd sh he h8 h108
  · by_cases h38 : f 38
    · exact g2 z inj adj a b c d e len hb hc hd sh he h8 h38
    · exact g1 z inj adj a b c d e len hb hc hd sh he h8 h38
end
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1

namespace Q7.Orbit012556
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


end Q7.Orbit012556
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
theorem C4Bank424224431x1 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*1)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 26, 36, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*1) ^^^ 2^(2*1)) ||| (mask x s ns ^^^ 2^(2*1+1)))
    (((((D 0 0 [1,16] ∧ (D 0 0 [1,2] ∧ D 0 0 [1,32])) ∧ (D 0 0 [1,4] ∧ (D 0 0 [1,8] ∧ D 0 0 [16,32]))) ∧ ((D 0 0 [2,16] ∧ (D 0 0 [2,32] ∧ D 0 0 [2,4])) ∧ ((D 0 0 [2,8] ∧ D 0 0 [4,16]) ∧ (D 0 0 [4,8] ∧ D 0 0 [8,16])))) ∧ (((D 0 0 [8,32] ∧ (D 1 0 [0,17,33] ∧ D 1 0 [0,3,17])) ∧ (D 1 0 [0,3,33] ∧ (D 1 0 [0,3,5] ∧ D 1 0 [0,3,9]))) ∧ ((D 1 0 [0,5,17] ∧ (D 1 0 [0,5,33] ∧ D 1 0 [0,5,9])) ∧ ((D 1 0 [0,9,17] ∧ D 1 0 [0,9,33]) ∧ (D 16 0 [17,0,48] ∧ D 16 0 [17,18,0]))))) ∧ ((((D 16 0 [17,20,0] ∧ (D 16 0 [18,20,0] ∧ D 16 0 [20,0,48])) ∧ (D 2 0 [0,10,34] ∧ (D 2 0 [0,18,34] ∧ D 2 0 [0,6,10]))) ∧ ((D 2 0 [0,6,18] ∧ (D 2 0 [0,6,34] ∧ D 2 0 [3,0,10])) ∧ ((D 2 0 [3,0,18] ∧ D 2 0 [3,0,34]) ∧ (D 2 0 [3,0,6] ∧ D 32 0 [33,36,0])))) ∧ (((D 32 0 [34,36,0] ∧ (D 32 0 [36,40,0] ∧ D 32 0 [36,48,0])) ∧ (D 4 0 [0,12,36] ∧ (D 4 0 [0,20,36] ∧ D 4 0 [5,0,36]))) ∧ ((D 4 0 [6,0,36] ∧ (D 8 0 [10,0,40] ∧ D 8 0 [10,12,0])) ∧ ((D 8 0 [12,0,40] ∧ D 8 0 [9,0,40]) ∧ (D 8 0 [9,10,0] ∧ D 8 0 [9,12,0])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 0 0 [1,16] (by decide)) 1,⟨resolve unit (up 0 0 [1,2] (by decide)) 1,resolve unit (up 0 0 [1,32] (by decide)) 1⟩⟩,⟨resolve unit (up 0 0 [1,4] (by decide)) 1,⟨resolve unit (up 0 0 [1,8] (by decide)) 1,resolve unit (up 0 0 [16,32] (by decide)) 1⟩⟩⟩,⟨⟨resolve unit (up 0 0 [2,16] (by decide)) 1,⟨resolve unit (up 0 0 [2,32] (by decide)) 1,resolve unit (up 0 0 [2,4] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 0 0 [2,8] (by decide)) 1,resolve unit (up 0 0 [4,16] (by decide)) 1⟩,⟨resolve unit (up 0 0 [4,8] (by decide)) 1,resolve unit (up 0 0 [8,16] (by decide)) 1⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 0 0 [8,32] (by decide)) 1,⟨resolve unit (up 1 0 [0,17,33] (by decide)) 1,resolve unit (up 1 0 [0,3,17] (by decide)) 1⟩⟩,⟨resolve unit (up 1 0 [0,3,33] (by decide)) 1,⟨resolve unit (up 1 0 [0,3,5] (by decide)) 1,resolve unit (up 1 0 [0,3,9] (by decide)) 1⟩⟩⟩,⟨⟨resolve unit (up 1 0 [0,5,17] (by decide)) 1,⟨resolve unit (up 1 0 [0,5,33] (by decide)) 1,resolve unit (up 1 0 [0,5,9] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 1 0 [0,9,17] (by decide)) 1,resolve unit (up 1 0 [0,9,33] (by decide)) 1⟩,⟨resolve unit (up 16 0 [17,0,48] (by decide)) 1,resolve unit (up 16 0 [17,18,0] (by decide)) 1⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 16 0 [17,20,0] (by decide)) 1,⟨resolve unit (up 16 0 [18,20,0] (by decide)) 1,resolve unit (up 16 0 [20,0,48] (by decide)) 1⟩⟩,⟨resolve unit (up 2 0 [0,10,34] (by decide)) 1,⟨resolve unit (up 2 0 [0,18,34] (by decide)) 1,resolve unit (up 2 0 [0,6,10] (by decide)) 1⟩⟩⟩,⟨⟨resolve unit (up 2 0 [0,6,18] (by decide)) 1,⟨resolve unit (up 2 0 [0,6,34] (by decide)) 1,resolve unit (up 2 0 [3,0,10] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 2 0 [3,0,18] (by decide)) 1,resolve unit (up 2 0 [3,0,34] (by decide)) 1⟩,⟨resolve unit (up 2 0 [3,0,6] (by decide)) 1,resolve unit (up 32 0 [33,36,0] (by decide)) 1⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 32 0 [34,36,0] (by decide)) 1,⟨resolve unit (up 32 0 [36,40,0] (by decide)) 1,resolve unit (up 32 0 [36,48,0] (by decide)) 1⟩⟩,⟨resolve unit (up 4 0 [0,12,36] (by decide)) 1,⟨resolve unit (up 4 0 [0,20,36] (by decide)) 1,resolve unit (up 4 0 [5,0,36] (by decide)) 1⟩⟩⟩,⟨⟨resolve unit (up 4 0 [6,0,36] (by decide)) 1,⟨resolve unit (up 8 0 [10,0,40] (by decide)) 1,resolve unit (up 8 0 [10,12,0] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 8 0 [12,0,40] (by decide)) 1,resolve unit (up 8 0 [9,0,40] (by decide)) 1⟩,⟨resolve unit (up 8 0 [9,10,0] (by decide)) 1,resolve unit (up 8 0 [9,12,0] (by decide)) 1⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224431x27 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*27)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 26, 36, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*27) ^^^ 2^(2*27)) ||| (mask x s ns ^^^ 2^(2*27+1)))
    (((((D 10 0 [11,14,26] ∧ (D 10 0 [11,2,26] ∧ D 10 0 [11,26,42])) ∧ ((D 10 0 [11,8,26] ∧ D 10 0 [14,2,26]) ∧ (D 10 0 [14,26,42] ∧ D 10 0 [2,26,42]))) ∧ (((D 10 0 [8,14,26] ∧ D 10 0 [8,26,42]) ∧ (D 18 0 [16,22,26] ∧ D 18 0 [16,26,50])) ∧ ((D 18 0 [19,16,26] ∧ D 18 0 [19,22,26]) ∧ (D 18 0 [19,26,2] ∧ D 18 0 [19,26,50])))) ∧ (((D 18 0 [22,26,2] ∧ (D 18 0 [22,26,50] ∧ D 18 0 [26,2,50])) ∧ ((D 24 0 [25,26,56] ∧ D 24 0 [26,16,56]) ∧ (D 24 0 [26,28,56] ∧ D 24 0 [26,8,56]))) ∧ (((D 26 0 [10,58] ∧ D 26 0 [18,10]) ∧ (D 26 0 [18,58] ∧ D 26 0 [24,10])) ∧ ((D 26 0 [24,18] ∧ D 26 0 [24,30]) ∧ (D 26 0 [27,10] ∧ D 26 0 [27,18]))))) ∧ ((((D 26 0 [27,24] ∧ (D 26 0 [27,30] ∧ D 26 0 [27,58])) ∧ ((D 26 0 [30,10] ∧ D 26 0 [30,18]) ∧ (D 26 0 [30,58] ∧ D 27 0 [26,11,59]))) ∧ (((D 27 0 [26,19,11] ∧ D 27 0 [26,19,59]) ∧ (D 27 0 [26,25,11] ∧ D 27 0 [26,25,19])) ∧ ((D 27 0 [26,25,31] ∧ D 27 0 [26,25,59]) ∧ (D 27 0 [26,31,11] ∧ D 27 0 [26,31,19])))) ∧ (((D 27 0 [26,31,59] ∧ (D 30 0 [26,14,62] ∧ D 30 0 [26,22,14])) ∧ ((D 30 0 [26,22,62] ∧ D 30 0 [28,26,14]) ∧ (D 30 0 [28,26,22] ∧ D 30 0 [28,26,62]))) ∧ (((D 30 0 [31,26,14] ∧ D 30 0 [31,26,22]) ∧ (D 30 0 [31,26,62] ∧ D 30 0 [31,28,26])) ∧ ((D 58 0 [56,42,26] ∧ D 58 0 [56,50,26]) ∧ (D 58 0 [56,62,26] ∧ D 58 0 [59,56,26])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 10 0 [11,14,26] (by decide)) 27,⟨resolve unit (up 10 0 [11,2,26] (by decide)) 27,resolve unit (up 10 0 [11,26,42] (by decide)) 27⟩⟩,⟨⟨resolve unit (up 10 0 [11,8,26] (by decide)) 27,resolve unit (up 10 0 [14,2,26] (by decide)) 27⟩,⟨resolve unit (up 10 0 [14,26,42] (by decide)) 27,resolve unit (up 10 0 [2,26,42] (by decide)) 27⟩⟩⟩,⟨⟨⟨resolve unit (up 10 0 [8,14,26] (by decide)) 27,resolve unit (up 10 0 [8,26,42] (by decide)) 27⟩,⟨resolve unit (up 18 0 [16,22,26] (by decide)) 27,resolve unit (up 18 0 [16,26,50] (by decide)) 27⟩⟩,⟨⟨resolve unit (up 18 0 [19,16,26] (by decide)) 27,resolve unit (up 18 0 [19,22,26] (by decide)) 27⟩,⟨resolve unit (up 18 0 [19,26,2] (by decide)) 27,resolve unit (up 18 0 [19,26,50] (by decide)) 27⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 18 0 [22,26,2] (by decide)) 27,⟨resolve unit (up 18 0 [22,26,50] (by decide)) 27,resolve unit (up 18 0 [26,2,50] (by decide)) 27⟩⟩,⟨⟨resolve unit (up 24 0 [25,26,56] (by decide)) 27,resolve unit (up 24 0 [26,16,56] (by decide)) 27⟩,⟨resolve unit (up 24 0 [26,28,56] (by decide)) 27,resolve unit (up 24 0 [26,8,56] (by decide)) 27⟩⟩⟩,⟨⟨⟨resolve unit (up 26 0 [10,58] (by decide)) 27,resolve unit (up 26 0 [18,10] (by decide)) 27⟩,⟨resolve unit (up 26 0 [18,58] (by decide)) 27,resolve unit (up 26 0 [24,10] (by decide)) 27⟩⟩,⟨⟨resolve unit (up 26 0 [24,18] (by decide)) 27,resolve unit (up 26 0 [24,30] (by decide)) 27⟩,⟨resolve unit (up 26 0 [27,10] (by decide)) 27,resolve unit (up 26 0 [27,18] (by decide)) 27⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 26 0 [27,24] (by decide)) 27,⟨resolve unit (up 26 0 [27,30] (by decide)) 27,resolve unit (up 26 0 [27,58] (by decide)) 27⟩⟩,⟨⟨resolve unit (up 26 0 [30,10] (by decide)) 27,resolve unit (up 26 0 [30,18] (by decide)) 27⟩,⟨resolve unit (up 26 0 [30,58] (by decide)) 27,resolve unit (up 27 0 [26,11,59] (by decide)) 27⟩⟩⟩,⟨⟨⟨resolve unit (up 27 0 [26,19,11] (by decide)) 27,resolve unit (up 27 0 [26,19,59] (by decide)) 27⟩,⟨resolve unit (up 27 0 [26,25,11] (by decide)) 27,resolve unit (up 27 0 [26,25,19] (by decide)) 27⟩⟩,⟨⟨resolve unit (up 27 0 [26,25,31] (by decide)) 27,resolve unit (up 27 0 [26,25,59] (by decide)) 27⟩,⟨resolve unit (up 27 0 [26,31,11] (by decide)) 27,resolve unit (up 27 0 [26,31,19] (by decide)) 27⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 27 0 [26,31,59] (by decide)) 27,⟨resolve unit (up 30 0 [26,14,62] (by decide)) 27,resolve unit (up 30 0 [26,22,14] (by decide)) 27⟩⟩,⟨⟨resolve unit (up 30 0 [26,22,62] (by decide)) 27,resolve unit (up 30 0 [28,26,14] (by decide)) 27⟩,⟨resolve unit (up 30 0 [28,26,22] (by decide)) 27,resolve unit (up 30 0 [28,26,62] (by decide)) 27⟩⟩⟩,⟨⟨⟨resolve unit (up 30 0 [31,26,14] (by decide)) 27,resolve unit (up 30 0 [31,26,22] (by decide)) 27⟩,⟨resolve unit (up 30 0 [31,26,62] (by decide)) 27,resolve unit (up 30 0 [31,28,26] (by decide)) 27⟩⟩,⟨⟨resolve unit (up 58 0 [56,42,26] (by decide)) 27,resolve unit (up 58 0 [56,50,26] (by decide)) 27⟩,⟨resolve unit (up 58 0 [56,62,26] (by decide)) 27,resolve unit (up 58 0 [59,56,26] (by decide)) 27⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224431x37 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*37)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 26, 36, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*37) ^^^ 2^(2*37)) ||| (mask x s ns ^^^ 2^(2*37+1)))
    (((((D 36 0 [32,44] ∧ (D 36 0 [32,52] ∧ D 36 0 [37,32])) ∧ (D 36 0 [37,38] ∧ (D 36 0 [37,44] ∧ D 36 0 [37,4]))) ∧ ((D 36 0 [37,52] ∧ (D 36 0 [38,32] ∧ D 36 0 [38,44])) ∧ ((D 36 0 [38,4] ∧ D 36 0 [38,52]) ∧ (D 36 0 [44,4] ∧ D 36 0 [44,52])))) ∧ (((D 36 0 [52,4] ∧ (D 37 0 [36,33,45] ∧ D 37 0 [36,33,53])) ∧ (D 37 0 [36,33,5] ∧ (D 37 0 [36,39,33] ∧ D 37 0 [36,39,45]))) ∧ ((D 37 0 [36,39,53] ∧ (D 37 0 [36,39,5] ∧ D 37 0 [36,45,53])) ∧ ((D 37 0 [36,45,5] ∧ D 37 0 [36,53,5]) ∧ (D 38 0 [36,34,46] ∧ D 38 0 [36,34,54]))))) ∧ ((((D 38 0 [36,34,6] ∧ (D 38 0 [36,46,54] ∧ D 38 0 [36,46,6])) ∧ (D 38 0 [36,54,6] ∧ (D 38 0 [39,36,34] ∧ D 38 0 [39,36,46]))) ∧ ((D 38 0 [39,36,54] ∧ (D 38 0 [39,36,6] ∧ D 44 0 [36,60,12])) ∧ ((D 44 0 [40,36,12] ∧ D 44 0 [45,36,12]) ∧ (D 44 0 [45,36,60] ∧ D 44 0 [45,40,36])))) ∧ (((D 44 0 [45,46,36] ∧ (D 44 0 [46,36,12] ∧ D 44 0 [46,36,60])) ∧ (D 44 0 [46,40,36] ∧ (D 52 0 [48,36,20] ∧ D 52 0 [53,36,20]))) ∧ ((D 52 0 [53,48,36] ∧ (D 52 0 [53,54,36] ∧ D 52 0 [53,60,36])) ∧ ((D 52 0 [54,36,20] ∧ D 52 0 [54,48,36]) ∧ (D 52 0 [54,60,36] ∧ D 52 0 [60,36,20])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 36 0 [32,44] (by decide)) 37,⟨resolve unit (up 36 0 [32,52] (by decide)) 37,resolve unit (up 36 0 [37,32] (by decide)) 37⟩⟩,⟨resolve unit (up 36 0 [37,38] (by decide)) 37,⟨resolve unit (up 36 0 [37,44] (by decide)) 37,resolve unit (up 36 0 [37,4] (by decide)) 37⟩⟩⟩,⟨⟨resolve unit (up 36 0 [37,52] (by decide)) 37,⟨resolve unit (up 36 0 [38,32] (by decide)) 37,resolve unit (up 36 0 [38,44] (by decide)) 37⟩⟩,⟨⟨resolve unit (up 36 0 [38,4] (by decide)) 37,resolve unit (up 36 0 [38,52] (by decide)) 37⟩,⟨resolve unit (up 36 0 [44,4] (by decide)) 37,resolve unit (up 36 0 [44,52] (by decide)) 37⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 36 0 [52,4] (by decide)) 37,⟨resolve unit (up 37 0 [36,33,45] (by decide)) 37,resolve unit (up 37 0 [36,33,53] (by decide)) 37⟩⟩,⟨resolve unit (up 37 0 [36,33,5] (by decide)) 37,⟨resolve unit (up 37 0 [36,39,33] (by decide)) 37,resolve unit (up 37 0 [36,39,45] (by decide)) 37⟩⟩⟩,⟨⟨resolve unit (up 37 0 [36,39,53] (by decide)) 37,⟨resolve unit (up 37 0 [36,39,5] (by decide)) 37,resolve unit (up 37 0 [36,45,53] (by decide)) 37⟩⟩,⟨⟨resolve unit (up 37 0 [36,45,5] (by decide)) 37,resolve unit (up 37 0 [36,53,5] (by decide)) 37⟩,⟨resolve unit (up 38 0 [36,34,46] (by decide)) 37,resolve unit (up 38 0 [36,34,54] (by decide)) 37⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 38 0 [36,34,6] (by decide)) 37,⟨resolve unit (up 38 0 [36,46,54] (by decide)) 37,resolve unit (up 38 0 [36,46,6] (by decide)) 37⟩⟩,⟨resolve unit (up 38 0 [36,54,6] (by decide)) 37,⟨resolve unit (up 38 0 [39,36,34] (by decide)) 37,resolve unit (up 38 0 [39,36,46] (by decide)) 37⟩⟩⟩,⟨⟨resolve unit (up 38 0 [39,36,54] (by decide)) 37,⟨resolve unit (up 38 0 [39,36,6] (by decide)) 37,resolve unit (up 44 0 [36,60,12] (by decide)) 37⟩⟩,⟨⟨resolve unit (up 44 0 [40,36,12] (by decide)) 37,resolve unit (up 44 0 [45,36,12] (by decide)) 37⟩,⟨resolve unit (up 44 0 [45,36,60] (by decide)) 37,resolve unit (up 44 0 [45,40,36] (by decide)) 37⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 44 0 [45,46,36] (by decide)) 37,⟨resolve unit (up 44 0 [46,36,12] (by decide)) 37,resolve unit (up 44 0 [46,36,60] (by decide)) 37⟩⟩,⟨resolve unit (up 44 0 [46,40,36] (by decide)) 37,⟨resolve unit (up 52 0 [48,36,20] (by decide)) 37,resolve unit (up 52 0 [53,36,20] (by decide)) 37⟩⟩⟩,⟨⟨resolve unit (up 52 0 [53,48,36] (by decide)) 37,⟨resolve unit (up 52 0 [53,54,36] (by decide)) 37,resolve unit (up 52 0 [53,60,36] (by decide)) 37⟩⟩,⟨⟨resolve unit (up 52 0 [54,36,20] (by decide)) 37,resolve unit (up 52 0 [54,48,36] (by decide)) 37⟩,⟨resolve unit (up 52 0 [54,60,36] (by decide)) 37,resolve unit (up 52 0 [60,36,20] (by decide)) 37⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224431x57 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*57)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 26, 36, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*57) ^^^ 2^(2*57)) ||| (mask x s ns ^^^ 2^(2*57+1)))
    (((((D 40 0 [41,42,56] ∧ D 40 0 [41,44,56]) ∧ (D 40 0 [41,56,8] ∧ (D 40 0 [42,44,56] ∧ D 40 0 [42,56,8]))) ∧ ((D 40 0 [44,56,8] ∧ (D 48 0 [49,50,56] ∧ D 48 0 [49,52,56])) ∧ (D 48 0 [49,56,16] ∧ (D 48 0 [50,52,56] ∧ D 48 0 [50,56,16])))) ∧ (((D 48 0 [52,56,16] ∧ D 56 0 [40,24]) ∧ (D 56 0 [48,24] ∧ (D 56 0 [48,40] ∧ D 56 0 [57,24]))) ∧ ((D 56 0 [57,40] ∧ (D 56 0 [57,48] ∧ D 56 0 [57,58])) ∧ (D 56 0 [57,60] ∧ (D 56 0 [58,40] ∧ D 56 0 [58,48]))))) ∧ ((((D 56 0 [58,60] ∧ D 56 0 [60,24]) ∧ (D 56 0 [60,40] ∧ (D 56 0 [60,48] ∧ D 57 0 [56,41,25]))) ∧ ((D 57 0 [56,49,25] ∧ (D 57 0 [56,49,41] ∧ D 57 0 [56,59,25])) ∧ (D 57 0 [56,59,41] ∧ (D 57 0 [56,59,49] ∧ D 57 0 [56,59,61])))) ∧ (((D 57 0 [56,61,25] ∧ (D 57 0 [56,61,41] ∧ D 57 0 [56,61,49])) ∧ (D 60 0 [56,44,28] ∧ (D 60 0 [56,52,28] ∧ D 60 0 [61,56,28]))) ∧ ((D 60 0 [61,56,44] ∧ (D 60 0 [61,56,52] ∧ D 60 0 [61,62,56])) ∧ (D 60 0 [62,56,28] ∧ (D 60 0 [62,56,44] ∧ D 60 0 [62,56,52])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 40 0 [41,42,56] (by decide)) 57,resolve unit (up 40 0 [41,44,56] (by decide)) 57⟩,⟨resolve unit (up 40 0 [41,56,8] (by decide)) 57,⟨resolve unit (up 40 0 [42,44,56] (by decide)) 57,resolve unit (up 40 0 [42,56,8] (by decide)) 57⟩⟩⟩,⟨⟨resolve unit (up 40 0 [44,56,8] (by decide)) 57,⟨resolve unit (up 48 0 [49,50,56] (by decide)) 57,resolve unit (up 48 0 [49,52,56] (by decide)) 57⟩⟩,⟨resolve unit (up 48 0 [49,56,16] (by decide)) 57,⟨resolve unit (up 48 0 [50,52,56] (by decide)) 57,resolve unit (up 48 0 [50,56,16] (by decide)) 57⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 48 0 [52,56,16] (by decide)) 57,resolve unit (up 56 0 [40,24] (by decide)) 57⟩,⟨resolve unit (up 56 0 [48,24] (by decide)) 57,⟨resolve unit (up 56 0 [48,40] (by decide)) 57,resolve unit (up 56 0 [57,24] (by decide)) 57⟩⟩⟩,⟨⟨resolve unit (up 56 0 [57,40] (by decide)) 57,⟨resolve unit (up 56 0 [57,48] (by decide)) 57,resolve unit (up 56 0 [57,58] (by decide)) 57⟩⟩,⟨resolve unit (up 56 0 [57,60] (by decide)) 57,⟨resolve unit (up 56 0 [58,40] (by decide)) 57,resolve unit (up 56 0 [58,48] (by decide)) 57⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 56 0 [58,60] (by decide)) 57,resolve unit (up 56 0 [60,24] (by decide)) 57⟩,⟨resolve unit (up 56 0 [60,40] (by decide)) 57,⟨resolve unit (up 56 0 [60,48] (by decide)) 57,resolve unit (up 57 0 [56,41,25] (by decide)) 57⟩⟩⟩,⟨⟨resolve unit (up 57 0 [56,49,25] (by decide)) 57,⟨resolve unit (up 57 0 [56,49,41] (by decide)) 57,resolve unit (up 57 0 [56,59,25] (by decide)) 57⟩⟩,⟨resolve unit (up 57 0 [56,59,41] (by decide)) 57,⟨resolve unit (up 57 0 [56,59,49] (by decide)) 57,resolve unit (up 57 0 [56,59,61] (by decide)) 57⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 57 0 [56,61,25] (by decide)) 57,⟨resolve unit (up 57 0 [56,61,41] (by decide)) 57,resolve unit (up 57 0 [56,61,49] (by decide)) 57⟩⟩,⟨resolve unit (up 60 0 [56,44,28] (by decide)) 57,⟨resolve unit (up 60 0 [56,52,28] (by decide)) 57,resolve unit (up 60 0 [61,56,28] (by decide)) 57⟩⟩⟩,⟨⟨resolve unit (up 60 0 [61,56,44] (by decide)) 57,⟨resolve unit (up 60 0 [61,56,52] (by decide)) 57,resolve unit (up 60 0 [61,62,56] (by decide)) 57⟩⟩,⟨resolve unit (up 60 0 [62,56,28] (by decide)) 57,⟨resolve unit (up 60 0 [62,56,44] (by decide)) 57,resolve unit (up 60 0 [62,56,52] (by decide)) 57⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224431x65 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*65)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 26, 36, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*65) ^^^ 2^(2*65)) ||| (mask x s ns ^^^ 2^(2*65+1)))
    (((((D 0 1 [1,16] ∧ (D 0 1 [1,2] ∧ D 0 1 [1,32])) ∧ (D 0 1 [1,4] ∧ (D 0 1 [1,8] ∧ D 0 1 [16,32]))) ∧ ((D 0 1 [2,16] ∧ (D 0 1 [2,32] ∧ D 0 1 [2,4])) ∧ ((D 0 1 [2,8] ∧ D 0 1 [4,16]) ∧ (D 0 1 [4,32] ∧ D 0 1 [4,8])))) ∧ (((D 0 1 [8,16] ∧ (D 0 1 [8,32] ∧ D 1 1 [0,17,33])) ∧ ((D 1 1 [0,3,17] ∧ D 1 1 [0,3,33]) ∧ (D 1 1 [0,3,5] ∧ D 1 1 [0,3,9]))) ∧ ((D 1 1 [0,5,17] ∧ (D 1 1 [0,5,33] ∧ D 1 1 [0,5,9])) ∧ ((D 1 1 [0,9,17] ∧ D 1 1 [0,9,33]) ∧ (D 16 1 [17,0,48] ∧ D 16 1 [17,18,0]))))) ∧ ((((D 16 1 [17,20,0] ∧ (D 16 1 [18,0,48] ∧ D 16 1 [18,20,0])) ∧ (D 16 1 [20,0,48] ∧ (D 2 1 [0,10,34] ∧ D 2 1 [0,18,34]))) ∧ ((D 2 1 [0,6,10] ∧ (D 2 1 [0,6,18] ∧ D 2 1 [0,6,34])) ∧ ((D 2 1 [3,0,10] ∧ D 2 1 [3,0,18]) ∧ (D 2 1 [3,0,34] ∧ D 2 1 [3,0,6])))) ∧ (((D 32 1 [33,36,0] ∧ (D 32 1 [34,36,0] ∧ D 32 1 [36,40,0])) ∧ ((D 32 1 [36,48,0] ∧ D 4 1 [0,12,36]) ∧ (D 4 1 [0,20,36] ∧ D 4 1 [5,0,36]))) ∧ ((D 4 1 [6,0,36] ∧ (D 8 1 [10,0,40] ∧ D 8 1 [10,12,0])) ∧ ((D 8 1 [12,0,40] ∧ D 8 1 [9,0,40]) ∧ (D 8 1 [9,10,0] ∧ D 8 1 [9,12,0])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 0 1 [1,16] (by decide)) 65,⟨resolve unit (up 0 1 [1,2] (by decide)) 65,resolve unit (up 0 1 [1,32] (by decide)) 65⟩⟩,⟨resolve unit (up 0 1 [1,4] (by decide)) 65,⟨resolve unit (up 0 1 [1,8] (by decide)) 65,resolve unit (up 0 1 [16,32] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 0 1 [2,16] (by decide)) 65,⟨resolve unit (up 0 1 [2,32] (by decide)) 65,resolve unit (up 0 1 [2,4] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 0 1 [2,8] (by decide)) 65,resolve unit (up 0 1 [4,16] (by decide)) 65⟩,⟨resolve unit (up 0 1 [4,32] (by decide)) 65,resolve unit (up 0 1 [4,8] (by decide)) 65⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 0 1 [8,16] (by decide)) 65,⟨resolve unit (up 0 1 [8,32] (by decide)) 65,resolve unit (up 1 1 [0,17,33] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 1 1 [0,3,17] (by decide)) 65,resolve unit (up 1 1 [0,3,33] (by decide)) 65⟩,⟨resolve unit (up 1 1 [0,3,5] (by decide)) 65,resolve unit (up 1 1 [0,3,9] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 1 1 [0,5,17] (by decide)) 65,⟨resolve unit (up 1 1 [0,5,33] (by decide)) 65,resolve unit (up 1 1 [0,5,9] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 1 1 [0,9,17] (by decide)) 65,resolve unit (up 1 1 [0,9,33] (by decide)) 65⟩,⟨resolve unit (up 16 1 [17,0,48] (by decide)) 65,resolve unit (up 16 1 [17,18,0] (by decide)) 65⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 16 1 [17,20,0] (by decide)) 65,⟨resolve unit (up 16 1 [18,0,48] (by decide)) 65,resolve unit (up 16 1 [18,20,0] (by decide)) 65⟩⟩,⟨resolve unit (up 16 1 [20,0,48] (by decide)) 65,⟨resolve unit (up 2 1 [0,10,34] (by decide)) 65,resolve unit (up 2 1 [0,18,34] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 2 1 [0,6,10] (by decide)) 65,⟨resolve unit (up 2 1 [0,6,18] (by decide)) 65,resolve unit (up 2 1 [0,6,34] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 2 1 [3,0,10] (by decide)) 65,resolve unit (up 2 1 [3,0,18] (by decide)) 65⟩,⟨resolve unit (up 2 1 [3,0,34] (by decide)) 65,resolve unit (up 2 1 [3,0,6] (by decide)) 65⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 32 1 [33,36,0] (by decide)) 65,⟨resolve unit (up 32 1 [34,36,0] (by decide)) 65,resolve unit (up 32 1 [36,40,0] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 32 1 [36,48,0] (by decide)) 65,resolve unit (up 4 1 [0,12,36] (by decide)) 65⟩,⟨resolve unit (up 4 1 [0,20,36] (by decide)) 65,resolve unit (up 4 1 [5,0,36] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 4 1 [6,0,36] (by decide)) 65,⟨resolve unit (up 8 1 [10,0,40] (by decide)) 65,resolve unit (up 8 1 [10,12,0] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 8 1 [12,0,40] (by decide)) 65,resolve unit (up 8 1 [9,0,40] (by decide)) 65⟩,⟨resolve unit (up 8 1 [9,10,0] (by decide)) 65,resolve unit (up 8 1 [9,12,0] (by decide)) 65⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224431x91 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*91)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 26, 36, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*91) ^^^ 2^(2*91)) ||| (mask x s ns ^^^ 2^(2*91+1)))
    (((((D 10 1 [11,14,26] ∧ (D 10 1 [11,2,26] ∧ D 10 1 [11,26,42])) ∧ ((D 10 1 [11,8,26] ∧ D 10 1 [14,2,26]) ∧ (D 10 1 [14,26,42] ∧ D 10 1 [2,26,42]))) ∧ (((D 10 1 [8,14,26] ∧ D 10 1 [8,26,42]) ∧ (D 18 1 [16,22,26] ∧ D 18 1 [16,26,50])) ∧ ((D 18 1 [19,16,26] ∧ D 18 1 [19,22,26]) ∧ (D 18 1 [19,26,2] ∧ D 18 1 [19,26,50])))) ∧ (((D 18 1 [22,26,2] ∧ (D 18 1 [22,26,50] ∧ D 18 1 [26,2,50])) ∧ ((D 24 1 [25,26,56] ∧ D 24 1 [26,16,56]) ∧ (D 24 1 [26,28,56] ∧ D 24 1 [26,8,56]))) ∧ (((D 26 1 [10,58] ∧ D 26 1 [18,10]) ∧ (D 26 1 [18,58] ∧ D 26 1 [24,10])) ∧ ((D 26 1 [24,18] ∧ D 26 1 [24,30]) ∧ (D 26 1 [27,10] ∧ D 26 1 [27,18]))))) ∧ ((((D 26 1 [27,24] ∧ (D 26 1 [27,30] ∧ D 26 1 [27,58])) ∧ ((D 26 1 [30,10] ∧ D 26 1 [30,18]) ∧ (D 26 1 [30,58] ∧ D 27 1 [26,11,59]))) ∧ (((D 27 1 [26,19,11] ∧ D 27 1 [26,19,59]) ∧ (D 27 1 [26,25,11] ∧ D 27 1 [26,25,19])) ∧ ((D 27 1 [26,25,31] ∧ D 27 1 [26,25,59]) ∧ (D 27 1 [26,31,11] ∧ D 27 1 [26,31,19])))) ∧ (((D 27 1 [26,31,59] ∧ (D 30 1 [26,14,62] ∧ D 30 1 [26,22,14])) ∧ ((D 30 1 [26,22,62] ∧ D 30 1 [28,26,14]) ∧ (D 30 1 [28,26,22] ∧ D 30 1 [28,26,62]))) ∧ (((D 30 1 [31,26,14] ∧ D 30 1 [31,26,22]) ∧ (D 30 1 [31,26,62] ∧ D 30 1 [31,28,26])) ∧ ((D 58 1 [56,42,26] ∧ D 58 1 [56,50,26]) ∧ (D 58 1 [56,62,26] ∧ D 58 1 [59,56,26])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 10 1 [11,14,26] (by decide)) 91,⟨resolve unit (up 10 1 [11,2,26] (by decide)) 91,resolve unit (up 10 1 [11,26,42] (by decide)) 91⟩⟩,⟨⟨resolve unit (up 10 1 [11,8,26] (by decide)) 91,resolve unit (up 10 1 [14,2,26] (by decide)) 91⟩,⟨resolve unit (up 10 1 [14,26,42] (by decide)) 91,resolve unit (up 10 1 [2,26,42] (by decide)) 91⟩⟩⟩,⟨⟨⟨resolve unit (up 10 1 [8,14,26] (by decide)) 91,resolve unit (up 10 1 [8,26,42] (by decide)) 91⟩,⟨resolve unit (up 18 1 [16,22,26] (by decide)) 91,resolve unit (up 18 1 [16,26,50] (by decide)) 91⟩⟩,⟨⟨resolve unit (up 18 1 [19,16,26] (by decide)) 91,resolve unit (up 18 1 [19,22,26] (by decide)) 91⟩,⟨resolve unit (up 18 1 [19,26,2] (by decide)) 91,resolve unit (up 18 1 [19,26,50] (by decide)) 91⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 18 1 [22,26,2] (by decide)) 91,⟨resolve unit (up 18 1 [22,26,50] (by decide)) 91,resolve unit (up 18 1 [26,2,50] (by decide)) 91⟩⟩,⟨⟨resolve unit (up 24 1 [25,26,56] (by decide)) 91,resolve unit (up 24 1 [26,16,56] (by decide)) 91⟩,⟨resolve unit (up 24 1 [26,28,56] (by decide)) 91,resolve unit (up 24 1 [26,8,56] (by decide)) 91⟩⟩⟩,⟨⟨⟨resolve unit (up 26 1 [10,58] (by decide)) 91,resolve unit (up 26 1 [18,10] (by decide)) 91⟩,⟨resolve unit (up 26 1 [18,58] (by decide)) 91,resolve unit (up 26 1 [24,10] (by decide)) 91⟩⟩,⟨⟨resolve unit (up 26 1 [24,18] (by decide)) 91,resolve unit (up 26 1 [24,30] (by decide)) 91⟩,⟨resolve unit (up 26 1 [27,10] (by decide)) 91,resolve unit (up 26 1 [27,18] (by decide)) 91⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 26 1 [27,24] (by decide)) 91,⟨resolve unit (up 26 1 [27,30] (by decide)) 91,resolve unit (up 26 1 [27,58] (by decide)) 91⟩⟩,⟨⟨resolve unit (up 26 1 [30,10] (by decide)) 91,resolve unit (up 26 1 [30,18] (by decide)) 91⟩,⟨resolve unit (up 26 1 [30,58] (by decide)) 91,resolve unit (up 27 1 [26,11,59] (by decide)) 91⟩⟩⟩,⟨⟨⟨resolve unit (up 27 1 [26,19,11] (by decide)) 91,resolve unit (up 27 1 [26,19,59] (by decide)) 91⟩,⟨resolve unit (up 27 1 [26,25,11] (by decide)) 91,resolve unit (up 27 1 [26,25,19] (by decide)) 91⟩⟩,⟨⟨resolve unit (up 27 1 [26,25,31] (by decide)) 91,resolve unit (up 27 1 [26,25,59] (by decide)) 91⟩,⟨resolve unit (up 27 1 [26,31,11] (by decide)) 91,resolve unit (up 27 1 [26,31,19] (by decide)) 91⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 27 1 [26,31,59] (by decide)) 91,⟨resolve unit (up 30 1 [26,14,62] (by decide)) 91,resolve unit (up 30 1 [26,22,14] (by decide)) 91⟩⟩,⟨⟨resolve unit (up 30 1 [26,22,62] (by decide)) 91,resolve unit (up 30 1 [28,26,14] (by decide)) 91⟩,⟨resolve unit (up 30 1 [28,26,22] (by decide)) 91,resolve unit (up 30 1 [28,26,62] (by decide)) 91⟩⟩⟩,⟨⟨⟨resolve unit (up 30 1 [31,26,14] (by decide)) 91,resolve unit (up 30 1 [31,26,22] (by decide)) 91⟩,⟨resolve unit (up 30 1 [31,26,62] (by decide)) 91,resolve unit (up 30 1 [31,28,26] (by decide)) 91⟩⟩,⟨⟨resolve unit (up 58 1 [56,42,26] (by decide)) 91,resolve unit (up 58 1 [56,50,26] (by decide)) 91⟩,⟨resolve unit (up 58 1 [56,62,26] (by decide)) 91,resolve unit (up 58 1 [59,56,26] (by decide)) 91⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224431x101 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*101)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 26, 36, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*101) ^^^ 2^(2*101)) ||| (mask x s ns ^^^ 2^(2*101+1)))
    (((((D 36 1 [32,44] ∧ (D 36 1 [32,52] ∧ D 36 1 [37,32])) ∧ (D 36 1 [37,38] ∧ (D 36 1 [37,44] ∧ D 36 1 [37,4]))) ∧ ((D 36 1 [37,52] ∧ (D 36 1 [38,32] ∧ D 36 1 [38,44])) ∧ ((D 36 1 [38,4] ∧ D 36 1 [38,52]) ∧ (D 36 1 [44,4] ∧ D 36 1 [44,52])))) ∧ (((D 36 1 [52,4] ∧ (D 37 1 [36,33,45] ∧ D 37 1 [36,33,53])) ∧ (D 37 1 [36,33,5] ∧ (D 37 1 [36,39,33] ∧ D 37 1 [36,39,45]))) ∧ ((D 37 1 [36,39,53] ∧ (D 37 1 [36,39,5] ∧ D 37 1 [36,45,53])) ∧ ((D 37 1 [36,45,5] ∧ D 37 1 [36,53,5]) ∧ (D 38 1 [36,34,46] ∧ D 38 1 [36,34,54]))))) ∧ ((((D 38 1 [36,34,6] ∧ (D 38 1 [36,46,54] ∧ D 38 1 [36,46,6])) ∧ (D 38 1 [36,54,6] ∧ (D 38 1 [39,36,34] ∧ D 38 1 [39,36,46]))) ∧ ((D 38 1 [39,36,54] ∧ (D 38 1 [39,36,6] ∧ D 44 1 [36,60,12])) ∧ ((D 44 1 [40,36,12] ∧ D 44 1 [45,36,12]) ∧ (D 44 1 [45,36,60] ∧ D 44 1 [45,40,36])))) ∧ (((D 44 1 [45,46,36] ∧ (D 44 1 [46,36,12] ∧ D 44 1 [46,36,60])) ∧ (D 44 1 [46,40,36] ∧ (D 52 1 [48,36,20] ∧ D 52 1 [53,36,20]))) ∧ ((D 52 1 [53,48,36] ∧ (D 52 1 [53,54,36] ∧ D 52 1 [53,60,36])) ∧ ((D 52 1 [54,36,20] ∧ D 52 1 [54,48,36]) ∧ (D 52 1 [54,60,36] ∧ D 52 1 [60,36,20])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 36 1 [32,44] (by decide)) 101,⟨resolve unit (up 36 1 [32,52] (by decide)) 101,resolve unit (up 36 1 [37,32] (by decide)) 101⟩⟩,⟨resolve unit (up 36 1 [37,38] (by decide)) 101,⟨resolve unit (up 36 1 [37,44] (by decide)) 101,resolve unit (up 36 1 [37,4] (by decide)) 101⟩⟩⟩,⟨⟨resolve unit (up 36 1 [37,52] (by decide)) 101,⟨resolve unit (up 36 1 [38,32] (by decide)) 101,resolve unit (up 36 1 [38,44] (by decide)) 101⟩⟩,⟨⟨resolve unit (up 36 1 [38,4] (by decide)) 101,resolve unit (up 36 1 [38,52] (by decide)) 101⟩,⟨resolve unit (up 36 1 [44,4] (by decide)) 101,resolve unit (up 36 1 [44,52] (by decide)) 101⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 36 1 [52,4] (by decide)) 101,⟨resolve unit (up 37 1 [36,33,45] (by decide)) 101,resolve unit (up 37 1 [36,33,53] (by decide)) 101⟩⟩,⟨resolve unit (up 37 1 [36,33,5] (by decide)) 101,⟨resolve unit (up 37 1 [36,39,33] (by decide)) 101,resolve unit (up 37 1 [36,39,45] (by decide)) 101⟩⟩⟩,⟨⟨resolve unit (up 37 1 [36,39,53] (by decide)) 101,⟨resolve unit (up 37 1 [36,39,5] (by decide)) 101,resolve unit (up 37 1 [36,45,53] (by decide)) 101⟩⟩,⟨⟨resolve unit (up 37 1 [36,45,5] (by decide)) 101,resolve unit (up 37 1 [36,53,5] (by decide)) 101⟩,⟨resolve unit (up 38 1 [36,34,46] (by decide)) 101,resolve unit (up 38 1 [36,34,54] (by decide)) 101⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 38 1 [36,34,6] (by decide)) 101,⟨resolve unit (up 38 1 [36,46,54] (by decide)) 101,resolve unit (up 38 1 [36,46,6] (by decide)) 101⟩⟩,⟨resolve unit (up 38 1 [36,54,6] (by decide)) 101,⟨resolve unit (up 38 1 [39,36,34] (by decide)) 101,resolve unit (up 38 1 [39,36,46] (by decide)) 101⟩⟩⟩,⟨⟨resolve unit (up 38 1 [39,36,54] (by decide)) 101,⟨resolve unit (up 38 1 [39,36,6] (by decide)) 101,resolve unit (up 44 1 [36,60,12] (by decide)) 101⟩⟩,⟨⟨resolve unit (up 44 1 [40,36,12] (by decide)) 101,resolve unit (up 44 1 [45,36,12] (by decide)) 101⟩,⟨resolve unit (up 44 1 [45,36,60] (by decide)) 101,resolve unit (up 44 1 [45,40,36] (by decide)) 101⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 44 1 [45,46,36] (by decide)) 101,⟨resolve unit (up 44 1 [46,36,12] (by decide)) 101,resolve unit (up 44 1 [46,36,60] (by decide)) 101⟩⟩,⟨resolve unit (up 44 1 [46,40,36] (by decide)) 101,⟨resolve unit (up 52 1 [48,36,20] (by decide)) 101,resolve unit (up 52 1 [53,36,20] (by decide)) 101⟩⟩⟩,⟨⟨resolve unit (up 52 1 [53,48,36] (by decide)) 101,⟨resolve unit (up 52 1 [53,54,36] (by decide)) 101,resolve unit (up 52 1 [53,60,36] (by decide)) 101⟩⟩,⟨⟨resolve unit (up 52 1 [54,36,20] (by decide)) 101,resolve unit (up 52 1 [54,48,36] (by decide)) 101⟩,⟨resolve unit (up 52 1 [54,60,36] (by decide)) 101,resolve unit (up 52 1 [60,36,20] (by decide)) 101⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224431x121 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*121)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 26, 36, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*121) ^^^ 2^(2*121)) ||| (mask x s ns ^^^ 2^(2*121+1)))
    (((((D 40 1 [41,42,56] ∧ D 40 1 [41,44,56]) ∧ (D 40 1 [41,56,8] ∧ (D 40 1 [42,44,56] ∧ D 40 1 [42,56,8]))) ∧ ((D 40 1 [44,56,8] ∧ (D 48 1 [49,50,56] ∧ D 48 1 [49,52,56])) ∧ (D 48 1 [49,56,16] ∧ (D 48 1 [50,52,56] ∧ D 48 1 [50,56,16])))) ∧ (((D 48 1 [52,56,16] ∧ (D 56 1 [40,24] ∧ D 56 1 [48,24])) ∧ (D 56 1 [48,40] ∧ (D 56 1 [57,24] ∧ D 56 1 [57,40]))) ∧ ((D 56 1 [57,48] ∧ (D 56 1 [57,58] ∧ D 56 1 [57,60])) ∧ (D 56 1 [58,24] ∧ (D 56 1 [58,40] ∧ D 56 1 [58,48]))))) ∧ ((((D 56 1 [58,60] ∧ D 56 1 [60,24]) ∧ (D 56 1 [60,40] ∧ (D 56 1 [60,48] ∧ D 57 1 [56,41,25]))) ∧ ((D 57 1 [56,49,25] ∧ (D 57 1 [56,49,41] ∧ D 57 1 [56,59,25])) ∧ (D 57 1 [56,59,41] ∧ (D 57 1 [56,59,49] ∧ D 57 1 [56,59,61])))) ∧ (((D 57 1 [56,61,25] ∧ (D 57 1 [56,61,41] ∧ D 57 1 [56,61,49])) ∧ (D 60 1 [56,44,28] ∧ (D 60 1 [56,52,28] ∧ D 60 1 [61,56,28]))) ∧ ((D 60 1 [61,56,44] ∧ (D 60 1 [61,56,52] ∧ D 60 1 [61,62,56])) ∧ (D 60 1 [62,56,28] ∧ (D 60 1 [62,56,44] ∧ D 60 1 [62,56,52])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 40 1 [41,42,56] (by decide)) 121,resolve unit (up 40 1 [41,44,56] (by decide)) 121⟩,⟨resolve unit (up 40 1 [41,56,8] (by decide)) 121,⟨resolve unit (up 40 1 [42,44,56] (by decide)) 121,resolve unit (up 40 1 [42,56,8] (by decide)) 121⟩⟩⟩,⟨⟨resolve unit (up 40 1 [44,56,8] (by decide)) 121,⟨resolve unit (up 48 1 [49,50,56] (by decide)) 121,resolve unit (up 48 1 [49,52,56] (by decide)) 121⟩⟩,⟨resolve unit (up 48 1 [49,56,16] (by decide)) 121,⟨resolve unit (up 48 1 [50,52,56] (by decide)) 121,resolve unit (up 48 1 [50,56,16] (by decide)) 121⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 48 1 [52,56,16] (by decide)) 121,⟨resolve unit (up 56 1 [40,24] (by decide)) 121,resolve unit (up 56 1 [48,24] (by decide)) 121⟩⟩,⟨resolve unit (up 56 1 [48,40] (by decide)) 121,⟨resolve unit (up 56 1 [57,24] (by decide)) 121,resolve unit (up 56 1 [57,40] (by decide)) 121⟩⟩⟩,⟨⟨resolve unit (up 56 1 [57,48] (by decide)) 121,⟨resolve unit (up 56 1 [57,58] (by decide)) 121,resolve unit (up 56 1 [57,60] (by decide)) 121⟩⟩,⟨resolve unit (up 56 1 [58,24] (by decide)) 121,⟨resolve unit (up 56 1 [58,40] (by decide)) 121,resolve unit (up 56 1 [58,48] (by decide)) 121⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 56 1 [58,60] (by decide)) 121,resolve unit (up 56 1 [60,24] (by decide)) 121⟩,⟨resolve unit (up 56 1 [60,40] (by decide)) 121,⟨resolve unit (up 56 1 [60,48] (by decide)) 121,resolve unit (up 57 1 [56,41,25] (by decide)) 121⟩⟩⟩,⟨⟨resolve unit (up 57 1 [56,49,25] (by decide)) 121,⟨resolve unit (up 57 1 [56,49,41] (by decide)) 121,resolve unit (up 57 1 [56,59,25] (by decide)) 121⟩⟩,⟨resolve unit (up 57 1 [56,59,41] (by decide)) 121,⟨resolve unit (up 57 1 [56,59,49] (by decide)) 121,resolve unit (up 57 1 [56,59,61] (by decide)) 121⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 57 1 [56,61,25] (by decide)) 121,⟨resolve unit (up 57 1 [56,61,41] (by decide)) 121,resolve unit (up 57 1 [56,61,49] (by decide)) 121⟩⟩,⟨resolve unit (up 60 1 [56,44,28] (by decide)) 121,⟨resolve unit (up 60 1 [56,52,28] (by decide)) 121,resolve unit (up 60 1 [61,56,28] (by decide)) 121⟩⟩⟩,⟨⟨resolve unit (up 60 1 [61,56,44] (by decide)) 121,⟨resolve unit (up 60 1 [61,56,52] (by decide)) 121,resolve unit (up 60 1 [61,62,56] (by decide)) 121⟩⟩,⟨resolve unit (up 60 1 [62,56,28] (by decide)) 121,⟨resolve unit (up 60 1 [62,56,44] (by decide)) 121,resolve unit (up 60 1 [62,56,52] (by decide)) 121⟩⟩⟩⟩⟩⟩
