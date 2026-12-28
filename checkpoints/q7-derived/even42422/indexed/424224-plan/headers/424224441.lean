import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 61, 6, 56] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 28 → ¬f 64 → False)
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 61, 6, 56] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 28 → ¬f 64 → False)
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 61, 6, 56] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 64 → ¬f 84 → False)
def H4 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 61, 6, 56] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 64 → f 84 → False)
section
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro g1 g2 g3 g4 z inj adj a b c d e len hb hc hd sh he
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h64 : f 64
  · by_cases h84 : f 84
    · exact g4 z inj adj a b c d e len hb hc hd sh he h64 h84
    · exact g3 z inj adj a b c d e len hb hc hd sh he h64 h84
  · by_cases h28 : f 28
    · exact g2 z inj adj a b c d e len hb hc hd sh he h28 h64
    · exact g1 z inj adj a b c d e len hb hc hd sh he h28 h64
end
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1

namespace Q7.Orbit123555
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


end Q7.Orbit123555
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
theorem C4Bank424224441x1 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*1)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 61, 6, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*1) ^^^ 2^(2*1)) ||| (mask x s ns ^^^ 2^(2*1+1)))
    (((((D 0 0 [1,16] ∧ (D 0 0 [1,2] ∧ D 0 0 [1,32])) ∧ ((D 0 0 [1,4] ∧ D 0 0 [1,8]) ∧ (D 0 0 [16,32] ∧ D 0 0 [2,16]))) ∧ ((D 0 0 [2,32] ∧ (D 0 0 [2,8] ∧ D 0 0 [4,16])) ∧ ((D 0 0 [4,32] ∧ D 0 0 [4,8]) ∧ (D 0 0 [8,16] ∧ D 0 0 [8,32])))) ∧ (((D 1 0 [0,17,33] ∧ (D 1 0 [0,3,17] ∧ D 1 0 [0,3,33])) ∧ ((D 1 0 [0,3,5] ∧ D 1 0 [0,3,9]) ∧ (D 1 0 [0,5,17] ∧ D 1 0 [0,5,33]))) ∧ (((D 1 0 [0,5,9] ∧ D 1 0 [0,9,17]) ∧ (D 1 0 [0,9,33] ∧ D 16 0 [17,0,48])) ∧ ((D 16 0 [17,18,0] ∧ D 16 0 [17,20,0]) ∧ (D 16 0 [17,24,0] ∧ D 16 0 [18,0,48]))))) ∧ ((((D 16 0 [18,20,0] ∧ (D 16 0 [18,24,0] ∧ D 16 0 [20,0,48])) ∧ ((D 16 0 [20,24,0] ∧ D 2 0 [0,6,10]) ∧ (D 2 0 [0,6,18] ∧ D 2 0 [0,6,34]))) ∧ (((D 2 0 [3,0,6] ∧ D 32 0 [33,34,0]) ∧ (D 32 0 [33,36,0] ∧ D 32 0 [33,40,0])) ∧ ((D 32 0 [33,48,0] ∧ D 32 0 [34,36,0]) ∧ (D 32 0 [34,40,0] ∧ D 32 0 [34,48,0])))) ∧ (((D 32 0 [36,40,0] ∧ (D 32 0 [36,48,0] ∧ D 4 0 [5,6,0])) ∧ ((D 4 0 [6,0,12] ∧ D 4 0 [6,0,20]) ∧ (D 4 0 [6,0,36] ∧ D 8 0 [10,0,24]))) ∧ (((D 8 0 [10,0,40] ∧ D 8 0 [10,12,0]) ∧ (D 8 0 [12,0,24] ∧ D 8 0 [12,0,40])) ∧ ((D 8 0 [9,0,24] ∧ D 8 0 [9,0,40]) ∧ (D 8 0 [9,10,0] ∧ D 8 0 [9,12,0])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 0 0 [1,16] (by decide)) 1,⟨resolve unit (up 0 0 [1,2] (by decide)) 1,resolve unit (up 0 0 [1,32] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 0 0 [1,4] (by decide)) 1,resolve unit (up 0 0 [1,8] (by decide)) 1⟩,⟨resolve unit (up 0 0 [16,32] (by decide)) 1,resolve unit (up 0 0 [2,16] (by decide)) 1⟩⟩⟩,⟨⟨resolve unit (up 0 0 [2,32] (by decide)) 1,⟨resolve unit (up 0 0 [2,8] (by decide)) 1,resolve unit (up 0 0 [4,16] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 0 0 [4,32] (by decide)) 1,resolve unit (up 0 0 [4,8] (by decide)) 1⟩,⟨resolve unit (up 0 0 [8,16] (by decide)) 1,resolve unit (up 0 0 [8,32] (by decide)) 1⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 1 0 [0,17,33] (by decide)) 1,⟨resolve unit (up 1 0 [0,3,17] (by decide)) 1,resolve unit (up 1 0 [0,3,33] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 1 0 [0,3,5] (by decide)) 1,resolve unit (up 1 0 [0,3,9] (by decide)) 1⟩,⟨resolve unit (up 1 0 [0,5,17] (by decide)) 1,resolve unit (up 1 0 [0,5,33] (by decide)) 1⟩⟩⟩,⟨⟨⟨resolve unit (up 1 0 [0,5,9] (by decide)) 1,resolve unit (up 1 0 [0,9,17] (by decide)) 1⟩,⟨resolve unit (up 1 0 [0,9,33] (by decide)) 1,resolve unit (up 16 0 [17,0,48] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 16 0 [17,18,0] (by decide)) 1,resolve unit (up 16 0 [17,20,0] (by decide)) 1⟩,⟨resolve unit (up 16 0 [17,24,0] (by decide)) 1,resolve unit (up 16 0 [18,0,48] (by decide)) 1⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 16 0 [18,20,0] (by decide)) 1,⟨resolve unit (up 16 0 [18,24,0] (by decide)) 1,resolve unit (up 16 0 [20,0,48] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 16 0 [20,24,0] (by decide)) 1,resolve unit (up 2 0 [0,6,10] (by decide)) 1⟩,⟨resolve unit (up 2 0 [0,6,18] (by decide)) 1,resolve unit (up 2 0 [0,6,34] (by decide)) 1⟩⟩⟩,⟨⟨⟨resolve unit (up 2 0 [3,0,6] (by decide)) 1,resolve unit (up 32 0 [33,34,0] (by decide)) 1⟩,⟨resolve unit (up 32 0 [33,36,0] (by decide)) 1,resolve unit (up 32 0 [33,40,0] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 32 0 [33,48,0] (by decide)) 1,resolve unit (up 32 0 [34,36,0] (by decide)) 1⟩,⟨resolve unit (up 32 0 [34,40,0] (by decide)) 1,resolve unit (up 32 0 [34,48,0] (by decide)) 1⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 32 0 [36,40,0] (by decide)) 1,⟨resolve unit (up 32 0 [36,48,0] (by decide)) 1,resolve unit (up 4 0 [5,6,0] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 4 0 [6,0,12] (by decide)) 1,resolve unit (up 4 0 [6,0,20] (by decide)) 1⟩,⟨resolve unit (up 4 0 [6,0,36] (by decide)) 1,resolve unit (up 8 0 [10,0,24] (by decide)) 1⟩⟩⟩,⟨⟨⟨resolve unit (up 8 0 [10,0,40] (by decide)) 1,resolve unit (up 8 0 [10,12,0] (by decide)) 1⟩,⟨resolve unit (up 8 0 [12,0,24] (by decide)) 1,resolve unit (up 8 0 [12,0,40] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 8 0 [9,0,24] (by decide)) 1,resolve unit (up 8 0 [9,0,40] (by decide)) 1⟩,⟨resolve unit (up 8 0 [9,10,0] (by decide)) 1,resolve unit (up 8 0 [9,12,0] (by decide)) 1⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224441x7 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*7)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 61, 6, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*7) ^^^ 2^(2*7)) ||| (mask x s ns ^^^ 2^(2*7+1)))
    (((((D 14 0 [10,6,30] ∧ (D 14 0 [10,6,46] ∧ D 14 0 [12,10,6])) ∧ (D 14 0 [12,6,30] ∧ (D 14 0 [12,6,46] ∧ D 14 0 [15,10,6]))) ∧ ((D 14 0 [15,12,6] ∧ (D 14 0 [15,6,30] ∧ D 14 0 [15,6,46])) ∧ ((D 14 0 [6,30,46] ∧ D 22 0 [18,30,6]) ∧ (D 22 0 [18,6,54] ∧ D 22 0 [20,18,6])))) ∧ (((D 22 0 [20,30,6] ∧ (D 22 0 [20,6,54] ∧ D 22 0 [23,18,6])) ∧ ((D 22 0 [23,20,6] ∧ D 22 0 [23,30,6]) ∧ (D 22 0 [23,6,54] ∧ D 22 0 [30,6,54]))) ∧ ((D 38 0 [34,46,6] ∧ (D 38 0 [34,54,6] ∧ D 38 0 [36,34,6])) ∧ ((D 38 0 [36,46,6] ∧ D 38 0 [36,54,6]) ∧ (D 38 0 [39,34,6] ∧ D 38 0 [39,36,6]))))) ∧ ((((D 38 0 [39,46,6] ∧ (D 38 0 [39,54,6] ∧ D 38 0 [46,54,6])) ∧ ((D 6 0 [14,22] ∧ D 6 0 [14,38]) ∧ (D 6 0 [2,14] ∧ D 6 0 [2,22]))) ∧ ((D 6 0 [2,38] ∧ (D 6 0 [22,38] ∧ D 6 0 [4,14])) ∧ ((D 6 0 [4,22] ∧ D 6 0 [4,2]) ∧ (D 6 0 [4,38] ∧ D 6 0 [7,14])))) ∧ (((D 6 0 [7,22] ∧ (D 6 0 [7,2] ∧ D 6 0 [7,38])) ∧ ((D 6 0 [7,4] ∧ D 7 0 [6,15,23]) ∧ (D 7 0 [6,15,39] ∧ D 7 0 [6,23,39]))) ∧ ((D 7 0 [6,3,15] ∧ (D 7 0 [6,3,23] ∧ D 7 0 [6,3,39])) ∧ ((D 7 0 [6,5,15] ∧ D 7 0 [6,5,23]) ∧ (D 7 0 [6,5,39] ∧ D 7 0 [6,5,3])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 14 0 [10,6,30] (by decide)) 7,⟨resolve unit (up 14 0 [10,6,46] (by decide)) 7,resolve unit (up 14 0 [12,10,6] (by decide)) 7⟩⟩,⟨resolve unit (up 14 0 [12,6,30] (by decide)) 7,⟨resolve unit (up 14 0 [12,6,46] (by decide)) 7,resolve unit (up 14 0 [15,10,6] (by decide)) 7⟩⟩⟩,⟨⟨resolve unit (up 14 0 [15,12,6] (by decide)) 7,⟨resolve unit (up 14 0 [15,6,30] (by decide)) 7,resolve unit (up 14 0 [15,6,46] (by decide)) 7⟩⟩,⟨⟨resolve unit (up 14 0 [6,30,46] (by decide)) 7,resolve unit (up 22 0 [18,30,6] (by decide)) 7⟩,⟨resolve unit (up 22 0 [18,6,54] (by decide)) 7,resolve unit (up 22 0 [20,18,6] (by decide)) 7⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 22 0 [20,30,6] (by decide)) 7,⟨resolve unit (up 22 0 [20,6,54] (by decide)) 7,resolve unit (up 22 0 [23,18,6] (by decide)) 7⟩⟩,⟨⟨resolve unit (up 22 0 [23,20,6] (by decide)) 7,resolve unit (up 22 0 [23,30,6] (by decide)) 7⟩,⟨resolve unit (up 22 0 [23,6,54] (by decide)) 7,resolve unit (up 22 0 [30,6,54] (by decide)) 7⟩⟩⟩,⟨⟨resolve unit (up 38 0 [34,46,6] (by decide)) 7,⟨resolve unit (up 38 0 [34,54,6] (by decide)) 7,resolve unit (up 38 0 [36,34,6] (by decide)) 7⟩⟩,⟨⟨resolve unit (up 38 0 [36,46,6] (by decide)) 7,resolve unit (up 38 0 [36,54,6] (by decide)) 7⟩,⟨resolve unit (up 38 0 [39,34,6] (by decide)) 7,resolve unit (up 38 0 [39,36,6] (by decide)) 7⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 38 0 [39,46,6] (by decide)) 7,⟨resolve unit (up 38 0 [39,54,6] (by decide)) 7,resolve unit (up 38 0 [46,54,6] (by decide)) 7⟩⟩,⟨⟨resolve unit (up 6 0 [14,22] (by decide)) 7,resolve unit (up 6 0 [14,38] (by decide)) 7⟩,⟨resolve unit (up 6 0 [2,14] (by decide)) 7,resolve unit (up 6 0 [2,22] (by decide)) 7⟩⟩⟩,⟨⟨resolve unit (up 6 0 [2,38] (by decide)) 7,⟨resolve unit (up 6 0 [22,38] (by decide)) 7,resolve unit (up 6 0 [4,14] (by decide)) 7⟩⟩,⟨⟨resolve unit (up 6 0 [4,22] (by decide)) 7,resolve unit (up 6 0 [4,2] (by decide)) 7⟩,⟨resolve unit (up 6 0 [4,38] (by decide)) 7,resolve unit (up 6 0 [7,14] (by decide)) 7⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 6 0 [7,22] (by decide)) 7,⟨resolve unit (up 6 0 [7,2] (by decide)) 7,resolve unit (up 6 0 [7,38] (by decide)) 7⟩⟩,⟨⟨resolve unit (up 6 0 [7,4] (by decide)) 7,resolve unit (up 7 0 [6,15,23] (by decide)) 7⟩,⟨resolve unit (up 7 0 [6,15,39] (by decide)) 7,resolve unit (up 7 0 [6,23,39] (by decide)) 7⟩⟩⟩,⟨⟨resolve unit (up 7 0 [6,3,15] (by decide)) 7,⟨resolve unit (up 7 0 [6,3,23] (by decide)) 7,resolve unit (up 7 0 [6,3,39] (by decide)) 7⟩⟩,⟨⟨resolve unit (up 7 0 [6,5,15] (by decide)) 7,resolve unit (up 7 0 [6,5,23] (by decide)) 7⟩,⟨resolve unit (up 7 0 [6,5,39] (by decide)) 7,resolve unit (up 7 0 [6,5,3] (by decide)) 7⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224441x57 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*57)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 61, 6, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*57) ^^^ 2^(2*57)) ||| (mask x s ns ^^^ 2^(2*57+1)))
    (((((D 24 0 [25,16,56] ∧ (D 24 0 [25,26,56] ∧ D 24 0 [25,28,56])) ∧ ((D 24 0 [25,8,56] ∧ D 24 0 [26,16,56]) ∧ (D 24 0 [26,28,56] ∧ D 24 0 [26,8,56]))) ∧ (((D 24 0 [28,16,56] ∧ D 24 0 [28,8,56]) ∧ (D 40 0 [41,32,56] ∧ D 40 0 [41,42,56])) ∧ ((D 40 0 [41,44,56] ∧ D 40 0 [41,56,8]) ∧ (D 40 0 [42,32,56] ∧ D 40 0 [42,44,56])))) ∧ (((D 40 0 [42,56,8] ∧ (D 40 0 [44,32,56] ∧ D 40 0 [44,56,8])) ∧ ((D 48 0 [49,50,56] ∧ D 48 0 [49,52,56]) ∧ (D 48 0 [49,56,16] ∧ D 48 0 [49,56,32]))) ∧ (((D 48 0 [50,52,56] ∧ D 48 0 [50,56,16]) ∧ (D 48 0 [50,56,32] ∧ D 48 0 [52,56,16])) ∧ ((D 48 0 [52,56,32] ∧ D 56 0 [40,24]) ∧ (D 56 0 [48,24] ∧ D 56 0 [48,40]))))) ∧ ((((D 56 0 [57,24] ∧ (D 56 0 [57,40] ∧ D 56 0 [57,48])) ∧ ((D 56 0 [57,58] ∧ D 56 0 [57,60]) ∧ (D 56 0 [58,24] ∧ D 56 0 [58,40]))) ∧ (((D 56 0 [58,48] ∧ D 56 0 [58,60]) ∧ (D 56 0 [60,24] ∧ D 56 0 [60,40])) ∧ ((D 56 0 [60,48] ∧ D 57 0 [56,59,61]) ∧ (D 57 0 [56,61,25] ∧ D 57 0 [56,61,41])))) ∧ (((D 57 0 [56,61,49] ∧ (D 58 0 [56,42,26] ∧ D 58 0 [56,50,26])) ∧ ((D 58 0 [56,50,42] ∧ D 58 0 [56,62,26]) ∧ (D 58 0 [56,62,42] ∧ D 58 0 [56,62,50]))) ∧ (((D 58 0 [59,56,26] ∧ D 58 0 [59,56,42]) ∧ (D 58 0 [59,56,50] ∧ D 58 0 [59,56,62])) ∧ ((D 60 0 [61,56,28] ∧ D 60 0 [61,56,44]) ∧ (D 60 0 [61,56,52] ∧ D 60 0 [61,62,56])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 24 0 [25,16,56] (by decide)) 57,⟨resolve unit (up 24 0 [25,26,56] (by decide)) 57,resolve unit (up 24 0 [25,28,56] (by decide)) 57⟩⟩,⟨⟨resolve unit (up 24 0 [25,8,56] (by decide)) 57,resolve unit (up 24 0 [26,16,56] (by decide)) 57⟩,⟨resolve unit (up 24 0 [26,28,56] (by decide)) 57,resolve unit (up 24 0 [26,8,56] (by decide)) 57⟩⟩⟩,⟨⟨⟨resolve unit (up 24 0 [28,16,56] (by decide)) 57,resolve unit (up 24 0 [28,8,56] (by decide)) 57⟩,⟨resolve unit (up 40 0 [41,32,56] (by decide)) 57,resolve unit (up 40 0 [41,42,56] (by decide)) 57⟩⟩,⟨⟨resolve unit (up 40 0 [41,44,56] (by decide)) 57,resolve unit (up 40 0 [41,56,8] (by decide)) 57⟩,⟨resolve unit (up 40 0 [42,32,56] (by decide)) 57,resolve unit (up 40 0 [42,44,56] (by decide)) 57⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 40 0 [42,56,8] (by decide)) 57,⟨resolve unit (up 40 0 [44,32,56] (by decide)) 57,resolve unit (up 40 0 [44,56,8] (by decide)) 57⟩⟩,⟨⟨resolve unit (up 48 0 [49,50,56] (by decide)) 57,resolve unit (up 48 0 [49,52,56] (by decide)) 57⟩,⟨resolve unit (up 48 0 [49,56,16] (by decide)) 57,resolve unit (up 48 0 [49,56,32] (by decide)) 57⟩⟩⟩,⟨⟨⟨resolve unit (up 48 0 [50,52,56] (by decide)) 57,resolve unit (up 48 0 [50,56,16] (by decide)) 57⟩,⟨resolve unit (up 48 0 [50,56,32] (by decide)) 57,resolve unit (up 48 0 [52,56,16] (by decide)) 57⟩⟩,⟨⟨resolve unit (up 48 0 [52,56,32] (by decide)) 57,resolve unit (up 56 0 [40,24] (by decide)) 57⟩,⟨resolve unit (up 56 0 [48,24] (by decide)) 57,resolve unit (up 56 0 [48,40] (by decide)) 57⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 56 0 [57,24] (by decide)) 57,⟨resolve unit (up 56 0 [57,40] (by decide)) 57,resolve unit (up 56 0 [57,48] (by decide)) 57⟩⟩,⟨⟨resolve unit (up 56 0 [57,58] (by decide)) 57,resolve unit (up 56 0 [57,60] (by decide)) 57⟩,⟨resolve unit (up 56 0 [58,24] (by decide)) 57,resolve unit (up 56 0 [58,40] (by decide)) 57⟩⟩⟩,⟨⟨⟨resolve unit (up 56 0 [58,48] (by decide)) 57,resolve unit (up 56 0 [58,60] (by decide)) 57⟩,⟨resolve unit (up 56 0 [60,24] (by decide)) 57,resolve unit (up 56 0 [60,40] (by decide)) 57⟩⟩,⟨⟨resolve unit (up 56 0 [60,48] (by decide)) 57,resolve unit (up 57 0 [56,59,61] (by decide)) 57⟩,⟨resolve unit (up 57 0 [56,61,25] (by decide)) 57,resolve unit (up 57 0 [56,61,41] (by decide)) 57⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 57 0 [56,61,49] (by decide)) 57,⟨resolve unit (up 58 0 [56,42,26] (by decide)) 57,resolve unit (up 58 0 [56,50,26] (by decide)) 57⟩⟩,⟨⟨resolve unit (up 58 0 [56,50,42] (by decide)) 57,resolve unit (up 58 0 [56,62,26] (by decide)) 57⟩,⟨resolve unit (up 58 0 [56,62,42] (by decide)) 57,resolve unit (up 58 0 [56,62,50] (by decide)) 57⟩⟩⟩,⟨⟨⟨resolve unit (up 58 0 [59,56,26] (by decide)) 57,resolve unit (up 58 0 [59,56,42] (by decide)) 57⟩,⟨resolve unit (up 58 0 [59,56,50] (by decide)) 57,resolve unit (up 58 0 [59,56,62] (by decide)) 57⟩⟩,⟨⟨resolve unit (up 60 0 [61,56,28] (by decide)) 57,resolve unit (up 60 0 [61,56,44] (by decide)) 57⟩,⟨resolve unit (up 60 0 [61,56,52] (by decide)) 57,resolve unit (up 60 0 [61,62,56] (by decide)) 57⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224441x62 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*62)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 61, 6, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*62) ^^^ 2^(2*62)) ||| (mask x s ns ^^^ 2^(2*62+1)))
    (((((D 29 0 [21,13,61] ∧ (D 29 0 [25,13,61] ∧ D 29 0 [25,21,61])) ∧ (D 29 0 [28,13,61] ∧ (D 29 0 [28,21,61] ∧ D 29 0 [28,25,61]))) ∧ ((D 29 0 [28,31,61] ∧ (D 29 0 [31,13,61] ∧ D 29 0 [31,21,61])) ∧ (D 29 0 [31,25,61] ∧ (D 45 0 [37,61,13] ∧ D 45 0 [41,37,61])))) ∧ (((D 45 0 [41,61,13] ∧ (D 45 0 [44,37,61] ∧ D 45 0 [44,41,61])) ∧ (D 45 0 [44,47,61] ∧ (D 45 0 [44,61,13] ∧ D 45 0 [47,37,61]))) ∧ ((D 45 0 [47,41,61] ∧ (D 45 0 [47,61,13] ∧ D 53 0 [49,61,21])) ∧ (D 53 0 [49,61,37] ∧ (D 53 0 [52,49,61] ∧ D 53 0 [52,55,61]))))) ∧ ((((D 53 0 [52,61,21] ∧ (D 53 0 [52,61,37] ∧ D 53 0 [55,49,61])) ∧ (D 53 0 [55,61,21] ∧ (D 53 0 [55,61,37] ∧ D 53 0 [61,37,21]))) ∧ ((D 61 0 [45,29] ∧ (D 61 0 [53,29] ∧ D 61 0 [53,45])) ∧ (D 61 0 [57,29] ∧ (D 61 0 [57,45] ∧ D 61 0 [57,53])))) ∧ (((D 61 0 [60,29] ∧ (D 61 0 [60,45] ∧ D 61 0 [60,53])) ∧ (D 63 0 [61,47,31] ∧ (D 63 0 [61,55,31] ∧ D 63 0 [61,55,47]))) ∧ ((D 63 0 [61,59,31] ∧ (D 63 0 [61,59,47] ∧ D 63 0 [61,59,55])) ∧ ((D 63 0 [62,61,31] ∧ D 63 0 [62,61,47]) ∧ (D 63 0 [62,61,55] ∧ D 63 0 [62,61,59])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 29 0 [21,13,61] (by decide)) 62,⟨resolve unit (up 29 0 [25,13,61] (by decide)) 62,resolve unit (up 29 0 [25,21,61] (by decide)) 62⟩⟩,⟨resolve unit (up 29 0 [28,13,61] (by decide)) 62,⟨resolve unit (up 29 0 [28,21,61] (by decide)) 62,resolve unit (up 29 0 [28,25,61] (by decide)) 62⟩⟩⟩,⟨⟨resolve unit (up 29 0 [28,31,61] (by decide)) 62,⟨resolve unit (up 29 0 [31,13,61] (by decide)) 62,resolve unit (up 29 0 [31,21,61] (by decide)) 62⟩⟩,⟨resolve unit (up 29 0 [31,25,61] (by decide)) 62,⟨resolve unit (up 45 0 [37,61,13] (by decide)) 62,resolve unit (up 45 0 [41,37,61] (by decide)) 62⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 45 0 [41,61,13] (by decide)) 62,⟨resolve unit (up 45 0 [44,37,61] (by decide)) 62,resolve unit (up 45 0 [44,41,61] (by decide)) 62⟩⟩,⟨resolve unit (up 45 0 [44,47,61] (by decide)) 62,⟨resolve unit (up 45 0 [44,61,13] (by decide)) 62,resolve unit (up 45 0 [47,37,61] (by decide)) 62⟩⟩⟩,⟨⟨resolve unit (up 45 0 [47,41,61] (by decide)) 62,⟨resolve unit (up 45 0 [47,61,13] (by decide)) 62,resolve unit (up 53 0 [49,61,21] (by decide)) 62⟩⟩,⟨resolve unit (up 53 0 [49,61,37] (by decide)) 62,⟨resolve unit (up 53 0 [52,49,61] (by decide)) 62,resolve unit (up 53 0 [52,55,61] (by decide)) 62⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 53 0 [52,61,21] (by decide)) 62,⟨resolve unit (up 53 0 [52,61,37] (by decide)) 62,resolve unit (up 53 0 [55,49,61] (by decide)) 62⟩⟩,⟨resolve unit (up 53 0 [55,61,21] (by decide)) 62,⟨resolve unit (up 53 0 [55,61,37] (by decide)) 62,resolve unit (up 53 0 [61,37,21] (by decide)) 62⟩⟩⟩,⟨⟨resolve unit (up 61 0 [45,29] (by decide)) 62,⟨resolve unit (up 61 0 [53,29] (by decide)) 62,resolve unit (up 61 0 [53,45] (by decide)) 62⟩⟩,⟨resolve unit (up 61 0 [57,29] (by decide)) 62,⟨resolve unit (up 61 0 [57,45] (by decide)) 62,resolve unit (up 61 0 [57,53] (by decide)) 62⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 61 0 [60,29] (by decide)) 62,⟨resolve unit (up 61 0 [60,45] (by decide)) 62,resolve unit (up 61 0 [60,53] (by decide)) 62⟩⟩,⟨resolve unit (up 63 0 [61,47,31] (by decide)) 62,⟨resolve unit (up 63 0 [61,55,31] (by decide)) 62,resolve unit (up 63 0 [61,55,47] (by decide)) 62⟩⟩⟩,⟨⟨resolve unit (up 63 0 [61,59,31] (by decide)) 62,⟨resolve unit (up 63 0 [61,59,47] (by decide)) 62,resolve unit (up 63 0 [61,59,55] (by decide)) 62⟩⟩,⟨⟨resolve unit (up 63 0 [62,61,31] (by decide)) 62,resolve unit (up 63 0 [62,61,47] (by decide)) 62⟩,⟨resolve unit (up 63 0 [62,61,55] (by decide)) 62,resolve unit (up 63 0 [62,61,59] (by decide)) 62⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224441x65 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*65)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 61, 6, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*65) ^^^ 2^(2*65)) ||| (mask x s ns ^^^ 2^(2*65+1)))
    (((((D 0 1 [1,16] ∧ (D 0 1 [1,2] ∧ D 0 1 [1,32])) ∧ ((D 0 1 [1,4] ∧ D 0 1 [1,8]) ∧ (D 0 1 [16,32] ∧ D 0 1 [2,16]))) ∧ (((D 0 1 [2,32] ∧ D 0 1 [2,4]) ∧ (D 0 1 [2,8] ∧ D 0 1 [4,16])) ∧ ((D 0 1 [4,32] ∧ D 0 1 [4,8]) ∧ (D 0 1 [8,16] ∧ D 0 1 [8,32])))) ∧ (((D 1 1 [0,17,33] ∧ (D 1 1 [0,3,17] ∧ D 1 1 [0,3,33])) ∧ ((D 1 1 [0,3,5] ∧ D 1 1 [0,3,9]) ∧ (D 1 1 [0,5,17] ∧ D 1 1 [0,5,33]))) ∧ (((D 1 1 [0,5,9] ∧ D 1 1 [0,9,17]) ∧ (D 1 1 [0,9,33] ∧ D 16 1 [17,0,48])) ∧ ((D 16 1 [17,18,0] ∧ D 16 1 [17,20,0]) ∧ (D 16 1 [17,24,0] ∧ D 16 1 [18,0,48]))))) ∧ ((((D 16 1 [18,20,0] ∧ (D 16 1 [18,24,0] ∧ D 16 1 [20,0,48])) ∧ ((D 16 1 [20,24,0] ∧ D 2 1 [0,6,10]) ∧ (D 2 1 [0,6,18] ∧ D 2 1 [0,6,34]))) ∧ (((D 2 1 [3,0,6] ∧ D 32 1 [33,34,0]) ∧ (D 32 1 [33,36,0] ∧ D 32 1 [33,40,0])) ∧ ((D 32 1 [33,48,0] ∧ D 32 1 [34,36,0]) ∧ (D 32 1 [34,40,0] ∧ D 32 1 [34,48,0])))) ∧ (((D 32 1 [36,40,0] ∧ (D 32 1 [36,48,0] ∧ D 4 1 [5,6,0])) ∧ ((D 4 1 [6,0,12] ∧ D 4 1 [6,0,20]) ∧ (D 4 1 [6,0,36] ∧ D 8 1 [10,0,24]))) ∧ (((D 8 1 [10,0,40] ∧ D 8 1 [10,12,0]) ∧ (D 8 1 [12,0,24] ∧ D 8 1 [12,0,40])) ∧ ((D 8 1 [9,0,24] ∧ D 8 1 [9,0,40]) ∧ (D 8 1 [9,10,0] ∧ D 8 1 [9,12,0])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 0 1 [1,16] (by decide)) 65,⟨resolve unit (up 0 1 [1,2] (by decide)) 65,resolve unit (up 0 1 [1,32] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 0 1 [1,4] (by decide)) 65,resolve unit (up 0 1 [1,8] (by decide)) 65⟩,⟨resolve unit (up 0 1 [16,32] (by decide)) 65,resolve unit (up 0 1 [2,16] (by decide)) 65⟩⟩⟩,⟨⟨⟨resolve unit (up 0 1 [2,32] (by decide)) 65,resolve unit (up 0 1 [2,4] (by decide)) 65⟩,⟨resolve unit (up 0 1 [2,8] (by decide)) 65,resolve unit (up 0 1 [4,16] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 0 1 [4,32] (by decide)) 65,resolve unit (up 0 1 [4,8] (by decide)) 65⟩,⟨resolve unit (up 0 1 [8,16] (by decide)) 65,resolve unit (up 0 1 [8,32] (by decide)) 65⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 1 1 [0,17,33] (by decide)) 65,⟨resolve unit (up 1 1 [0,3,17] (by decide)) 65,resolve unit (up 1 1 [0,3,33] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 1 1 [0,3,5] (by decide)) 65,resolve unit (up 1 1 [0,3,9] (by decide)) 65⟩,⟨resolve unit (up 1 1 [0,5,17] (by decide)) 65,resolve unit (up 1 1 [0,5,33] (by decide)) 65⟩⟩⟩,⟨⟨⟨resolve unit (up 1 1 [0,5,9] (by decide)) 65,resolve unit (up 1 1 [0,9,17] (by decide)) 65⟩,⟨resolve unit (up 1 1 [0,9,33] (by decide)) 65,resolve unit (up 16 1 [17,0,48] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 16 1 [17,18,0] (by decide)) 65,resolve unit (up 16 1 [17,20,0] (by decide)) 65⟩,⟨resolve unit (up 16 1 [17,24,0] (by decide)) 65,resolve unit (up 16 1 [18,0,48] (by decide)) 65⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 16 1 [18,20,0] (by decide)) 65,⟨resolve unit (up 16 1 [18,24,0] (by decide)) 65,resolve unit (up 16 1 [20,0,48] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 16 1 [20,24,0] (by decide)) 65,resolve unit (up 2 1 [0,6,10] (by decide)) 65⟩,⟨resolve unit (up 2 1 [0,6,18] (by decide)) 65,resolve unit (up 2 1 [0,6,34] (by decide)) 65⟩⟩⟩,⟨⟨⟨resolve unit (up 2 1 [3,0,6] (by decide)) 65,resolve unit (up 32 1 [33,34,0] (by decide)) 65⟩,⟨resolve unit (up 32 1 [33,36,0] (by decide)) 65,resolve unit (up 32 1 [33,40,0] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 32 1 [33,48,0] (by decide)) 65,resolve unit (up 32 1 [34,36,0] (by decide)) 65⟩,⟨resolve unit (up 32 1 [34,40,0] (by decide)) 65,resolve unit (up 32 1 [34,48,0] (by decide)) 65⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 32 1 [36,40,0] (by decide)) 65,⟨resolve unit (up 32 1 [36,48,0] (by decide)) 65,resolve unit (up 4 1 [5,6,0] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 4 1 [6,0,12] (by decide)) 65,resolve unit (up 4 1 [6,0,20] (by decide)) 65⟩,⟨resolve unit (up 4 1 [6,0,36] (by decide)) 65,resolve unit (up 8 1 [10,0,24] (by decide)) 65⟩⟩⟩,⟨⟨⟨resolve unit (up 8 1 [10,0,40] (by decide)) 65,resolve unit (up 8 1 [10,12,0] (by decide)) 65⟩,⟨resolve unit (up 8 1 [12,0,24] (by decide)) 65,resolve unit (up 8 1 [12,0,40] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 8 1 [9,0,24] (by decide)) 65,resolve unit (up 8 1 [9,0,40] (by decide)) 65⟩,⟨resolve unit (up 8 1 [9,10,0] (by decide)) 65,resolve unit (up 8 1 [9,12,0] (by decide)) 65⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224441x71 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*71)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 61, 6, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*71) ^^^ 2^(2*71)) ||| (mask x s ns ^^^ 2^(2*71+1)))
    (((((D 14 1 [10,6,30] ∧ (D 14 1 [10,6,46] ∧ D 14 1 [12,10,6])) ∧ (D 14 1 [12,6,30] ∧ (D 14 1 [12,6,46] ∧ D 14 1 [15,10,6]))) ∧ ((D 14 1 [15,12,6] ∧ (D 14 1 [15,6,30] ∧ D 14 1 [15,6,46])) ∧ ((D 14 1 [6,30,46] ∧ D 22 1 [18,30,6]) ∧ (D 22 1 [18,6,54] ∧ D 22 1 [20,18,6])))) ∧ (((D 22 1 [20,30,6] ∧ (D 22 1 [20,6,54] ∧ D 22 1 [23,18,6])) ∧ ((D 22 1 [23,20,6] ∧ D 22 1 [23,30,6]) ∧ (D 22 1 [23,6,54] ∧ D 22 1 [30,6,54]))) ∧ ((D 38 1 [34,46,6] ∧ (D 38 1 [34,54,6] ∧ D 38 1 [36,34,6])) ∧ ((D 38 1 [36,46,6] ∧ D 38 1 [36,54,6]) ∧ (D 38 1 [39,34,6] ∧ D 38 1 [39,36,6]))))) ∧ ((((D 38 1 [39,46,6] ∧ (D 38 1 [39,54,6] ∧ D 38 1 [46,54,6])) ∧ (D 6 1 [14,22] ∧ (D 6 1 [14,38] ∧ D 6 1 [2,14]))) ∧ ((D 6 1 [2,22] ∧ (D 6 1 [2,38] ∧ D 6 1 [22,38])) ∧ ((D 6 1 [4,14] ∧ D 6 1 [4,22]) ∧ (D 6 1 [4,38] ∧ D 6 1 [7,14])))) ∧ (((D 6 1 [7,22] ∧ (D 6 1 [7,2] ∧ D 6 1 [7,38])) ∧ ((D 6 1 [7,4] ∧ D 7 1 [6,15,23]) ∧ (D 7 1 [6,15,39] ∧ D 7 1 [6,23,39]))) ∧ ((D 7 1 [6,3,15] ∧ (D 7 1 [6,3,23] ∧ D 7 1 [6,3,39])) ∧ ((D 7 1 [6,5,15] ∧ D 7 1 [6,5,23]) ∧ (D 7 1 [6,5,39] ∧ D 7 1 [6,5,3])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 14 1 [10,6,30] (by decide)) 71,⟨resolve unit (up 14 1 [10,6,46] (by decide)) 71,resolve unit (up 14 1 [12,10,6] (by decide)) 71⟩⟩,⟨resolve unit (up 14 1 [12,6,30] (by decide)) 71,⟨resolve unit (up 14 1 [12,6,46] (by decide)) 71,resolve unit (up 14 1 [15,10,6] (by decide)) 71⟩⟩⟩,⟨⟨resolve unit (up 14 1 [15,12,6] (by decide)) 71,⟨resolve unit (up 14 1 [15,6,30] (by decide)) 71,resolve unit (up 14 1 [15,6,46] (by decide)) 71⟩⟩,⟨⟨resolve unit (up 14 1 [6,30,46] (by decide)) 71,resolve unit (up 22 1 [18,30,6] (by decide)) 71⟩,⟨resolve unit (up 22 1 [18,6,54] (by decide)) 71,resolve unit (up 22 1 [20,18,6] (by decide)) 71⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 22 1 [20,30,6] (by decide)) 71,⟨resolve unit (up 22 1 [20,6,54] (by decide)) 71,resolve unit (up 22 1 [23,18,6] (by decide)) 71⟩⟩,⟨⟨resolve unit (up 22 1 [23,20,6] (by decide)) 71,resolve unit (up 22 1 [23,30,6] (by decide)) 71⟩,⟨resolve unit (up 22 1 [23,6,54] (by decide)) 71,resolve unit (up 22 1 [30,6,54] (by decide)) 71⟩⟩⟩,⟨⟨resolve unit (up 38 1 [34,46,6] (by decide)) 71,⟨resolve unit (up 38 1 [34,54,6] (by decide)) 71,resolve unit (up 38 1 [36,34,6] (by decide)) 71⟩⟩,⟨⟨resolve unit (up 38 1 [36,46,6] (by decide)) 71,resolve unit (up 38 1 [36,54,6] (by decide)) 71⟩,⟨resolve unit (up 38 1 [39,34,6] (by decide)) 71,resolve unit (up 38 1 [39,36,6] (by decide)) 71⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 38 1 [39,46,6] (by decide)) 71,⟨resolve unit (up 38 1 [39,54,6] (by decide)) 71,resolve unit (up 38 1 [46,54,6] (by decide)) 71⟩⟩,⟨resolve unit (up 6 1 [14,22] (by decide)) 71,⟨resolve unit (up 6 1 [14,38] (by decide)) 71,resolve unit (up 6 1 [2,14] (by decide)) 71⟩⟩⟩,⟨⟨resolve unit (up 6 1 [2,22] (by decide)) 71,⟨resolve unit (up 6 1 [2,38] (by decide)) 71,resolve unit (up 6 1 [22,38] (by decide)) 71⟩⟩,⟨⟨resolve unit (up 6 1 [4,14] (by decide)) 71,resolve unit (up 6 1 [4,22] (by decide)) 71⟩,⟨resolve unit (up 6 1 [4,38] (by decide)) 71,resolve unit (up 6 1 [7,14] (by decide)) 71⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 6 1 [7,22] (by decide)) 71,⟨resolve unit (up 6 1 [7,2] (by decide)) 71,resolve unit (up 6 1 [7,38] (by decide)) 71⟩⟩,⟨⟨resolve unit (up 6 1 [7,4] (by decide)) 71,resolve unit (up 7 1 [6,15,23] (by decide)) 71⟩,⟨resolve unit (up 7 1 [6,15,39] (by decide)) 71,resolve unit (up 7 1 [6,23,39] (by decide)) 71⟩⟩⟩,⟨⟨resolve unit (up 7 1 [6,3,15] (by decide)) 71,⟨resolve unit (up 7 1 [6,3,23] (by decide)) 71,resolve unit (up 7 1 [6,3,39] (by decide)) 71⟩⟩,⟨⟨resolve unit (up 7 1 [6,5,15] (by decide)) 71,resolve unit (up 7 1 [6,5,23] (by decide)) 71⟩,⟨resolve unit (up 7 1 [6,5,39] (by decide)) 71,resolve unit (up 7 1 [6,5,3] (by decide)) 71⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224441x121 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*121)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 61, 6, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*121) ^^^ 2^(2*121)) ||| (mask x s ns ^^^ 2^(2*121+1)))
    (((((D 24 1 [25,16,56] ∧ (D 24 1 [25,26,56] ∧ D 24 1 [25,28,56])) ∧ ((D 24 1 [25,8,56] ∧ D 24 1 [26,16,56]) ∧ (D 24 1 [26,28,56] ∧ D 24 1 [26,8,56]))) ∧ (((D 24 1 [28,16,56] ∧ D 24 1 [28,8,56]) ∧ (D 40 1 [41,32,56] ∧ D 40 1 [41,42,56])) ∧ ((D 40 1 [41,44,56] ∧ D 40 1 [41,56,8]) ∧ (D 40 1 [42,32,56] ∧ D 40 1 [42,44,56])))) ∧ (((D 40 1 [42,56,8] ∧ (D 40 1 [44,32,56] ∧ D 40 1 [44,56,8])) ∧ ((D 48 1 [49,50,56] ∧ D 48 1 [49,52,56]) ∧ (D 48 1 [49,56,16] ∧ D 48 1 [49,56,32]))) ∧ (((D 48 1 [50,52,56] ∧ D 48 1 [50,56,16]) ∧ (D 48 1 [50,56,32] ∧ D 48 1 [52,56,16])) ∧ ((D 48 1 [52,56,32] ∧ D 56 1 [40,24]) ∧ (D 56 1 [48,24] ∧ D 56 1 [48,40]))))) ∧ ((((D 56 1 [57,24] ∧ (D 56 1 [57,40] ∧ D 56 1 [57,48])) ∧ ((D 56 1 [57,58] ∧ D 56 1 [57,60]) ∧ (D 56 1 [58,24] ∧ D 56 1 [58,40]))) ∧ (((D 56 1 [58,48] ∧ D 56 1 [58,60]) ∧ (D 56 1 [60,24] ∧ D 56 1 [60,40])) ∧ ((D 56 1 [60,48] ∧ D 57 1 [56,59,61]) ∧ (D 57 1 [56,61,25] ∧ D 57 1 [56,61,41])))) ∧ (((D 57 1 [56,61,49] ∧ (D 58 1 [56,42,26] ∧ D 58 1 [56,50,26])) ∧ ((D 58 1 [56,50,42] ∧ D 58 1 [56,62,26]) ∧ (D 58 1 [56,62,42] ∧ D 58 1 [56,62,50]))) ∧ (((D 58 1 [59,56,26] ∧ D 58 1 [59,56,42]) ∧ (D 58 1 [59,56,50] ∧ D 58 1 [59,56,62])) ∧ ((D 60 1 [61,56,28] ∧ D 60 1 [61,56,44]) ∧ (D 60 1 [61,56,52] ∧ D 60 1 [61,62,56])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 24 1 [25,16,56] (by decide)) 121,⟨resolve unit (up 24 1 [25,26,56] (by decide)) 121,resolve unit (up 24 1 [25,28,56] (by decide)) 121⟩⟩,⟨⟨resolve unit (up 24 1 [25,8,56] (by decide)) 121,resolve unit (up 24 1 [26,16,56] (by decide)) 121⟩,⟨resolve unit (up 24 1 [26,28,56] (by decide)) 121,resolve unit (up 24 1 [26,8,56] (by decide)) 121⟩⟩⟩,⟨⟨⟨resolve unit (up 24 1 [28,16,56] (by decide)) 121,resolve unit (up 24 1 [28,8,56] (by decide)) 121⟩,⟨resolve unit (up 40 1 [41,32,56] (by decide)) 121,resolve unit (up 40 1 [41,42,56] (by decide)) 121⟩⟩,⟨⟨resolve unit (up 40 1 [41,44,56] (by decide)) 121,resolve unit (up 40 1 [41,56,8] (by decide)) 121⟩,⟨resolve unit (up 40 1 [42,32,56] (by decide)) 121,resolve unit (up 40 1 [42,44,56] (by decide)) 121⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 40 1 [42,56,8] (by decide)) 121,⟨resolve unit (up 40 1 [44,32,56] (by decide)) 121,resolve unit (up 40 1 [44,56,8] (by decide)) 121⟩⟩,⟨⟨resolve unit (up 48 1 [49,50,56] (by decide)) 121,resolve unit (up 48 1 [49,52,56] (by decide)) 121⟩,⟨resolve unit (up 48 1 [49,56,16] (by decide)) 121,resolve unit (up 48 1 [49,56,32] (by decide)) 121⟩⟩⟩,⟨⟨⟨resolve unit (up 48 1 [50,52,56] (by decide)) 121,resolve unit (up 48 1 [50,56,16] (by decide)) 121⟩,⟨resolve unit (up 48 1 [50,56,32] (by decide)) 121,resolve unit (up 48 1 [52,56,16] (by decide)) 121⟩⟩,⟨⟨resolve unit (up 48 1 [52,56,32] (by decide)) 121,resolve unit (up 56 1 [40,24] (by decide)) 121⟩,⟨resolve unit (up 56 1 [48,24] (by decide)) 121,resolve unit (up 56 1 [48,40] (by decide)) 121⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 56 1 [57,24] (by decide)) 121,⟨resolve unit (up 56 1 [57,40] (by decide)) 121,resolve unit (up 56 1 [57,48] (by decide)) 121⟩⟩,⟨⟨resolve unit (up 56 1 [57,58] (by decide)) 121,resolve unit (up 56 1 [57,60] (by decide)) 121⟩,⟨resolve unit (up 56 1 [58,24] (by decide)) 121,resolve unit (up 56 1 [58,40] (by decide)) 121⟩⟩⟩,⟨⟨⟨resolve unit (up 56 1 [58,48] (by decide)) 121,resolve unit (up 56 1 [58,60] (by decide)) 121⟩,⟨resolve unit (up 56 1 [60,24] (by decide)) 121,resolve unit (up 56 1 [60,40] (by decide)) 121⟩⟩,⟨⟨resolve unit (up 56 1 [60,48] (by decide)) 121,resolve unit (up 57 1 [56,59,61] (by decide)) 121⟩,⟨resolve unit (up 57 1 [56,61,25] (by decide)) 121,resolve unit (up 57 1 [56,61,41] (by decide)) 121⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 57 1 [56,61,49] (by decide)) 121,⟨resolve unit (up 58 1 [56,42,26] (by decide)) 121,resolve unit (up 58 1 [56,50,26] (by decide)) 121⟩⟩,⟨⟨resolve unit (up 58 1 [56,50,42] (by decide)) 121,resolve unit (up 58 1 [56,62,26] (by decide)) 121⟩,⟨resolve unit (up 58 1 [56,62,42] (by decide)) 121,resolve unit (up 58 1 [56,62,50] (by decide)) 121⟩⟩⟩,⟨⟨⟨resolve unit (up 58 1 [59,56,26] (by decide)) 121,resolve unit (up 58 1 [59,56,42] (by decide)) 121⟩,⟨resolve unit (up 58 1 [59,56,50] (by decide)) 121,resolve unit (up 58 1 [59,56,62] (by decide)) 121⟩⟩,⟨⟨resolve unit (up 60 1 [61,56,28] (by decide)) 121,resolve unit (up 60 1 [61,56,44] (by decide)) 121⟩,⟨resolve unit (up 60 1 [61,56,52] (by decide)) 121,resolve unit (up 60 1 [61,62,56] (by decide)) 121⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224441x126 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*126)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 61, 6, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*126) ^^^ 2^(2*126)) ||| (mask x s ns ^^^ 2^(2*126+1)))
    (((((D 29 1 [21,13,61] ∧ (D 29 1 [25,13,61] ∧ D 29 1 [25,21,61])) ∧ (D 29 1 [28,13,61] ∧ (D 29 1 [28,21,61] ∧ D 29 1 [28,25,61]))) ∧ ((D 29 1 [28,31,61] ∧ (D 29 1 [31,13,61] ∧ D 29 1 [31,21,61])) ∧ ((D 29 1 [31,25,61] ∧ D 45 1 [37,61,13]) ∧ (D 45 1 [41,37,61] ∧ D 45 1 [41,61,13])))) ∧ (((D 45 1 [44,37,61] ∧ (D 45 1 [44,41,61] ∧ D 45 1 [44,47,61])) ∧ ((D 45 1 [44,61,13] ∧ D 45 1 [47,37,61]) ∧ (D 45 1 [47,41,61] ∧ D 45 1 [47,61,13]))) ∧ ((D 53 1 [49,61,21] ∧ (D 53 1 [49,61,37] ∧ D 53 1 [52,49,61])) ∧ ((D 53 1 [52,55,61] ∧ D 53 1 [52,61,21]) ∧ (D 53 1 [52,61,37] ∧ D 53 1 [55,49,61]))))) ∧ ((((D 53 1 [55,61,21] ∧ (D 53 1 [55,61,37] ∧ D 53 1 [61,37,21])) ∧ (D 61 1 [45,29] ∧ (D 61 1 [53,29] ∧ D 61 1 [53,45]))) ∧ ((D 61 1 [57,29] ∧ (D 61 1 [57,45] ∧ D 61 1 [57,53])) ∧ ((D 61 1 [60,29] ∧ D 61 1 [60,45]) ∧ (D 61 1 [60,53] ∧ D 61 1 [60,63])))) ∧ (((D 61 1 [63,29] ∧ (D 61 1 [63,45] ∧ D 61 1 [63,53])) ∧ ((D 61 1 [63,57] ∧ D 63 1 [61,47,31]) ∧ (D 63 1 [61,55,31] ∧ D 63 1 [61,55,47]))) ∧ ((D 63 1 [61,59,31] ∧ (D 63 1 [61,59,47] ∧ D 63 1 [61,59,55])) ∧ ((D 63 1 [62,61,31] ∧ D 63 1 [62,61,47]) ∧ (D 63 1 [62,61,55] ∧ D 63 1 [62,61,59])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 29 1 [21,13,61] (by decide)) 126,⟨resolve unit (up 29 1 [25,13,61] (by decide)) 126,resolve unit (up 29 1 [25,21,61] (by decide)) 126⟩⟩,⟨resolve unit (up 29 1 [28,13,61] (by decide)) 126,⟨resolve unit (up 29 1 [28,21,61] (by decide)) 126,resolve unit (up 29 1 [28,25,61] (by decide)) 126⟩⟩⟩,⟨⟨resolve unit (up 29 1 [28,31,61] (by decide)) 126,⟨resolve unit (up 29 1 [31,13,61] (by decide)) 126,resolve unit (up 29 1 [31,21,61] (by decide)) 126⟩⟩,⟨⟨resolve unit (up 29 1 [31,25,61] (by decide)) 126,resolve unit (up 45 1 [37,61,13] (by decide)) 126⟩,⟨resolve unit (up 45 1 [41,37,61] (by decide)) 126,resolve unit (up 45 1 [41,61,13] (by decide)) 126⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 45 1 [44,37,61] (by decide)) 126,⟨resolve unit (up 45 1 [44,41,61] (by decide)) 126,resolve unit (up 45 1 [44,47,61] (by decide)) 126⟩⟩,⟨⟨resolve unit (up 45 1 [44,61,13] (by decide)) 126,resolve unit (up 45 1 [47,37,61] (by decide)) 126⟩,⟨resolve unit (up 45 1 [47,41,61] (by decide)) 126,resolve unit (up 45 1 [47,61,13] (by decide)) 126⟩⟩⟩,⟨⟨resolve unit (up 53 1 [49,61,21] (by decide)) 126,⟨resolve unit (up 53 1 [49,61,37] (by decide)) 126,resolve unit (up 53 1 [52,49,61] (by decide)) 126⟩⟩,⟨⟨resolve unit (up 53 1 [52,55,61] (by decide)) 126,resolve unit (up 53 1 [52,61,21] (by decide)) 126⟩,⟨resolve unit (up 53 1 [52,61,37] (by decide)) 126,resolve unit (up 53 1 [55,49,61] (by decide)) 126⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 53 1 [55,61,21] (by decide)) 126,⟨resolve unit (up 53 1 [55,61,37] (by decide)) 126,resolve unit (up 53 1 [61,37,21] (by decide)) 126⟩⟩,⟨resolve unit (up 61 1 [45,29] (by decide)) 126,⟨resolve unit (up 61 1 [53,29] (by decide)) 126,resolve unit (up 61 1 [53,45] (by decide)) 126⟩⟩⟩,⟨⟨resolve unit (up 61 1 [57,29] (by decide)) 126,⟨resolve unit (up 61 1 [57,45] (by decide)) 126,resolve unit (up 61 1 [57,53] (by decide)) 126⟩⟩,⟨⟨resolve unit (up 61 1 [60,29] (by decide)) 126,resolve unit (up 61 1 [60,45] (by decide)) 126⟩,⟨resolve unit (up 61 1 [60,53] (by decide)) 126,resolve unit (up 61 1 [60,63] (by decide)) 126⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 61 1 [63,29] (by decide)) 126,⟨resolve unit (up 61 1 [63,45] (by decide)) 126,resolve unit (up 61 1 [63,53] (by decide)) 126⟩⟩,⟨⟨resolve unit (up 61 1 [63,57] (by decide)) 126,resolve unit (up 63 1 [61,47,31] (by decide)) 126⟩,⟨resolve unit (up 63 1 [61,55,31] (by decide)) 126,resolve unit (up 63 1 [61,55,47] (by decide)) 126⟩⟩⟩,⟨⟨resolve unit (up 63 1 [61,59,31] (by decide)) 126,⟨resolve unit (up 63 1 [61,59,47] (by decide)) 126,resolve unit (up 63 1 [61,59,55] (by decide)) 126⟩⟩,⟨⟨resolve unit (up 63 1 [62,61,31] (by decide)) 126,resolve unit (up 63 1 [62,61,47] (by decide)) 126⟩,⟨resolve unit (up 63 1 [62,61,55] (by decide)) 126,resolve unit (up 63 1 [62,61,59] (by decide)) 126⟩⟩⟩⟩⟩⟩
