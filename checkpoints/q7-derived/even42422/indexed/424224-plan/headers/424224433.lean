import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 3, 52, 56] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 64 → ¬f 78 → False)
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 3, 52, 56] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 64 → f 78 → False)
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 3, 52, 56] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 64 → ¬f 78 → False)
def H4 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 3, 52, 56] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 64 → f 78 → False)
section
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro g1 g2 g3 g4 z inj adj a b c d e len hb hc hd sh he
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h64 : f 64
  · by_cases h78 : f 78
    · exact g4 z inj adj a b c d e len hb hc hd sh he h64 h78
    · exact g3 z inj adj a b c d e len hb hc hd sh he h64 h78
  · by_cases h78 : f 78
    · exact g2 z inj adj a b c d e len hb hc hd sh he h64 h78
    · exact g1 z inj adj a b c d e len hb hc hd sh he h64 h78
end
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1

namespace Q7.Orbit112466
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


end Q7.Orbit112466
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
theorem C4Bank424224433x1 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*1)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 3, 52, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*1) ^^^ 2^(2*1)) ||| (mask x s ns ^^^ 2^(2*1+1)))
    (((((D 0 0 [1,16] ∧ (D 0 0 [1,32] ∧ D 0 0 [1,4])) ∧ (D 0 0 [1,8] ∧ (D 0 0 [16,32] ∧ D 0 0 [2,16]))) ∧ ((D 0 0 [2,32] ∧ (D 0 0 [2,4] ∧ D 0 0 [2,8])) ∧ ((D 0 0 [4,16] ∧ D 0 0 [4,32]) ∧ (D 0 0 [4,8] ∧ D 0 0 [8,16])))) ∧ (((D 0 0 [8,32] ∧ (D 1 0 [0,3,17] ∧ D 1 0 [0,3,33])) ∧ (D 1 0 [0,3,5] ∧ (D 1 0 [0,3,9] ∧ D 16 0 [17,18,0]))) ∧ ((D 16 0 [17,20,0] ∧ (D 16 0 [17,24,0] ∧ D 16 0 [18,20,0])) ∧ ((D 16 0 [18,24,0] ∧ D 16 0 [20,24,0]) ∧ (D 2 0 [3,0,10] ∧ D 2 0 [3,0,18]))))) ∧ ((((D 2 0 [3,0,34] ∧ (D 2 0 [3,0,6] ∧ D 32 0 [33,34,0])) ∧ (D 32 0 [33,36,0] ∧ (D 32 0 [33,40,0] ∧ D 32 0 [34,36,0]))) ∧ ((D 32 0 [34,40,0] ∧ (D 32 0 [36,40,0] ∧ D 4 0 [0,12,20])) ∧ ((D 4 0 [0,12,36] ∧ D 4 0 [5,0,12]) ∧ (D 4 0 [5,0,20] ∧ D 4 0 [5,0,36])))) ∧ (((D 4 0 [5,6,0] ∧ (D 4 0 [6,0,12] ∧ D 4 0 [6,0,20])) ∧ (D 4 0 [6,0,36] ∧ (D 8 0 [10,0,24] ∧ D 8 0 [10,0,40]))) ∧ ((D 8 0 [10,12,0] ∧ (D 8 0 [12,0,24] ∧ D 8 0 [12,0,40])) ∧ ((D 8 0 [9,0,24] ∧ D 8 0 [9,0,40]) ∧ (D 8 0 [9,10,0] ∧ D 8 0 [9,12,0])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 0 0 [1,16] (by decide)) 1,⟨resolve unit (up 0 0 [1,32] (by decide)) 1,resolve unit (up 0 0 [1,4] (by decide)) 1⟩⟩,⟨resolve unit (up 0 0 [1,8] (by decide)) 1,⟨resolve unit (up 0 0 [16,32] (by decide)) 1,resolve unit (up 0 0 [2,16] (by decide)) 1⟩⟩⟩,⟨⟨resolve unit (up 0 0 [2,32] (by decide)) 1,⟨resolve unit (up 0 0 [2,4] (by decide)) 1,resolve unit (up 0 0 [2,8] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 0 0 [4,16] (by decide)) 1,resolve unit (up 0 0 [4,32] (by decide)) 1⟩,⟨resolve unit (up 0 0 [4,8] (by decide)) 1,resolve unit (up 0 0 [8,16] (by decide)) 1⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 0 0 [8,32] (by decide)) 1,⟨resolve unit (up 1 0 [0,3,17] (by decide)) 1,resolve unit (up 1 0 [0,3,33] (by decide)) 1⟩⟩,⟨resolve unit (up 1 0 [0,3,5] (by decide)) 1,⟨resolve unit (up 1 0 [0,3,9] (by decide)) 1,resolve unit (up 16 0 [17,18,0] (by decide)) 1⟩⟩⟩,⟨⟨resolve unit (up 16 0 [17,20,0] (by decide)) 1,⟨resolve unit (up 16 0 [17,24,0] (by decide)) 1,resolve unit (up 16 0 [18,20,0] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 16 0 [18,24,0] (by decide)) 1,resolve unit (up 16 0 [20,24,0] (by decide)) 1⟩,⟨resolve unit (up 2 0 [3,0,10] (by decide)) 1,resolve unit (up 2 0 [3,0,18] (by decide)) 1⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 2 0 [3,0,34] (by decide)) 1,⟨resolve unit (up 2 0 [3,0,6] (by decide)) 1,resolve unit (up 32 0 [33,34,0] (by decide)) 1⟩⟩,⟨resolve unit (up 32 0 [33,36,0] (by decide)) 1,⟨resolve unit (up 32 0 [33,40,0] (by decide)) 1,resolve unit (up 32 0 [34,36,0] (by decide)) 1⟩⟩⟩,⟨⟨resolve unit (up 32 0 [34,40,0] (by decide)) 1,⟨resolve unit (up 32 0 [36,40,0] (by decide)) 1,resolve unit (up 4 0 [0,12,20] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 4 0 [0,12,36] (by decide)) 1,resolve unit (up 4 0 [5,0,12] (by decide)) 1⟩,⟨resolve unit (up 4 0 [5,0,20] (by decide)) 1,resolve unit (up 4 0 [5,0,36] (by decide)) 1⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 4 0 [5,6,0] (by decide)) 1,⟨resolve unit (up 4 0 [6,0,12] (by decide)) 1,resolve unit (up 4 0 [6,0,20] (by decide)) 1⟩⟩,⟨resolve unit (up 4 0 [6,0,36] (by decide)) 1,⟨resolve unit (up 8 0 [10,0,24] (by decide)) 1,resolve unit (up 8 0 [10,0,40] (by decide)) 1⟩⟩⟩,⟨⟨resolve unit (up 8 0 [10,12,0] (by decide)) 1,⟨resolve unit (up 8 0 [12,0,24] (by decide)) 1,resolve unit (up 8 0 [12,0,40] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 8 0 [9,0,24] (by decide)) 1,resolve unit (up 8 0 [9,0,40] (by decide)) 1⟩,⟨resolve unit (up 8 0 [9,10,0] (by decide)) 1,resolve unit (up 8 0 [9,12,0] (by decide)) 1⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224433x4 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*4)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 3, 52, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*4) ^^^ 2^(2*4)) ||| (mask x s ns ^^^ 2^(2*4+1)))
    (((((D 11 0 [10,15,3] ∧ (D 11 0 [10,3,27] ∧ D 11 0 [10,3,43])) ∧ (D 11 0 [10,9,3] ∧ (D 11 0 [15,3,27] ∧ D 11 0 [15,3,43]))) ∧ ((D 11 0 [3,27,43] ∧ (D 11 0 [9,15,3] ∧ D 11 0 [9,3,27])) ∧ ((D 11 0 [9,3,43] ∧ D 19 0 [17,23,3]) ∧ (D 19 0 [17,27,3] ∧ D 19 0 [17,3,51])))) ∧ (((D 19 0 [18,17,3] ∧ (D 19 0 [18,23,3] ∧ D 19 0 [18,27,3])) ∧ ((D 19 0 [18,3,51] ∧ D 19 0 [23,27,3]) ∧ (D 19 0 [23,3,51] ∧ D 19 0 [27,3,51]))) ∧ ((D 3 0 [1,11] ∧ (D 3 0 [1,19] ∧ D 3 0 [1,35])) ∧ ((D 3 0 [1,7] ∧ D 3 0 [11,19]) ∧ (D 3 0 [11,35] ∧ D 3 0 [19,35]))))) ∧ ((((D 3 0 [2,11] ∧ (D 3 0 [2,19] ∧ D 3 0 [2,1])) ∧ ((D 3 0 [2,35] ∧ D 3 0 [2,7]) ∧ (D 3 0 [7,11] ∧ D 3 0 [7,19]))) ∧ ((D 3 0 [7,35] ∧ (D 35 0 [33,39,3] ∧ D 35 0 [33,43,3])) ∧ ((D 35 0 [33,51,3] ∧ D 35 0 [34,33,3]) ∧ (D 35 0 [34,39,3] ∧ D 35 0 [34,43,3])))) ∧ (((D 35 0 [34,51,3] ∧ (D 35 0 [39,43,3] ∧ D 35 0 [39,51,3])) ∧ ((D 35 0 [43,51,3] ∧ D 7 0 [3,15,23]) ∧ (D 7 0 [3,15,39] ∧ D 7 0 [3,23,39]))) ∧ ((D 7 0 [5,3,15] ∧ (D 7 0 [5,3,23] ∧ D 7 0 [5,3,39])) ∧ ((D 7 0 [6,3,15] ∧ D 7 0 [6,3,23]) ∧ (D 7 0 [6,3,39] ∧ D 7 0 [6,5,3])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 11 0 [10,15,3] (by decide)) 4,⟨resolve unit (up 11 0 [10,3,27] (by decide)) 4,resolve unit (up 11 0 [10,3,43] (by decide)) 4⟩⟩,⟨resolve unit (up 11 0 [10,9,3] (by decide)) 4,⟨resolve unit (up 11 0 [15,3,27] (by decide)) 4,resolve unit (up 11 0 [15,3,43] (by decide)) 4⟩⟩⟩,⟨⟨resolve unit (up 11 0 [3,27,43] (by decide)) 4,⟨resolve unit (up 11 0 [9,15,3] (by decide)) 4,resolve unit (up 11 0 [9,3,27] (by decide)) 4⟩⟩,⟨⟨resolve unit (up 11 0 [9,3,43] (by decide)) 4,resolve unit (up 19 0 [17,23,3] (by decide)) 4⟩,⟨resolve unit (up 19 0 [17,27,3] (by decide)) 4,resolve unit (up 19 0 [17,3,51] (by decide)) 4⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 19 0 [18,17,3] (by decide)) 4,⟨resolve unit (up 19 0 [18,23,3] (by decide)) 4,resolve unit (up 19 0 [18,27,3] (by decide)) 4⟩⟩,⟨⟨resolve unit (up 19 0 [18,3,51] (by decide)) 4,resolve unit (up 19 0 [23,27,3] (by decide)) 4⟩,⟨resolve unit (up 19 0 [23,3,51] (by decide)) 4,resolve unit (up 19 0 [27,3,51] (by decide)) 4⟩⟩⟩,⟨⟨resolve unit (up 3 0 [1,11] (by decide)) 4,⟨resolve unit (up 3 0 [1,19] (by decide)) 4,resolve unit (up 3 0 [1,35] (by decide)) 4⟩⟩,⟨⟨resolve unit (up 3 0 [1,7] (by decide)) 4,resolve unit (up 3 0 [11,19] (by decide)) 4⟩,⟨resolve unit (up 3 0 [11,35] (by decide)) 4,resolve unit (up 3 0 [19,35] (by decide)) 4⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 3 0 [2,11] (by decide)) 4,⟨resolve unit (up 3 0 [2,19] (by decide)) 4,resolve unit (up 3 0 [2,1] (by decide)) 4⟩⟩,⟨⟨resolve unit (up 3 0 [2,35] (by decide)) 4,resolve unit (up 3 0 [2,7] (by decide)) 4⟩,⟨resolve unit (up 3 0 [7,11] (by decide)) 4,resolve unit (up 3 0 [7,19] (by decide)) 4⟩⟩⟩,⟨⟨resolve unit (up 3 0 [7,35] (by decide)) 4,⟨resolve unit (up 35 0 [33,39,3] (by decide)) 4,resolve unit (up 35 0 [33,43,3] (by decide)) 4⟩⟩,⟨⟨resolve unit (up 35 0 [33,51,3] (by decide)) 4,resolve unit (up 35 0 [34,33,3] (by decide)) 4⟩,⟨resolve unit (up 35 0 [34,39,3] (by decide)) 4,resolve unit (up 35 0 [34,43,3] (by decide)) 4⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 35 0 [34,51,3] (by decide)) 4,⟨resolve unit (up 35 0 [39,43,3] (by decide)) 4,resolve unit (up 35 0 [39,51,3] (by decide)) 4⟩⟩,⟨⟨resolve unit (up 35 0 [43,51,3] (by decide)) 4,resolve unit (up 7 0 [3,15,23] (by decide)) 4⟩,⟨resolve unit (up 7 0 [3,15,39] (by decide)) 4,resolve unit (up 7 0 [3,23,39] (by decide)) 4⟩⟩⟩,⟨⟨resolve unit (up 7 0 [5,3,15] (by decide)) 4,⟨resolve unit (up 7 0 [5,3,23] (by decide)) 4,resolve unit (up 7 0 [5,3,39] (by decide)) 4⟩⟩,⟨⟨resolve unit (up 7 0 [6,3,15] (by decide)) 4,resolve unit (up 7 0 [6,3,23] (by decide)) 4⟩,⟨resolve unit (up 7 0 [6,3,39] (by decide)) 4,resolve unit (up 7 0 [6,5,3] (by decide)) 4⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224433x53 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*53)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 3, 52, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*53) ^^^ 2^(2*53)) ||| (mask x s ns ^^^ 2^(2*53+1)))
    (((((D 20 0 [16,28,52] ∧ (D 20 0 [21,16,52] ∧ D 20 0 [21,22,52])) ∧ ((D 20 0 [21,28,52] ∧ D 20 0 [21,4,52]) ∧ (D 20 0 [22,16,52] ∧ D 20 0 [22,28,52]))) ∧ (((D 20 0 [22,4,52] ∧ D 20 0 [28,4,52]) ∧ (D 36 0 [32,44,52] ∧ D 36 0 [37,32,52])) ∧ ((D 36 0 [37,38,52] ∧ D 36 0 [37,44,52]) ∧ (D 36 0 [37,52,4] ∧ D 36 0 [38,32,52])))) ∧ (((D 36 0 [38,44,52] ∧ (D 36 0 [38,52,4] ∧ D 36 0 [44,52,4])) ∧ ((D 48 0 [49,52,56] ∧ D 48 0 [50,52,56]) ∧ (D 48 0 [52,56,16] ∧ D 48 0 [52,56,32]))) ∧ (((D 52 0 [36,20] ∧ D 52 0 [48,20]) ∧ (D 52 0 [48,36] ∧ D 52 0 [53,20])) ∧ ((D 52 0 [53,36] ∧ D 52 0 [53,48]) ∧ (D 52 0 [53,54] ∧ D 52 0 [53,60]))))) ∧ ((((D 52 0 [54,20] ∧ (D 52 0 [54,36] ∧ D 52 0 [54,48])) ∧ ((D 52 0 [54,60] ∧ D 52 0 [60,20]) ∧ (D 52 0 [60,36] ∧ D 53 0 [52,37,21]))) ∧ (((D 53 0 [52,49,21] ∧ D 53 0 [52,49,37]) ∧ (D 53 0 [52,49,61] ∧ D 53 0 [52,55,21])) ∧ ((D 53 0 [52,55,37] ∧ D 53 0 [52,55,49]) ∧ (D 53 0 [52,55,61] ∧ D 53 0 [52,61,21])))) ∧ (((D 53 0 [52,61,37] ∧ (D 54 0 [52,38,22] ∧ D 54 0 [52,50,22])) ∧ ((D 54 0 [52,50,38] ∧ D 54 0 [52,50,62]) ∧ (D 54 0 [52,62,22] ∧ D 54 0 [52,62,38]))) ∧ (((D 54 0 [55,52,22] ∧ D 54 0 [55,52,38]) ∧ (D 54 0 [55,52,50] ∧ D 54 0 [55,52,62])) ∧ ((D 60 0 [56,52,28] ∧ D 60 0 [56,52,44]) ∧ (D 60 0 [61,56,52] ∧ D 60 0 [62,56,52])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 20 0 [16,28,52] (by decide)) 53,⟨resolve unit (up 20 0 [21,16,52] (by decide)) 53,resolve unit (up 20 0 [21,22,52] (by decide)) 53⟩⟩,⟨⟨resolve unit (up 20 0 [21,28,52] (by decide)) 53,resolve unit (up 20 0 [21,4,52] (by decide)) 53⟩,⟨resolve unit (up 20 0 [22,16,52] (by decide)) 53,resolve unit (up 20 0 [22,28,52] (by decide)) 53⟩⟩⟩,⟨⟨⟨resolve unit (up 20 0 [22,4,52] (by decide)) 53,resolve unit (up 20 0 [28,4,52] (by decide)) 53⟩,⟨resolve unit (up 36 0 [32,44,52] (by decide)) 53,resolve unit (up 36 0 [37,32,52] (by decide)) 53⟩⟩,⟨⟨resolve unit (up 36 0 [37,38,52] (by decide)) 53,resolve unit (up 36 0 [37,44,52] (by decide)) 53⟩,⟨resolve unit (up 36 0 [37,52,4] (by decide)) 53,resolve unit (up 36 0 [38,32,52] (by decide)) 53⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 36 0 [38,44,52] (by decide)) 53,⟨resolve unit (up 36 0 [38,52,4] (by decide)) 53,resolve unit (up 36 0 [44,52,4] (by decide)) 53⟩⟩,⟨⟨resolve unit (up 48 0 [49,52,56] (by decide)) 53,resolve unit (up 48 0 [50,52,56] (by decide)) 53⟩,⟨resolve unit (up 48 0 [52,56,16] (by decide)) 53,resolve unit (up 48 0 [52,56,32] (by decide)) 53⟩⟩⟩,⟨⟨⟨resolve unit (up 52 0 [36,20] (by decide)) 53,resolve unit (up 52 0 [48,20] (by decide)) 53⟩,⟨resolve unit (up 52 0 [48,36] (by decide)) 53,resolve unit (up 52 0 [53,20] (by decide)) 53⟩⟩,⟨⟨resolve unit (up 52 0 [53,36] (by decide)) 53,resolve unit (up 52 0 [53,48] (by decide)) 53⟩,⟨resolve unit (up 52 0 [53,54] (by decide)) 53,resolve unit (up 52 0 [53,60] (by decide)) 53⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 52 0 [54,20] (by decide)) 53,⟨resolve unit (up 52 0 [54,36] (by decide)) 53,resolve unit (up 52 0 [54,48] (by decide)) 53⟩⟩,⟨⟨resolve unit (up 52 0 [54,60] (by decide)) 53,resolve unit (up 52 0 [60,20] (by decide)) 53⟩,⟨resolve unit (up 52 0 [60,36] (by decide)) 53,resolve unit (up 53 0 [52,37,21] (by decide)) 53⟩⟩⟩,⟨⟨⟨resolve unit (up 53 0 [52,49,21] (by decide)) 53,resolve unit (up 53 0 [52,49,37] (by decide)) 53⟩,⟨resolve unit (up 53 0 [52,49,61] (by decide)) 53,resolve unit (up 53 0 [52,55,21] (by decide)) 53⟩⟩,⟨⟨resolve unit (up 53 0 [52,55,37] (by decide)) 53,resolve unit (up 53 0 [52,55,49] (by decide)) 53⟩,⟨resolve unit (up 53 0 [52,55,61] (by decide)) 53,resolve unit (up 53 0 [52,61,21] (by decide)) 53⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 53 0 [52,61,37] (by decide)) 53,⟨resolve unit (up 54 0 [52,38,22] (by decide)) 53,resolve unit (up 54 0 [52,50,22] (by decide)) 53⟩⟩,⟨⟨resolve unit (up 54 0 [52,50,38] (by decide)) 53,resolve unit (up 54 0 [52,50,62] (by decide)) 53⟩,⟨resolve unit (up 54 0 [52,62,22] (by decide)) 53,resolve unit (up 54 0 [52,62,38] (by decide)) 53⟩⟩⟩,⟨⟨⟨resolve unit (up 54 0 [55,52,22] (by decide)) 53,resolve unit (up 54 0 [55,52,38] (by decide)) 53⟩,⟨resolve unit (up 54 0 [55,52,50] (by decide)) 53,resolve unit (up 54 0 [55,52,62] (by decide)) 53⟩⟩,⟨⟨resolve unit (up 60 0 [56,52,28] (by decide)) 53,resolve unit (up 60 0 [56,52,44] (by decide)) 53⟩,⟨resolve unit (up 60 0 [61,56,52] (by decide)) 53,resolve unit (up 60 0 [62,56,52] (by decide)) 53⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224433x57 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*57)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 3, 52, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*57) ^^^ 2^(2*57)) ||| (mask x s ns ^^^ 2^(2*57+1)))
    (((((D 24 0 [25,16,56] ∧ (D 24 0 [25,26,56] ∧ D 24 0 [25,28,56])) ∧ (D 24 0 [25,8,56] ∧ (D 24 0 [26,16,56] ∧ D 24 0 [26,28,56]))) ∧ ((D 24 0 [26,8,56] ∧ (D 24 0 [28,16,56] ∧ D 24 0 [28,8,56])) ∧ ((D 40 0 [41,32,56] ∧ D 40 0 [41,42,56]) ∧ (D 40 0 [41,44,56] ∧ D 40 0 [41,56,8])))) ∧ (((D 40 0 [42,32,56] ∧ (D 40 0 [42,44,56] ∧ D 40 0 [42,56,8])) ∧ (D 40 0 [44,32,56] ∧ (D 40 0 [44,56,8] ∧ D 56 0 [40,24]))) ∧ ((D 56 0 [48,24] ∧ (D 56 0 [48,40] ∧ D 56 0 [57,24])) ∧ ((D 56 0 [57,40] ∧ D 56 0 [57,48]) ∧ (D 56 0 [57,58] ∧ D 56 0 [57,60]))))) ∧ ((((D 56 0 [58,24] ∧ (D 56 0 [58,40] ∧ D 56 0 [58,48])) ∧ (D 56 0 [58,60] ∧ (D 56 0 [60,24] ∧ D 56 0 [60,40]))) ∧ ((D 56 0 [60,48] ∧ (D 57 0 [56,41,25] ∧ D 57 0 [56,49,25])) ∧ ((D 57 0 [56,49,41] ∧ D 57 0 [56,59,25]) ∧ (D 57 0 [56,59,41] ∧ D 57 0 [56,59,49])))) ∧ (((D 57 0 [56,59,61] ∧ (D 57 0 [56,61,25] ∧ D 57 0 [56,61,41])) ∧ ((D 57 0 [56,61,49] ∧ D 58 0 [56,42,26]) ∧ (D 58 0 [56,50,26] ∧ D 58 0 [56,50,42]))) ∧ ((D 58 0 [56,62,26] ∧ (D 58 0 [56,62,42] ∧ D 58 0 [56,62,50])) ∧ ((D 58 0 [59,56,26] ∧ D 58 0 [59,56,42]) ∧ (D 58 0 [59,56,50] ∧ D 58 0 [59,56,62])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 24 0 [25,16,56] (by decide)) 57,⟨resolve unit (up 24 0 [25,26,56] (by decide)) 57,resolve unit (up 24 0 [25,28,56] (by decide)) 57⟩⟩,⟨resolve unit (up 24 0 [25,8,56] (by decide)) 57,⟨resolve unit (up 24 0 [26,16,56] (by decide)) 57,resolve unit (up 24 0 [26,28,56] (by decide)) 57⟩⟩⟩,⟨⟨resolve unit (up 24 0 [26,8,56] (by decide)) 57,⟨resolve unit (up 24 0 [28,16,56] (by decide)) 57,resolve unit (up 24 0 [28,8,56] (by decide)) 57⟩⟩,⟨⟨resolve unit (up 40 0 [41,32,56] (by decide)) 57,resolve unit (up 40 0 [41,42,56] (by decide)) 57⟩,⟨resolve unit (up 40 0 [41,44,56] (by decide)) 57,resolve unit (up 40 0 [41,56,8] (by decide)) 57⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 40 0 [42,32,56] (by decide)) 57,⟨resolve unit (up 40 0 [42,44,56] (by decide)) 57,resolve unit (up 40 0 [42,56,8] (by decide)) 57⟩⟩,⟨resolve unit (up 40 0 [44,32,56] (by decide)) 57,⟨resolve unit (up 40 0 [44,56,8] (by decide)) 57,resolve unit (up 56 0 [40,24] (by decide)) 57⟩⟩⟩,⟨⟨resolve unit (up 56 0 [48,24] (by decide)) 57,⟨resolve unit (up 56 0 [48,40] (by decide)) 57,resolve unit (up 56 0 [57,24] (by decide)) 57⟩⟩,⟨⟨resolve unit (up 56 0 [57,40] (by decide)) 57,resolve unit (up 56 0 [57,48] (by decide)) 57⟩,⟨resolve unit (up 56 0 [57,58] (by decide)) 57,resolve unit (up 56 0 [57,60] (by decide)) 57⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 56 0 [58,24] (by decide)) 57,⟨resolve unit (up 56 0 [58,40] (by decide)) 57,resolve unit (up 56 0 [58,48] (by decide)) 57⟩⟩,⟨resolve unit (up 56 0 [58,60] (by decide)) 57,⟨resolve unit (up 56 0 [60,24] (by decide)) 57,resolve unit (up 56 0 [60,40] (by decide)) 57⟩⟩⟩,⟨⟨resolve unit (up 56 0 [60,48] (by decide)) 57,⟨resolve unit (up 57 0 [56,41,25] (by decide)) 57,resolve unit (up 57 0 [56,49,25] (by decide)) 57⟩⟩,⟨⟨resolve unit (up 57 0 [56,49,41] (by decide)) 57,resolve unit (up 57 0 [56,59,25] (by decide)) 57⟩,⟨resolve unit (up 57 0 [56,59,41] (by decide)) 57,resolve unit (up 57 0 [56,59,49] (by decide)) 57⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 57 0 [56,59,61] (by decide)) 57,⟨resolve unit (up 57 0 [56,61,25] (by decide)) 57,resolve unit (up 57 0 [56,61,41] (by decide)) 57⟩⟩,⟨⟨resolve unit (up 57 0 [56,61,49] (by decide)) 57,resolve unit (up 58 0 [56,42,26] (by decide)) 57⟩,⟨resolve unit (up 58 0 [56,50,26] (by decide)) 57,resolve unit (up 58 0 [56,50,42] (by decide)) 57⟩⟩⟩,⟨⟨resolve unit (up 58 0 [56,62,26] (by decide)) 57,⟨resolve unit (up 58 0 [56,62,42] (by decide)) 57,resolve unit (up 58 0 [56,62,50] (by decide)) 57⟩⟩,⟨⟨resolve unit (up 58 0 [59,56,26] (by decide)) 57,resolve unit (up 58 0 [59,56,42] (by decide)) 57⟩,⟨resolve unit (up 58 0 [59,56,50] (by decide)) 57,resolve unit (up 58 0 [59,56,62] (by decide)) 57⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224433x65 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*65)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 3, 52, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*65) ^^^ 2^(2*65)) ||| (mask x s ns ^^^ 2^(2*65+1)))
    (((((D 0 1 [1,16] ∧ (D 0 1 [1,32] ∧ D 0 1 [1,4])) ∧ (D 0 1 [1,8] ∧ (D 0 1 [16,32] ∧ D 0 1 [2,16]))) ∧ ((D 0 1 [2,32] ∧ (D 0 1 [2,4] ∧ D 0 1 [2,8])) ∧ ((D 0 1 [4,16] ∧ D 0 1 [4,32]) ∧ (D 0 1 [4,8] ∧ D 0 1 [8,16])))) ∧ (((D 0 1 [8,32] ∧ (D 1 1 [0,3,17] ∧ D 1 1 [0,3,33])) ∧ (D 1 1 [0,3,5] ∧ (D 1 1 [0,3,9] ∧ D 16 1 [17,18,0]))) ∧ ((D 16 1 [17,20,0] ∧ (D 16 1 [17,24,0] ∧ D 16 1 [18,20,0])) ∧ ((D 16 1 [18,24,0] ∧ D 16 1 [20,24,0]) ∧ (D 2 1 [3,0,10] ∧ D 2 1 [3,0,18]))))) ∧ ((((D 2 1 [3,0,34] ∧ (D 2 1 [3,0,6] ∧ D 32 1 [33,34,0])) ∧ (D 32 1 [33,36,0] ∧ (D 32 1 [33,40,0] ∧ D 32 1 [34,36,0]))) ∧ ((D 32 1 [34,40,0] ∧ (D 32 1 [36,40,0] ∧ D 4 1 [0,12,20])) ∧ ((D 4 1 [0,12,36] ∧ D 4 1 [5,0,12]) ∧ (D 4 1 [5,0,20] ∧ D 4 1 [5,0,36])))) ∧ (((D 4 1 [5,6,0] ∧ (D 4 1 [6,0,12] ∧ D 4 1 [6,0,20])) ∧ (D 4 1 [6,0,36] ∧ (D 8 1 [10,0,24] ∧ D 8 1 [10,0,40]))) ∧ ((D 8 1 [10,12,0] ∧ (D 8 1 [12,0,24] ∧ D 8 1 [12,0,40])) ∧ ((D 8 1 [9,0,24] ∧ D 8 1 [9,0,40]) ∧ (D 8 1 [9,10,0] ∧ D 8 1 [9,12,0])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 0 1 [1,16] (by decide)) 65,⟨resolve unit (up 0 1 [1,32] (by decide)) 65,resolve unit (up 0 1 [1,4] (by decide)) 65⟩⟩,⟨resolve unit (up 0 1 [1,8] (by decide)) 65,⟨resolve unit (up 0 1 [16,32] (by decide)) 65,resolve unit (up 0 1 [2,16] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 0 1 [2,32] (by decide)) 65,⟨resolve unit (up 0 1 [2,4] (by decide)) 65,resolve unit (up 0 1 [2,8] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 0 1 [4,16] (by decide)) 65,resolve unit (up 0 1 [4,32] (by decide)) 65⟩,⟨resolve unit (up 0 1 [4,8] (by decide)) 65,resolve unit (up 0 1 [8,16] (by decide)) 65⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 0 1 [8,32] (by decide)) 65,⟨resolve unit (up 1 1 [0,3,17] (by decide)) 65,resolve unit (up 1 1 [0,3,33] (by decide)) 65⟩⟩,⟨resolve unit (up 1 1 [0,3,5] (by decide)) 65,⟨resolve unit (up 1 1 [0,3,9] (by decide)) 65,resolve unit (up 16 1 [17,18,0] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 16 1 [17,20,0] (by decide)) 65,⟨resolve unit (up 16 1 [17,24,0] (by decide)) 65,resolve unit (up 16 1 [18,20,0] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 16 1 [18,24,0] (by decide)) 65,resolve unit (up 16 1 [20,24,0] (by decide)) 65⟩,⟨resolve unit (up 2 1 [3,0,10] (by decide)) 65,resolve unit (up 2 1 [3,0,18] (by decide)) 65⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 2 1 [3,0,34] (by decide)) 65,⟨resolve unit (up 2 1 [3,0,6] (by decide)) 65,resolve unit (up 32 1 [33,34,0] (by decide)) 65⟩⟩,⟨resolve unit (up 32 1 [33,36,0] (by decide)) 65,⟨resolve unit (up 32 1 [33,40,0] (by decide)) 65,resolve unit (up 32 1 [34,36,0] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 32 1 [34,40,0] (by decide)) 65,⟨resolve unit (up 32 1 [36,40,0] (by decide)) 65,resolve unit (up 4 1 [0,12,20] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 4 1 [0,12,36] (by decide)) 65,resolve unit (up 4 1 [5,0,12] (by decide)) 65⟩,⟨resolve unit (up 4 1 [5,0,20] (by decide)) 65,resolve unit (up 4 1 [5,0,36] (by decide)) 65⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 4 1 [5,6,0] (by decide)) 65,⟨resolve unit (up 4 1 [6,0,12] (by decide)) 65,resolve unit (up 4 1 [6,0,20] (by decide)) 65⟩⟩,⟨resolve unit (up 4 1 [6,0,36] (by decide)) 65,⟨resolve unit (up 8 1 [10,0,24] (by decide)) 65,resolve unit (up 8 1 [10,0,40] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 8 1 [10,12,0] (by decide)) 65,⟨resolve unit (up 8 1 [12,0,24] (by decide)) 65,resolve unit (up 8 1 [12,0,40] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 8 1 [9,0,24] (by decide)) 65,resolve unit (up 8 1 [9,0,40] (by decide)) 65⟩,⟨resolve unit (up 8 1 [9,10,0] (by decide)) 65,resolve unit (up 8 1 [9,12,0] (by decide)) 65⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224433x68 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*68)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 3, 52, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*68) ^^^ 2^(2*68)) ||| (mask x s ns ^^^ 2^(2*68+1)))
    (((((D 11 1 [10,15,3] ∧ (D 11 1 [10,3,27] ∧ D 11 1 [10,3,43])) ∧ (D 11 1 [10,9,3] ∧ (D 11 1 [15,3,27] ∧ D 11 1 [15,3,43]))) ∧ ((D 11 1 [3,27,43] ∧ (D 11 1 [9,15,3] ∧ D 11 1 [9,3,27])) ∧ ((D 11 1 [9,3,43] ∧ D 19 1 [17,23,3]) ∧ (D 19 1 [17,27,3] ∧ D 19 1 [17,3,51])))) ∧ (((D 19 1 [18,17,3] ∧ (D 19 1 [18,23,3] ∧ D 19 1 [18,27,3])) ∧ ((D 19 1 [18,3,51] ∧ D 19 1 [23,27,3]) ∧ (D 19 1 [23,3,51] ∧ D 19 1 [27,3,51]))) ∧ ((D 3 1 [1,11] ∧ (D 3 1 [1,19] ∧ D 3 1 [1,35])) ∧ ((D 3 1 [1,7] ∧ D 3 1 [11,19]) ∧ (D 3 1 [11,35] ∧ D 3 1 [19,35]))))) ∧ ((((D 3 1 [2,11] ∧ (D 3 1 [2,19] ∧ D 3 1 [2,1])) ∧ ((D 3 1 [2,35] ∧ D 3 1 [2,7]) ∧ (D 3 1 [7,11] ∧ D 3 1 [7,19]))) ∧ ((D 3 1 [7,35] ∧ (D 35 1 [33,39,3] ∧ D 35 1 [33,43,3])) ∧ ((D 35 1 [33,51,3] ∧ D 35 1 [34,33,3]) ∧ (D 35 1 [34,39,3] ∧ D 35 1 [34,43,3])))) ∧ (((D 35 1 [34,51,3] ∧ (D 35 1 [39,43,3] ∧ D 35 1 [39,51,3])) ∧ ((D 35 1 [43,51,3] ∧ D 7 1 [3,15,23]) ∧ (D 7 1 [3,15,39] ∧ D 7 1 [3,23,39]))) ∧ ((D 7 1 [5,3,15] ∧ (D 7 1 [5,3,23] ∧ D 7 1 [5,3,39])) ∧ ((D 7 1 [6,3,15] ∧ D 7 1 [6,3,23]) ∧ (D 7 1 [6,3,39] ∧ D 7 1 [6,5,3])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 11 1 [10,15,3] (by decide)) 68,⟨resolve unit (up 11 1 [10,3,27] (by decide)) 68,resolve unit (up 11 1 [10,3,43] (by decide)) 68⟩⟩,⟨resolve unit (up 11 1 [10,9,3] (by decide)) 68,⟨resolve unit (up 11 1 [15,3,27] (by decide)) 68,resolve unit (up 11 1 [15,3,43] (by decide)) 68⟩⟩⟩,⟨⟨resolve unit (up 11 1 [3,27,43] (by decide)) 68,⟨resolve unit (up 11 1 [9,15,3] (by decide)) 68,resolve unit (up 11 1 [9,3,27] (by decide)) 68⟩⟩,⟨⟨resolve unit (up 11 1 [9,3,43] (by decide)) 68,resolve unit (up 19 1 [17,23,3] (by decide)) 68⟩,⟨resolve unit (up 19 1 [17,27,3] (by decide)) 68,resolve unit (up 19 1 [17,3,51] (by decide)) 68⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 19 1 [18,17,3] (by decide)) 68,⟨resolve unit (up 19 1 [18,23,3] (by decide)) 68,resolve unit (up 19 1 [18,27,3] (by decide)) 68⟩⟩,⟨⟨resolve unit (up 19 1 [18,3,51] (by decide)) 68,resolve unit (up 19 1 [23,27,3] (by decide)) 68⟩,⟨resolve unit (up 19 1 [23,3,51] (by decide)) 68,resolve unit (up 19 1 [27,3,51] (by decide)) 68⟩⟩⟩,⟨⟨resolve unit (up 3 1 [1,11] (by decide)) 68,⟨resolve unit (up 3 1 [1,19] (by decide)) 68,resolve unit (up 3 1 [1,35] (by decide)) 68⟩⟩,⟨⟨resolve unit (up 3 1 [1,7] (by decide)) 68,resolve unit (up 3 1 [11,19] (by decide)) 68⟩,⟨resolve unit (up 3 1 [11,35] (by decide)) 68,resolve unit (up 3 1 [19,35] (by decide)) 68⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 3 1 [2,11] (by decide)) 68,⟨resolve unit (up 3 1 [2,19] (by decide)) 68,resolve unit (up 3 1 [2,1] (by decide)) 68⟩⟩,⟨⟨resolve unit (up 3 1 [2,35] (by decide)) 68,resolve unit (up 3 1 [2,7] (by decide)) 68⟩,⟨resolve unit (up 3 1 [7,11] (by decide)) 68,resolve unit (up 3 1 [7,19] (by decide)) 68⟩⟩⟩,⟨⟨resolve unit (up 3 1 [7,35] (by decide)) 68,⟨resolve unit (up 35 1 [33,39,3] (by decide)) 68,resolve unit (up 35 1 [33,43,3] (by decide)) 68⟩⟩,⟨⟨resolve unit (up 35 1 [33,51,3] (by decide)) 68,resolve unit (up 35 1 [34,33,3] (by decide)) 68⟩,⟨resolve unit (up 35 1 [34,39,3] (by decide)) 68,resolve unit (up 35 1 [34,43,3] (by decide)) 68⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 35 1 [34,51,3] (by decide)) 68,⟨resolve unit (up 35 1 [39,43,3] (by decide)) 68,resolve unit (up 35 1 [39,51,3] (by decide)) 68⟩⟩,⟨⟨resolve unit (up 35 1 [43,51,3] (by decide)) 68,resolve unit (up 7 1 [3,15,23] (by decide)) 68⟩,⟨resolve unit (up 7 1 [3,15,39] (by decide)) 68,resolve unit (up 7 1 [3,23,39] (by decide)) 68⟩⟩⟩,⟨⟨resolve unit (up 7 1 [5,3,15] (by decide)) 68,⟨resolve unit (up 7 1 [5,3,23] (by decide)) 68,resolve unit (up 7 1 [5,3,39] (by decide)) 68⟩⟩,⟨⟨resolve unit (up 7 1 [6,3,15] (by decide)) 68,resolve unit (up 7 1 [6,3,23] (by decide)) 68⟩,⟨resolve unit (up 7 1 [6,3,39] (by decide)) 68,resolve unit (up 7 1 [6,5,3] (by decide)) 68⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224433x117 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*117)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 3, 52, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*117) ^^^ 2^(2*117)) ||| (mask x s ns ^^^ 2^(2*117+1)))
    (((((D 20 1 [16,28,52] ∧ (D 20 1 [21,16,52] ∧ D 20 1 [21,22,52])) ∧ ((D 20 1 [21,28,52] ∧ D 20 1 [21,4,52]) ∧ (D 20 1 [22,16,52] ∧ D 20 1 [22,28,52]))) ∧ (((D 20 1 [22,4,52] ∧ D 20 1 [28,4,52]) ∧ (D 36 1 [32,44,52] ∧ D 36 1 [37,32,52])) ∧ ((D 36 1 [37,38,52] ∧ D 36 1 [37,44,52]) ∧ (D 36 1 [37,52,4] ∧ D 36 1 [38,32,52])))) ∧ (((D 36 1 [38,44,52] ∧ (D 36 1 [38,52,4] ∧ D 36 1 [44,52,4])) ∧ ((D 48 1 [49,52,56] ∧ D 48 1 [50,52,56]) ∧ (D 48 1 [52,56,16] ∧ D 48 1 [52,56,32]))) ∧ (((D 52 1 [36,20] ∧ D 52 1 [48,20]) ∧ (D 52 1 [48,36] ∧ D 52 1 [53,20])) ∧ ((D 52 1 [53,36] ∧ D 52 1 [53,48]) ∧ (D 52 1 [53,54] ∧ D 52 1 [53,60]))))) ∧ ((((D 52 1 [54,20] ∧ (D 52 1 [54,36] ∧ D 52 1 [54,48])) ∧ ((D 52 1 [54,60] ∧ D 52 1 [60,20]) ∧ (D 52 1 [60,36] ∧ D 53 1 [52,37,21]))) ∧ (((D 53 1 [52,49,21] ∧ D 53 1 [52,49,37]) ∧ (D 53 1 [52,49,61] ∧ D 53 1 [52,55,21])) ∧ ((D 53 1 [52,55,37] ∧ D 53 1 [52,55,49]) ∧ (D 53 1 [52,55,61] ∧ D 53 1 [52,61,21])))) ∧ (((D 53 1 [52,61,37] ∧ (D 54 1 [52,38,22] ∧ D 54 1 [52,50,22])) ∧ ((D 54 1 [52,50,38] ∧ D 54 1 [52,50,62]) ∧ (D 54 1 [52,62,22] ∧ D 54 1 [52,62,38]))) ∧ (((D 54 1 [55,52,22] ∧ D 54 1 [55,52,38]) ∧ (D 54 1 [55,52,50] ∧ D 54 1 [55,52,62])) ∧ ((D 60 1 [56,52,28] ∧ D 60 1 [56,52,44]) ∧ (D 60 1 [61,56,52] ∧ D 60 1 [62,56,52])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 20 1 [16,28,52] (by decide)) 117,⟨resolve unit (up 20 1 [21,16,52] (by decide)) 117,resolve unit (up 20 1 [21,22,52] (by decide)) 117⟩⟩,⟨⟨resolve unit (up 20 1 [21,28,52] (by decide)) 117,resolve unit (up 20 1 [21,4,52] (by decide)) 117⟩,⟨resolve unit (up 20 1 [22,16,52] (by decide)) 117,resolve unit (up 20 1 [22,28,52] (by decide)) 117⟩⟩⟩,⟨⟨⟨resolve unit (up 20 1 [22,4,52] (by decide)) 117,resolve unit (up 20 1 [28,4,52] (by decide)) 117⟩,⟨resolve unit (up 36 1 [32,44,52] (by decide)) 117,resolve unit (up 36 1 [37,32,52] (by decide)) 117⟩⟩,⟨⟨resolve unit (up 36 1 [37,38,52] (by decide)) 117,resolve unit (up 36 1 [37,44,52] (by decide)) 117⟩,⟨resolve unit (up 36 1 [37,52,4] (by decide)) 117,resolve unit (up 36 1 [38,32,52] (by decide)) 117⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 36 1 [38,44,52] (by decide)) 117,⟨resolve unit (up 36 1 [38,52,4] (by decide)) 117,resolve unit (up 36 1 [44,52,4] (by decide)) 117⟩⟩,⟨⟨resolve unit (up 48 1 [49,52,56] (by decide)) 117,resolve unit (up 48 1 [50,52,56] (by decide)) 117⟩,⟨resolve unit (up 48 1 [52,56,16] (by decide)) 117,resolve unit (up 48 1 [52,56,32] (by decide)) 117⟩⟩⟩,⟨⟨⟨resolve unit (up 52 1 [36,20] (by decide)) 117,resolve unit (up 52 1 [48,20] (by decide)) 117⟩,⟨resolve unit (up 52 1 [48,36] (by decide)) 117,resolve unit (up 52 1 [53,20] (by decide)) 117⟩⟩,⟨⟨resolve unit (up 52 1 [53,36] (by decide)) 117,resolve unit (up 52 1 [53,48] (by decide)) 117⟩,⟨resolve unit (up 52 1 [53,54] (by decide)) 117,resolve unit (up 52 1 [53,60] (by decide)) 117⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 52 1 [54,20] (by decide)) 117,⟨resolve unit (up 52 1 [54,36] (by decide)) 117,resolve unit (up 52 1 [54,48] (by decide)) 117⟩⟩,⟨⟨resolve unit (up 52 1 [54,60] (by decide)) 117,resolve unit (up 52 1 [60,20] (by decide)) 117⟩,⟨resolve unit (up 52 1 [60,36] (by decide)) 117,resolve unit (up 53 1 [52,37,21] (by decide)) 117⟩⟩⟩,⟨⟨⟨resolve unit (up 53 1 [52,49,21] (by decide)) 117,resolve unit (up 53 1 [52,49,37] (by decide)) 117⟩,⟨resolve unit (up 53 1 [52,49,61] (by decide)) 117,resolve unit (up 53 1 [52,55,21] (by decide)) 117⟩⟩,⟨⟨resolve unit (up 53 1 [52,55,37] (by decide)) 117,resolve unit (up 53 1 [52,55,49] (by decide)) 117⟩,⟨resolve unit (up 53 1 [52,55,61] (by decide)) 117,resolve unit (up 53 1 [52,61,21] (by decide)) 117⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 53 1 [52,61,37] (by decide)) 117,⟨resolve unit (up 54 1 [52,38,22] (by decide)) 117,resolve unit (up 54 1 [52,50,22] (by decide)) 117⟩⟩,⟨⟨resolve unit (up 54 1 [52,50,38] (by decide)) 117,resolve unit (up 54 1 [52,50,62] (by decide)) 117⟩,⟨resolve unit (up 54 1 [52,62,22] (by decide)) 117,resolve unit (up 54 1 [52,62,38] (by decide)) 117⟩⟩⟩,⟨⟨⟨resolve unit (up 54 1 [55,52,22] (by decide)) 117,resolve unit (up 54 1 [55,52,38] (by decide)) 117⟩,⟨resolve unit (up 54 1 [55,52,50] (by decide)) 117,resolve unit (up 54 1 [55,52,62] (by decide)) 117⟩⟩,⟨⟨resolve unit (up 60 1 [56,52,28] (by decide)) 117,resolve unit (up 60 1 [56,52,44] (by decide)) 117⟩,⟨resolve unit (up 60 1 [61,56,52] (by decide)) 117,resolve unit (up 60 1 [62,56,52] (by decide)) 117⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224433x121 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*121)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 3, 52, 56].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*121) ^^^ 2^(2*121)) ||| (mask x s ns ^^^ 2^(2*121+1)))
    (((((D 24 1 [25,16,56] ∧ (D 24 1 [25,26,56] ∧ D 24 1 [25,28,56])) ∧ (D 24 1 [25,8,56] ∧ (D 24 1 [26,16,56] ∧ D 24 1 [26,28,56]))) ∧ ((D 24 1 [26,8,56] ∧ (D 24 1 [28,16,56] ∧ D 24 1 [28,8,56])) ∧ ((D 40 1 [41,32,56] ∧ D 40 1 [41,42,56]) ∧ (D 40 1 [41,44,56] ∧ D 40 1 [41,56,8])))) ∧ (((D 40 1 [42,32,56] ∧ (D 40 1 [42,44,56] ∧ D 40 1 [42,56,8])) ∧ (D 40 1 [44,32,56] ∧ (D 40 1 [44,56,8] ∧ D 56 1 [40,24]))) ∧ ((D 56 1 [48,24] ∧ (D 56 1 [48,40] ∧ D 56 1 [57,24])) ∧ ((D 56 1 [57,40] ∧ D 56 1 [57,48]) ∧ (D 56 1 [57,58] ∧ D 56 1 [57,60]))))) ∧ ((((D 56 1 [58,24] ∧ (D 56 1 [58,40] ∧ D 56 1 [58,48])) ∧ (D 56 1 [58,60] ∧ (D 56 1 [60,24] ∧ D 56 1 [60,40]))) ∧ ((D 56 1 [60,48] ∧ (D 57 1 [56,41,25] ∧ D 57 1 [56,49,25])) ∧ ((D 57 1 [56,49,41] ∧ D 57 1 [56,59,25]) ∧ (D 57 1 [56,59,41] ∧ D 57 1 [56,59,49])))) ∧ (((D 57 1 [56,59,61] ∧ (D 57 1 [56,61,25] ∧ D 57 1 [56,61,41])) ∧ ((D 57 1 [56,61,49] ∧ D 58 1 [56,42,26]) ∧ (D 58 1 [56,50,26] ∧ D 58 1 [56,50,42]))) ∧ ((D 58 1 [56,62,26] ∧ (D 58 1 [56,62,42] ∧ D 58 1 [56,62,50])) ∧ ((D 58 1 [59,56,26] ∧ D 58 1 [59,56,42]) ∧ (D 58 1 [59,56,50] ∧ D 58 1 [59,56,62])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 24 1 [25,16,56] (by decide)) 121,⟨resolve unit (up 24 1 [25,26,56] (by decide)) 121,resolve unit (up 24 1 [25,28,56] (by decide)) 121⟩⟩,⟨resolve unit (up 24 1 [25,8,56] (by decide)) 121,⟨resolve unit (up 24 1 [26,16,56] (by decide)) 121,resolve unit (up 24 1 [26,28,56] (by decide)) 121⟩⟩⟩,⟨⟨resolve unit (up 24 1 [26,8,56] (by decide)) 121,⟨resolve unit (up 24 1 [28,16,56] (by decide)) 121,resolve unit (up 24 1 [28,8,56] (by decide)) 121⟩⟩,⟨⟨resolve unit (up 40 1 [41,32,56] (by decide)) 121,resolve unit (up 40 1 [41,42,56] (by decide)) 121⟩,⟨resolve unit (up 40 1 [41,44,56] (by decide)) 121,resolve unit (up 40 1 [41,56,8] (by decide)) 121⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 40 1 [42,32,56] (by decide)) 121,⟨resolve unit (up 40 1 [42,44,56] (by decide)) 121,resolve unit (up 40 1 [42,56,8] (by decide)) 121⟩⟩,⟨resolve unit (up 40 1 [44,32,56] (by decide)) 121,⟨resolve unit (up 40 1 [44,56,8] (by decide)) 121,resolve unit (up 56 1 [40,24] (by decide)) 121⟩⟩⟩,⟨⟨resolve unit (up 56 1 [48,24] (by decide)) 121,⟨resolve unit (up 56 1 [48,40] (by decide)) 121,resolve unit (up 56 1 [57,24] (by decide)) 121⟩⟩,⟨⟨resolve unit (up 56 1 [57,40] (by decide)) 121,resolve unit (up 56 1 [57,48] (by decide)) 121⟩,⟨resolve unit (up 56 1 [57,58] (by decide)) 121,resolve unit (up 56 1 [57,60] (by decide)) 121⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 56 1 [58,24] (by decide)) 121,⟨resolve unit (up 56 1 [58,40] (by decide)) 121,resolve unit (up 56 1 [58,48] (by decide)) 121⟩⟩,⟨resolve unit (up 56 1 [58,60] (by decide)) 121,⟨resolve unit (up 56 1 [60,24] (by decide)) 121,resolve unit (up 56 1 [60,40] (by decide)) 121⟩⟩⟩,⟨⟨resolve unit (up 56 1 [60,48] (by decide)) 121,⟨resolve unit (up 57 1 [56,41,25] (by decide)) 121,resolve unit (up 57 1 [56,49,25] (by decide)) 121⟩⟩,⟨⟨resolve unit (up 57 1 [56,49,41] (by decide)) 121,resolve unit (up 57 1 [56,59,25] (by decide)) 121⟩,⟨resolve unit (up 57 1 [56,59,41] (by decide)) 121,resolve unit (up 57 1 [56,59,49] (by decide)) 121⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 57 1 [56,59,61] (by decide)) 121,⟨resolve unit (up 57 1 [56,61,25] (by decide)) 121,resolve unit (up 57 1 [56,61,41] (by decide)) 121⟩⟩,⟨⟨resolve unit (up 57 1 [56,61,49] (by decide)) 121,resolve unit (up 58 1 [56,42,26] (by decide)) 121⟩,⟨resolve unit (up 58 1 [56,50,26] (by decide)) 121,resolve unit (up 58 1 [56,50,42] (by decide)) 121⟩⟩⟩,⟨⟨resolve unit (up 58 1 [56,62,26] (by decide)) 121,⟨resolve unit (up 58 1 [56,62,42] (by decide)) 121,resolve unit (up 58 1 [56,62,50] (by decide)) 121⟩⟩,⟨⟨resolve unit (up 58 1 [59,56,26] (by decide)) 121,resolve unit (up 58 1 [59,56,42] (by decide)) 121⟩,⟨resolve unit (up 58 1 [59,56,50] (by decide)) 121,resolve unit (up 58 1 [59,56,62] (by decide)) 121⟩⟩⟩⟩⟩⟩
