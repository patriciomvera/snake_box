import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 42, 44, 48] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 16 → ¬f 64 → False)
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 42, 44, 48] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 16 → f 64 → False)
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 42, 44, 48] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 16 → ¬f 78 → False)
def H4 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 42, 44, 48] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 16 → f 78 → False)
section
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro g1 g2 g3 g4 z inj adj a b c d e len hb hc hd sh he
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h16 : f 16
  · by_cases h78 : f 78
    · exact g4 z inj adj a b c d e len hb hc hd sh he h16 h78
    · exact g3 z inj adj a b c d e len hb hc hd sh he h16 h78
  · by_cases h64 : f 64
    · exact g2 z inj adj a b c d e len hb hc hd sh he h16 h64
    · exact g1 z inj adj a b c d e len hb hc hd sh he h16 h64
end
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1

namespace Q7.Orbit012347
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


end Q7.Orbit012347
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
theorem C4Bank424224423x1 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*1)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 42, 44, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*1) ^^^ 2^(2*1)) ||| (mask x s ns ^^^ 2^(2*1+1)))
    (((((D 0 0 [1,16] ∧ (D 0 0 [1,2] ∧ D 0 0 [1,32])) ∧ (D 0 0 [1,4] ∧ (D 0 0 [1,8] ∧ D 0 0 [2,16]))) ∧ ((D 0 0 [2,32] ∧ (D 0 0 [2,4] ∧ D 0 0 [2,8])) ∧ ((D 0 0 [4,16] ∧ D 0 0 [4,32]) ∧ (D 0 0 [4,8] ∧ D 0 0 [8,16])))) ∧ (((D 0 0 [8,32] ∧ (D 1 0 [0,17,33] ∧ D 1 0 [0,3,17])) ∧ ((D 1 0 [0,3,33] ∧ D 1 0 [0,3,5]) ∧ (D 1 0 [0,3,9] ∧ D 1 0 [0,5,17]))) ∧ ((D 1 0 [0,5,33] ∧ (D 1 0 [0,5,9] ∧ D 1 0 [0,9,17])) ∧ ((D 1 0 [0,9,33] ∧ D 16 0 [17,0,48]) ∧ (D 16 0 [18,0,48] ∧ D 16 0 [20,0,48]))))) ∧ ((((D 16 0 [24,0,48] ∧ (D 2 0 [0,10,18] ∧ D 2 0 [0,18,34])) ∧ ((D 2 0 [0,6,10] ∧ D 2 0 [0,6,18]) ∧ (D 2 0 [0,6,34] ∧ D 2 0 [3,0,10]))) ∧ ((D 2 0 [3,0,18] ∧ (D 2 0 [3,0,34] ∧ D 2 0 [3,0,6])) ∧ ((D 32 0 [33,48,0] ∧ D 32 0 [34,48,0]) ∧ (D 32 0 [36,48,0] ∧ D 4 0 [0,12,20])))) ∧ (((D 4 0 [0,20,36] ∧ (D 4 0 [5,0,12] ∧ D 4 0 [5,0,20])) ∧ ((D 4 0 [5,0,36] ∧ D 4 0 [5,6,0]) ∧ (D 4 0 [6,0,12] ∧ D 4 0 [6,0,20]))) ∧ ((D 4 0 [6,0,36] ∧ (D 8 0 [10,0,24] ∧ D 8 0 [10,12,0])) ∧ ((D 8 0 [12,0,24] ∧ D 8 0 [9,0,24]) ∧ (D 8 0 [9,10,0] ∧ D 8 0 [9,12,0])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 0 0 [1,16] (by decide)) 1,⟨resolve unit (up 0 0 [1,2] (by decide)) 1,resolve unit (up 0 0 [1,32] (by decide)) 1⟩⟩,⟨resolve unit (up 0 0 [1,4] (by decide)) 1,⟨resolve unit (up 0 0 [1,8] (by decide)) 1,resolve unit (up 0 0 [2,16] (by decide)) 1⟩⟩⟩,⟨⟨resolve unit (up 0 0 [2,32] (by decide)) 1,⟨resolve unit (up 0 0 [2,4] (by decide)) 1,resolve unit (up 0 0 [2,8] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 0 0 [4,16] (by decide)) 1,resolve unit (up 0 0 [4,32] (by decide)) 1⟩,⟨resolve unit (up 0 0 [4,8] (by decide)) 1,resolve unit (up 0 0 [8,16] (by decide)) 1⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 0 0 [8,32] (by decide)) 1,⟨resolve unit (up 1 0 [0,17,33] (by decide)) 1,resolve unit (up 1 0 [0,3,17] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 1 0 [0,3,33] (by decide)) 1,resolve unit (up 1 0 [0,3,5] (by decide)) 1⟩,⟨resolve unit (up 1 0 [0,3,9] (by decide)) 1,resolve unit (up 1 0 [0,5,17] (by decide)) 1⟩⟩⟩,⟨⟨resolve unit (up 1 0 [0,5,33] (by decide)) 1,⟨resolve unit (up 1 0 [0,5,9] (by decide)) 1,resolve unit (up 1 0 [0,9,17] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 1 0 [0,9,33] (by decide)) 1,resolve unit (up 16 0 [17,0,48] (by decide)) 1⟩,⟨resolve unit (up 16 0 [18,0,48] (by decide)) 1,resolve unit (up 16 0 [20,0,48] (by decide)) 1⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 16 0 [24,0,48] (by decide)) 1,⟨resolve unit (up 2 0 [0,10,18] (by decide)) 1,resolve unit (up 2 0 [0,18,34] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 2 0 [0,6,10] (by decide)) 1,resolve unit (up 2 0 [0,6,18] (by decide)) 1⟩,⟨resolve unit (up 2 0 [0,6,34] (by decide)) 1,resolve unit (up 2 0 [3,0,10] (by decide)) 1⟩⟩⟩,⟨⟨resolve unit (up 2 0 [3,0,18] (by decide)) 1,⟨resolve unit (up 2 0 [3,0,34] (by decide)) 1,resolve unit (up 2 0 [3,0,6] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 32 0 [33,48,0] (by decide)) 1,resolve unit (up 32 0 [34,48,0] (by decide)) 1⟩,⟨resolve unit (up 32 0 [36,48,0] (by decide)) 1,resolve unit (up 4 0 [0,12,20] (by decide)) 1⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 4 0 [0,20,36] (by decide)) 1,⟨resolve unit (up 4 0 [5,0,12] (by decide)) 1,resolve unit (up 4 0 [5,0,20] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 4 0 [5,0,36] (by decide)) 1,resolve unit (up 4 0 [5,6,0] (by decide)) 1⟩,⟨resolve unit (up 4 0 [6,0,12] (by decide)) 1,resolve unit (up 4 0 [6,0,20] (by decide)) 1⟩⟩⟩,⟨⟨resolve unit (up 4 0 [6,0,36] (by decide)) 1,⟨resolve unit (up 8 0 [10,0,24] (by decide)) 1,resolve unit (up 8 0 [10,12,0] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 8 0 [12,0,24] (by decide)) 1,resolve unit (up 8 0 [9,0,24] (by decide)) 1⟩,⟨resolve unit (up 8 0 [9,10,0] (by decide)) 1,resolve unit (up 8 0 [9,12,0] (by decide)) 1⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224423x43 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*43)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 42, 44, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*43) ^^^ 2^(2*43)) ||| (mask x s ns ^^^ 2^(2*43+1)))
    (((((D 10 0 [11,14,42] ∧ (D 10 0 [11,2,42] ∧ D 10 0 [11,26,42])) ∧ ((D 10 0 [11,8,42] ∧ D 10 0 [14,2,42]) ∧ (D 10 0 [14,26,42] ∧ D 10 0 [2,26,42]))) ∧ ((D 10 0 [8,14,42] ∧ (D 10 0 [8,26,42] ∧ D 34 0 [35,38,42])) ∧ ((D 34 0 [35,42,2] ∧ D 34 0 [35,42,50]) ∧ (D 34 0 [38,42,2] ∧ D 34 0 [38,42,50])))) ∧ (((D 34 0 [42,50,2] ∧ (D 40 0 [41,42,44] ∧ D 40 0 [42,44,32])) ∧ ((D 40 0 [42,44,56] ∧ D 40 0 [42,44,8]) ∧ (D 42 0 [34,10] ∧ D 42 0 [34,58]))) ∧ ((D 42 0 [40,10] ∧ (D 42 0 [40,34] ∧ D 42 0 [40,58])) ∧ ((D 42 0 [43,10] ∧ D 42 0 [43,34]) ∧ (D 42 0 [43,40] ∧ D 42 0 [43,46]))))) ∧ ((((D 42 0 [43,58] ∧ (D 42 0 [46,10] ∧ D 42 0 [46,34])) ∧ ((D 42 0 [46,58] ∧ D 42 0 [58,10]) ∧ (D 43 0 [42,35,11] ∧ D 43 0 [42,35,59]))) ∧ ((D 43 0 [42,41,11] ∧ (D 43 0 [42,41,35] ∧ D 43 0 [42,41,47])) ∧ ((D 43 0 [42,41,59] ∧ D 43 0 [42,47,11]) ∧ (D 43 0 [42,47,35] ∧ D 43 0 [42,47,59])))) ∧ (((D 43 0 [42,59,11] ∧ (D 46 0 [44,42,14] ∧ D 46 0 [44,42,38])) ∧ ((D 46 0 [44,42,62] ∧ D 46 0 [47,44,42]) ∧ (D 58 0 [50,42,26] ∧ D 58 0 [56,42,26]))) ∧ ((D 58 0 [56,62,42] ∧ (D 58 0 [59,42,26] ∧ D 58 0 [59,50,42])) ∧ ((D 58 0 [59,56,42] ∧ D 58 0 [59,62,42]) ∧ (D 58 0 [62,42,26] ∧ D 58 0 [62,50,42])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 10 0 [11,14,42] (by decide)) 43,⟨resolve unit (up 10 0 [11,2,42] (by decide)) 43,resolve unit (up 10 0 [11,26,42] (by decide)) 43⟩⟩,⟨⟨resolve unit (up 10 0 [11,8,42] (by decide)) 43,resolve unit (up 10 0 [14,2,42] (by decide)) 43⟩,⟨resolve unit (up 10 0 [14,26,42] (by decide)) 43,resolve unit (up 10 0 [2,26,42] (by decide)) 43⟩⟩⟩,⟨⟨resolve unit (up 10 0 [8,14,42] (by decide)) 43,⟨resolve unit (up 10 0 [8,26,42] (by decide)) 43,resolve unit (up 34 0 [35,38,42] (by decide)) 43⟩⟩,⟨⟨resolve unit (up 34 0 [35,42,2] (by decide)) 43,resolve unit (up 34 0 [35,42,50] (by decide)) 43⟩,⟨resolve unit (up 34 0 [38,42,2] (by decide)) 43,resolve unit (up 34 0 [38,42,50] (by decide)) 43⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 34 0 [42,50,2] (by decide)) 43,⟨resolve unit (up 40 0 [41,42,44] (by decide)) 43,resolve unit (up 40 0 [42,44,32] (by decide)) 43⟩⟩,⟨⟨resolve unit (up 40 0 [42,44,56] (by decide)) 43,resolve unit (up 40 0 [42,44,8] (by decide)) 43⟩,⟨resolve unit (up 42 0 [34,10] (by decide)) 43,resolve unit (up 42 0 [34,58] (by decide)) 43⟩⟩⟩,⟨⟨resolve unit (up 42 0 [40,10] (by decide)) 43,⟨resolve unit (up 42 0 [40,34] (by decide)) 43,resolve unit (up 42 0 [40,58] (by decide)) 43⟩⟩,⟨⟨resolve unit (up 42 0 [43,10] (by decide)) 43,resolve unit (up 42 0 [43,34] (by decide)) 43⟩,⟨resolve unit (up 42 0 [43,40] (by decide)) 43,resolve unit (up 42 0 [43,46] (by decide)) 43⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 42 0 [43,58] (by decide)) 43,⟨resolve unit (up 42 0 [46,10] (by decide)) 43,resolve unit (up 42 0 [46,34] (by decide)) 43⟩⟩,⟨⟨resolve unit (up 42 0 [46,58] (by decide)) 43,resolve unit (up 42 0 [58,10] (by decide)) 43⟩,⟨resolve unit (up 43 0 [42,35,11] (by decide)) 43,resolve unit (up 43 0 [42,35,59] (by decide)) 43⟩⟩⟩,⟨⟨resolve unit (up 43 0 [42,41,11] (by decide)) 43,⟨resolve unit (up 43 0 [42,41,35] (by decide)) 43,resolve unit (up 43 0 [42,41,47] (by decide)) 43⟩⟩,⟨⟨resolve unit (up 43 0 [42,41,59] (by decide)) 43,resolve unit (up 43 0 [42,47,11] (by decide)) 43⟩,⟨resolve unit (up 43 0 [42,47,35] (by decide)) 43,resolve unit (up 43 0 [42,47,59] (by decide)) 43⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 43 0 [42,59,11] (by decide)) 43,⟨resolve unit (up 46 0 [44,42,14] (by decide)) 43,resolve unit (up 46 0 [44,42,38] (by decide)) 43⟩⟩,⟨⟨resolve unit (up 46 0 [44,42,62] (by decide)) 43,resolve unit (up 46 0 [47,44,42] (by decide)) 43⟩,⟨resolve unit (up 58 0 [50,42,26] (by decide)) 43,resolve unit (up 58 0 [56,42,26] (by decide)) 43⟩⟩⟩,⟨⟨resolve unit (up 58 0 [56,62,42] (by decide)) 43,⟨resolve unit (up 58 0 [59,42,26] (by decide)) 43,resolve unit (up 58 0 [59,50,42] (by decide)) 43⟩⟩,⟨⟨resolve unit (up 58 0 [59,56,42] (by decide)) 43,resolve unit (up 58 0 [59,62,42] (by decide)) 43⟩,⟨resolve unit (up 58 0 [62,42,26] (by decide)) 43,resolve unit (up 58 0 [62,50,42] (by decide)) 43⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224423x45 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*45)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 42, 44, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*45) ^^^ 2^(2*45)) ||| (mask x s ns ^^^ 2^(2*45+1)))
    (((((D 12 0 [13,14,44] ∧ (D 12 0 [13,28,44] ∧ D 12 0 [13,4,44])) ∧ (D 12 0 [13,8,44] ∧ (D 12 0 [14,28,44] ∧ D 12 0 [14,4,44]))) ∧ ((D 12 0 [14,8,44] ∧ (D 12 0 [4,28,44] ∧ D 12 0 [8,28,44])) ∧ (D 36 0 [37,38,44] ∧ (D 36 0 [37,44,4] ∧ D 36 0 [37,44,52])))) ∧ (((D 36 0 [38,44,4] ∧ (D 36 0 [38,44,52] ∧ D 36 0 [44,52,4])) ∧ (D 44 0 [36,12] ∧ (D 44 0 [36,60] ∧ D 44 0 [40,12]))) ∧ ((D 44 0 [40,36] ∧ (D 44 0 [40,60] ∧ D 44 0 [45,12])) ∧ (D 44 0 [45,36] ∧ (D 44 0 [45,40] ∧ D 44 0 [45,46]))))) ∧ ((((D 44 0 [45,60] ∧ (D 44 0 [46,12] ∧ D 44 0 [46,36])) ∧ (D 44 0 [46,40] ∧ (D 44 0 [46,60] ∧ D 44 0 [60,12]))) ∧ ((D 45 0 [44,37,13] ∧ (D 45 0 [44,37,61] ∧ D 45 0 [44,41,13])) ∧ (D 45 0 [44,41,37] ∧ (D 45 0 [44,41,61] ∧ D 45 0 [44,47,13])))) ∧ (((D 45 0 [44,47,37] ∧ (D 45 0 [44,47,41] ∧ D 45 0 [44,47,61])) ∧ (D 45 0 [44,61,13] ∧ (D 60 0 [52,44,28] ∧ D 60 0 [56,44,28]))) ∧ ((D 60 0 [61,44,28] ∧ (D 60 0 [61,52,44] ∧ D 60 0 [61,56,44])) ∧ ((D 60 0 [61,62,44] ∧ D 60 0 [62,44,28]) ∧ (D 60 0 [62,52,44] ∧ D 60 0 [62,56,44])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 12 0 [13,14,44] (by decide)) 45,⟨resolve unit (up 12 0 [13,28,44] (by decide)) 45,resolve unit (up 12 0 [13,4,44] (by decide)) 45⟩⟩,⟨resolve unit (up 12 0 [13,8,44] (by decide)) 45,⟨resolve unit (up 12 0 [14,28,44] (by decide)) 45,resolve unit (up 12 0 [14,4,44] (by decide)) 45⟩⟩⟩,⟨⟨resolve unit (up 12 0 [14,8,44] (by decide)) 45,⟨resolve unit (up 12 0 [4,28,44] (by decide)) 45,resolve unit (up 12 0 [8,28,44] (by decide)) 45⟩⟩,⟨resolve unit (up 36 0 [37,38,44] (by decide)) 45,⟨resolve unit (up 36 0 [37,44,4] (by decide)) 45,resolve unit (up 36 0 [37,44,52] (by decide)) 45⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 36 0 [38,44,4] (by decide)) 45,⟨resolve unit (up 36 0 [38,44,52] (by decide)) 45,resolve unit (up 36 0 [44,52,4] (by decide)) 45⟩⟩,⟨resolve unit (up 44 0 [36,12] (by decide)) 45,⟨resolve unit (up 44 0 [36,60] (by decide)) 45,resolve unit (up 44 0 [40,12] (by decide)) 45⟩⟩⟩,⟨⟨resolve unit (up 44 0 [40,36] (by decide)) 45,⟨resolve unit (up 44 0 [40,60] (by decide)) 45,resolve unit (up 44 0 [45,12] (by decide)) 45⟩⟩,⟨resolve unit (up 44 0 [45,36] (by decide)) 45,⟨resolve unit (up 44 0 [45,40] (by decide)) 45,resolve unit (up 44 0 [45,46] (by decide)) 45⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 44 0 [45,60] (by decide)) 45,⟨resolve unit (up 44 0 [46,12] (by decide)) 45,resolve unit (up 44 0 [46,36] (by decide)) 45⟩⟩,⟨resolve unit (up 44 0 [46,40] (by decide)) 45,⟨resolve unit (up 44 0 [46,60] (by decide)) 45,resolve unit (up 44 0 [60,12] (by decide)) 45⟩⟩⟩,⟨⟨resolve unit (up 45 0 [44,37,13] (by decide)) 45,⟨resolve unit (up 45 0 [44,37,61] (by decide)) 45,resolve unit (up 45 0 [44,41,13] (by decide)) 45⟩⟩,⟨resolve unit (up 45 0 [44,41,37] (by decide)) 45,⟨resolve unit (up 45 0 [44,41,61] (by decide)) 45,resolve unit (up 45 0 [44,47,13] (by decide)) 45⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 45 0 [44,47,37] (by decide)) 45,⟨resolve unit (up 45 0 [44,47,41] (by decide)) 45,resolve unit (up 45 0 [44,47,61] (by decide)) 45⟩⟩,⟨resolve unit (up 45 0 [44,61,13] (by decide)) 45,⟨resolve unit (up 60 0 [52,44,28] (by decide)) 45,resolve unit (up 60 0 [56,44,28] (by decide)) 45⟩⟩⟩,⟨⟨resolve unit (up 60 0 [61,44,28] (by decide)) 45,⟨resolve unit (up 60 0 [61,52,44] (by decide)) 45,resolve unit (up 60 0 [61,56,44] (by decide)) 45⟩⟩,⟨⟨resolve unit (up 60 0 [61,62,44] (by decide)) 45,resolve unit (up 60 0 [62,44,28] (by decide)) 45⟩,⟨resolve unit (up 60 0 [62,52,44] (by decide)) 45,resolve unit (up 60 0 [62,56,44] (by decide)) 45⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224423x49 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*49)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 42, 44, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*49) ^^^ 2^(2*49)) ||| (mask x s ns ^^^ 2^(2*49+1)))
    (((((D 48 0 [49,16] ∧ (D 48 0 [49,32] ∧ D 48 0 [49,50])) ∧ (D 48 0 [49,52] ∧ (D 48 0 [49,56] ∧ D 48 0 [50,16]))) ∧ ((D 48 0 [50,32] ∧ (D 48 0 [50,52] ∧ D 48 0 [50,56])) ∧ (D 48 0 [52,16] ∧ (D 48 0 [52,32] ∧ D 48 0 [52,56])))) ∧ (((D 48 0 [56,16] ∧ (D 48 0 [56,32] ∧ D 49 0 [48,33,17])) ∧ (D 49 0 [48,51,17] ∧ (D 49 0 [48,51,33] ∧ D 49 0 [48,51,53]))) ∧ ((D 49 0 [48,51,57] ∧ (D 49 0 [48,53,17] ∧ D 49 0 [48,53,33])) ∧ (D 49 0 [48,53,57] ∧ (D 49 0 [48,57,17] ∧ D 49 0 [48,57,33]))))) ∧ ((((D 50 0 [48,34,18] ∧ (D 50 0 [48,54,18] ∧ D 50 0 [48,54,34])) ∧ (D 50 0 [48,54,58] ∧ (D 50 0 [48,58,18] ∧ D 50 0 [51,48,18]))) ∧ ((D 50 0 [51,48,34] ∧ (D 50 0 [51,48,54] ∧ D 50 0 [51,48,58])) ∧ (D 52 0 [48,36,20] ∧ (D 52 0 [48,60,20] ∧ D 52 0 [53,48,20])))) ∧ (((D 52 0 [53,48,36] ∧ (D 52 0 [53,48,60] ∧ D 52 0 [53,54,48])) ∧ (D 52 0 [54,48,20] ∧ (D 52 0 [54,48,36] ∧ D 52 0 [54,48,60]))) ∧ ((D 56 0 [57,48,24] ∧ (D 56 0 [57,58,48] ∧ D 56 0 [57,60,48])) ∧ (D 56 0 [58,48,24] ∧ (D 56 0 [58,60,48] ∧ D 56 0 [60,48,24])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 48 0 [49,16] (by decide)) 49,⟨resolve unit (up 48 0 [49,32] (by decide)) 49,resolve unit (up 48 0 [49,50] (by decide)) 49⟩⟩,⟨resolve unit (up 48 0 [49,52] (by decide)) 49,⟨resolve unit (up 48 0 [49,56] (by decide)) 49,resolve unit (up 48 0 [50,16] (by decide)) 49⟩⟩⟩,⟨⟨resolve unit (up 48 0 [50,32] (by decide)) 49,⟨resolve unit (up 48 0 [50,52] (by decide)) 49,resolve unit (up 48 0 [50,56] (by decide)) 49⟩⟩,⟨resolve unit (up 48 0 [52,16] (by decide)) 49,⟨resolve unit (up 48 0 [52,32] (by decide)) 49,resolve unit (up 48 0 [52,56] (by decide)) 49⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 48 0 [56,16] (by decide)) 49,⟨resolve unit (up 48 0 [56,32] (by decide)) 49,resolve unit (up 49 0 [48,33,17] (by decide)) 49⟩⟩,⟨resolve unit (up 49 0 [48,51,17] (by decide)) 49,⟨resolve unit (up 49 0 [48,51,33] (by decide)) 49,resolve unit (up 49 0 [48,51,53] (by decide)) 49⟩⟩⟩,⟨⟨resolve unit (up 49 0 [48,51,57] (by decide)) 49,⟨resolve unit (up 49 0 [48,53,17] (by decide)) 49,resolve unit (up 49 0 [48,53,33] (by decide)) 49⟩⟩,⟨resolve unit (up 49 0 [48,53,57] (by decide)) 49,⟨resolve unit (up 49 0 [48,57,17] (by decide)) 49,resolve unit (up 49 0 [48,57,33] (by decide)) 49⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 50 0 [48,34,18] (by decide)) 49,⟨resolve unit (up 50 0 [48,54,18] (by decide)) 49,resolve unit (up 50 0 [48,54,34] (by decide)) 49⟩⟩,⟨resolve unit (up 50 0 [48,54,58] (by decide)) 49,⟨resolve unit (up 50 0 [48,58,18] (by decide)) 49,resolve unit (up 50 0 [51,48,18] (by decide)) 49⟩⟩⟩,⟨⟨resolve unit (up 50 0 [51,48,34] (by decide)) 49,⟨resolve unit (up 50 0 [51,48,54] (by decide)) 49,resolve unit (up 50 0 [51,48,58] (by decide)) 49⟩⟩,⟨resolve unit (up 52 0 [48,36,20] (by decide)) 49,⟨resolve unit (up 52 0 [48,60,20] (by decide)) 49,resolve unit (up 52 0 [53,48,20] (by decide)) 49⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 52 0 [53,48,36] (by decide)) 49,⟨resolve unit (up 52 0 [53,48,60] (by decide)) 49,resolve unit (up 52 0 [53,54,48] (by decide)) 49⟩⟩,⟨resolve unit (up 52 0 [54,48,20] (by decide)) 49,⟨resolve unit (up 52 0 [54,48,36] (by decide)) 49,resolve unit (up 52 0 [54,48,60] (by decide)) 49⟩⟩⟩,⟨⟨resolve unit (up 56 0 [57,48,24] (by decide)) 49,⟨resolve unit (up 56 0 [57,58,48] (by decide)) 49,resolve unit (up 56 0 [57,60,48] (by decide)) 49⟩⟩,⟨resolve unit (up 56 0 [58,48,24] (by decide)) 49,⟨resolve unit (up 56 0 [58,60,48] (by decide)) 49,resolve unit (up 56 0 [60,48,24] (by decide)) 49⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224423x65 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*65)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 42, 44, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*65) ^^^ 2^(2*65)) ||| (mask x s ns ^^^ 2^(2*65+1)))
    (((((D 0 1 [1,16] ∧ (D 0 1 [1,2] ∧ D 0 1 [1,32])) ∧ (D 0 1 [1,4] ∧ (D 0 1 [1,8] ∧ D 0 1 [2,16]))) ∧ ((D 0 1 [2,32] ∧ (D 0 1 [2,4] ∧ D 0 1 [2,8])) ∧ ((D 0 1 [4,16] ∧ D 0 1 [4,32]) ∧ (D 0 1 [4,8] ∧ D 0 1 [8,16])))) ∧ (((D 0 1 [8,32] ∧ (D 1 1 [0,17,33] ∧ D 1 1 [0,3,17])) ∧ ((D 1 1 [0,3,33] ∧ D 1 1 [0,3,5]) ∧ (D 1 1 [0,3,9] ∧ D 1 1 [0,5,17]))) ∧ ((D 1 1 [0,5,33] ∧ (D 1 1 [0,5,9] ∧ D 1 1 [0,9,17])) ∧ ((D 1 1 [0,9,33] ∧ D 16 1 [17,0,48]) ∧ (D 16 1 [18,0,48] ∧ D 16 1 [20,0,48]))))) ∧ ((((D 16 1 [24,0,48] ∧ (D 2 1 [0,10,18] ∧ D 2 1 [0,18,34])) ∧ ((D 2 1 [0,6,10] ∧ D 2 1 [0,6,18]) ∧ (D 2 1 [0,6,34] ∧ D 2 1 [3,0,10]))) ∧ ((D 2 1 [3,0,18] ∧ (D 2 1 [3,0,34] ∧ D 2 1 [3,0,6])) ∧ ((D 32 1 [33,48,0] ∧ D 32 1 [34,48,0]) ∧ (D 32 1 [36,48,0] ∧ D 4 1 [0,12,20])))) ∧ (((D 4 1 [0,20,36] ∧ (D 4 1 [5,0,12] ∧ D 4 1 [5,0,20])) ∧ ((D 4 1 [5,0,36] ∧ D 4 1 [5,6,0]) ∧ (D 4 1 [6,0,12] ∧ D 4 1 [6,0,20]))) ∧ ((D 4 1 [6,0,36] ∧ (D 8 1 [10,0,24] ∧ D 8 1 [10,12,0])) ∧ ((D 8 1 [12,0,24] ∧ D 8 1 [9,0,24]) ∧ (D 8 1 [9,10,0] ∧ D 8 1 [9,12,0])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 0 1 [1,16] (by decide)) 65,⟨resolve unit (up 0 1 [1,2] (by decide)) 65,resolve unit (up 0 1 [1,32] (by decide)) 65⟩⟩,⟨resolve unit (up 0 1 [1,4] (by decide)) 65,⟨resolve unit (up 0 1 [1,8] (by decide)) 65,resolve unit (up 0 1 [2,16] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 0 1 [2,32] (by decide)) 65,⟨resolve unit (up 0 1 [2,4] (by decide)) 65,resolve unit (up 0 1 [2,8] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 0 1 [4,16] (by decide)) 65,resolve unit (up 0 1 [4,32] (by decide)) 65⟩,⟨resolve unit (up 0 1 [4,8] (by decide)) 65,resolve unit (up 0 1 [8,16] (by decide)) 65⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 0 1 [8,32] (by decide)) 65,⟨resolve unit (up 1 1 [0,17,33] (by decide)) 65,resolve unit (up 1 1 [0,3,17] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 1 1 [0,3,33] (by decide)) 65,resolve unit (up 1 1 [0,3,5] (by decide)) 65⟩,⟨resolve unit (up 1 1 [0,3,9] (by decide)) 65,resolve unit (up 1 1 [0,5,17] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 1 1 [0,5,33] (by decide)) 65,⟨resolve unit (up 1 1 [0,5,9] (by decide)) 65,resolve unit (up 1 1 [0,9,17] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 1 1 [0,9,33] (by decide)) 65,resolve unit (up 16 1 [17,0,48] (by decide)) 65⟩,⟨resolve unit (up 16 1 [18,0,48] (by decide)) 65,resolve unit (up 16 1 [20,0,48] (by decide)) 65⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 16 1 [24,0,48] (by decide)) 65,⟨resolve unit (up 2 1 [0,10,18] (by decide)) 65,resolve unit (up 2 1 [0,18,34] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 2 1 [0,6,10] (by decide)) 65,resolve unit (up 2 1 [0,6,18] (by decide)) 65⟩,⟨resolve unit (up 2 1 [0,6,34] (by decide)) 65,resolve unit (up 2 1 [3,0,10] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 2 1 [3,0,18] (by decide)) 65,⟨resolve unit (up 2 1 [3,0,34] (by decide)) 65,resolve unit (up 2 1 [3,0,6] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 32 1 [33,48,0] (by decide)) 65,resolve unit (up 32 1 [34,48,0] (by decide)) 65⟩,⟨resolve unit (up 32 1 [36,48,0] (by decide)) 65,resolve unit (up 4 1 [0,12,20] (by decide)) 65⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 4 1 [0,20,36] (by decide)) 65,⟨resolve unit (up 4 1 [5,0,12] (by decide)) 65,resolve unit (up 4 1 [5,0,20] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 4 1 [5,0,36] (by decide)) 65,resolve unit (up 4 1 [5,6,0] (by decide)) 65⟩,⟨resolve unit (up 4 1 [6,0,12] (by decide)) 65,resolve unit (up 4 1 [6,0,20] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 4 1 [6,0,36] (by decide)) 65,⟨resolve unit (up 8 1 [10,0,24] (by decide)) 65,resolve unit (up 8 1 [10,12,0] (by decide)) 65⟩⟩,⟨⟨resolve unit (up 8 1 [12,0,24] (by decide)) 65,resolve unit (up 8 1 [9,0,24] (by decide)) 65⟩,⟨resolve unit (up 8 1 [9,10,0] (by decide)) 65,resolve unit (up 8 1 [9,12,0] (by decide)) 65⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224423x107 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*107)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 42, 44, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*107) ^^^ 2^(2*107)) ||| (mask x s ns ^^^ 2^(2*107+1)))
    (((((D 10 1 [11,14,42] ∧ (D 10 1 [11,2,42] ∧ D 10 1 [11,26,42])) ∧ ((D 10 1 [11,8,42] ∧ D 10 1 [14,2,42]) ∧ (D 10 1 [14,26,42] ∧ D 10 1 [2,26,42]))) ∧ ((D 10 1 [8,14,42] ∧ (D 10 1 [8,26,42] ∧ D 34 1 [35,38,42])) ∧ ((D 34 1 [35,42,2] ∧ D 34 1 [35,42,50]) ∧ (D 34 1 [38,42,2] ∧ D 34 1 [38,42,50])))) ∧ (((D 34 1 [42,50,2] ∧ (D 40 1 [41,42,44] ∧ D 40 1 [42,44,32])) ∧ ((D 40 1 [42,44,56] ∧ D 40 1 [42,44,8]) ∧ (D 42 1 [34,10] ∧ D 42 1 [34,58]))) ∧ ((D 42 1 [40,10] ∧ (D 42 1 [40,34] ∧ D 42 1 [40,58])) ∧ ((D 42 1 [43,10] ∧ D 42 1 [43,34]) ∧ (D 42 1 [43,40] ∧ D 42 1 [43,46]))))) ∧ ((((D 42 1 [43,58] ∧ (D 42 1 [46,10] ∧ D 42 1 [46,34])) ∧ ((D 42 1 [46,58] ∧ D 42 1 [58,10]) ∧ (D 43 1 [42,35,11] ∧ D 43 1 [42,35,59]))) ∧ ((D 43 1 [42,41,11] ∧ (D 43 1 [42,41,35] ∧ D 43 1 [42,41,47])) ∧ ((D 43 1 [42,41,59] ∧ D 43 1 [42,47,11]) ∧ (D 43 1 [42,47,35] ∧ D 43 1 [42,47,59])))) ∧ (((D 43 1 [42,59,11] ∧ (D 46 1 [44,42,14] ∧ D 46 1 [44,42,38])) ∧ ((D 46 1 [44,42,62] ∧ D 46 1 [47,44,42]) ∧ (D 58 1 [50,42,26] ∧ D 58 1 [56,42,26]))) ∧ ((D 58 1 [56,62,42] ∧ (D 58 1 [59,42,26] ∧ D 58 1 [59,50,42])) ∧ ((D 58 1 [59,56,42] ∧ D 58 1 [59,62,42]) ∧ (D 58 1 [62,42,26] ∧ D 58 1 [62,50,42])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 10 1 [11,14,42] (by decide)) 107,⟨resolve unit (up 10 1 [11,2,42] (by decide)) 107,resolve unit (up 10 1 [11,26,42] (by decide)) 107⟩⟩,⟨⟨resolve unit (up 10 1 [11,8,42] (by decide)) 107,resolve unit (up 10 1 [14,2,42] (by decide)) 107⟩,⟨resolve unit (up 10 1 [14,26,42] (by decide)) 107,resolve unit (up 10 1 [2,26,42] (by decide)) 107⟩⟩⟩,⟨⟨resolve unit (up 10 1 [8,14,42] (by decide)) 107,⟨resolve unit (up 10 1 [8,26,42] (by decide)) 107,resolve unit (up 34 1 [35,38,42] (by decide)) 107⟩⟩,⟨⟨resolve unit (up 34 1 [35,42,2] (by decide)) 107,resolve unit (up 34 1 [35,42,50] (by decide)) 107⟩,⟨resolve unit (up 34 1 [38,42,2] (by decide)) 107,resolve unit (up 34 1 [38,42,50] (by decide)) 107⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 34 1 [42,50,2] (by decide)) 107,⟨resolve unit (up 40 1 [41,42,44] (by decide)) 107,resolve unit (up 40 1 [42,44,32] (by decide)) 107⟩⟩,⟨⟨resolve unit (up 40 1 [42,44,56] (by decide)) 107,resolve unit (up 40 1 [42,44,8] (by decide)) 107⟩,⟨resolve unit (up 42 1 [34,10] (by decide)) 107,resolve unit (up 42 1 [34,58] (by decide)) 107⟩⟩⟩,⟨⟨resolve unit (up 42 1 [40,10] (by decide)) 107,⟨resolve unit (up 42 1 [40,34] (by decide)) 107,resolve unit (up 42 1 [40,58] (by decide)) 107⟩⟩,⟨⟨resolve unit (up 42 1 [43,10] (by decide)) 107,resolve unit (up 42 1 [43,34] (by decide)) 107⟩,⟨resolve unit (up 42 1 [43,40] (by decide)) 107,resolve unit (up 42 1 [43,46] (by decide)) 107⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 42 1 [43,58] (by decide)) 107,⟨resolve unit (up 42 1 [46,10] (by decide)) 107,resolve unit (up 42 1 [46,34] (by decide)) 107⟩⟩,⟨⟨resolve unit (up 42 1 [46,58] (by decide)) 107,resolve unit (up 42 1 [58,10] (by decide)) 107⟩,⟨resolve unit (up 43 1 [42,35,11] (by decide)) 107,resolve unit (up 43 1 [42,35,59] (by decide)) 107⟩⟩⟩,⟨⟨resolve unit (up 43 1 [42,41,11] (by decide)) 107,⟨resolve unit (up 43 1 [42,41,35] (by decide)) 107,resolve unit (up 43 1 [42,41,47] (by decide)) 107⟩⟩,⟨⟨resolve unit (up 43 1 [42,41,59] (by decide)) 107,resolve unit (up 43 1 [42,47,11] (by decide)) 107⟩,⟨resolve unit (up 43 1 [42,47,35] (by decide)) 107,resolve unit (up 43 1 [42,47,59] (by decide)) 107⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 43 1 [42,59,11] (by decide)) 107,⟨resolve unit (up 46 1 [44,42,14] (by decide)) 107,resolve unit (up 46 1 [44,42,38] (by decide)) 107⟩⟩,⟨⟨resolve unit (up 46 1 [44,42,62] (by decide)) 107,resolve unit (up 46 1 [47,44,42] (by decide)) 107⟩,⟨resolve unit (up 58 1 [50,42,26] (by decide)) 107,resolve unit (up 58 1 [56,42,26] (by decide)) 107⟩⟩⟩,⟨⟨resolve unit (up 58 1 [56,62,42] (by decide)) 107,⟨resolve unit (up 58 1 [59,42,26] (by decide)) 107,resolve unit (up 58 1 [59,50,42] (by decide)) 107⟩⟩,⟨⟨resolve unit (up 58 1 [59,56,42] (by decide)) 107,resolve unit (up 58 1 [59,62,42] (by decide)) 107⟩,⟨resolve unit (up 58 1 [62,42,26] (by decide)) 107,resolve unit (up 58 1 [62,50,42] (by decide)) 107⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224423x109 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*109)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 42, 44, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*109) ^^^ 2^(2*109)) ||| (mask x s ns ^^^ 2^(2*109+1)))
    (((((D 12 1 [14,28,44] ∧ D 12 1 [14,4,44]) ∧ (D 12 1 [14,8,44] ∧ (D 12 1 [4,28,44] ∧ D 12 1 [8,28,44]))) ∧ ((D 36 1 [37,38,44] ∧ D 36 1 [37,44,4]) ∧ (D 36 1 [37,44,52] ∧ (D 36 1 [38,44,4] ∧ D 36 1 [38,44,52])))) ∧ (((D 36 1 [44,52,4] ∧ D 44 1 [36,12]) ∧ (D 44 1 [36,60] ∧ (D 44 1 [40,12] ∧ D 44 1 [40,36]))) ∧ ((D 44 1 [40,60] ∧ D 44 1 [45,12]) ∧ (D 44 1 [45,36] ∧ (D 44 1 [45,40] ∧ D 44 1 [45,46]))))) ∧ ((((D 44 1 [45,60] ∧ D 44 1 [46,12]) ∧ (D 44 1 [46,36] ∧ (D 44 1 [46,40] ∧ D 44 1 [46,60]))) ∧ ((D 44 1 [60,12] ∧ D 45 1 [44,37,61]) ∧ (D 45 1 [44,41,37] ∧ (D 45 1 [44,41,61] ∧ D 45 1 [44,47,37])))) ∧ (((D 45 1 [44,47,41] ∧ D 45 1 [44,47,61]) ∧ (D 60 1 [52,44,28] ∧ (D 60 1 [56,44,28] ∧ D 60 1 [61,44,28]))) ∧ ((D 60 1 [61,52,44] ∧ (D 60 1 [61,56,44] ∧ D 60 1 [61,62,44])) ∧ (D 60 1 [62,44,28] ∧ (D 60 1 [62,52,44] ∧ D 60 1 [62,56,44])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 12 1 [14,28,44] (by decide)) 109,resolve unit (up 12 1 [14,4,44] (by decide)) 109⟩,⟨resolve unit (up 12 1 [14,8,44] (by decide)) 109,⟨resolve unit (up 12 1 [4,28,44] (by decide)) 109,resolve unit (up 12 1 [8,28,44] (by decide)) 109⟩⟩⟩,⟨⟨resolve unit (up 36 1 [37,38,44] (by decide)) 109,resolve unit (up 36 1 [37,44,4] (by decide)) 109⟩,⟨resolve unit (up 36 1 [37,44,52] (by decide)) 109,⟨resolve unit (up 36 1 [38,44,4] (by decide)) 109,resolve unit (up 36 1 [38,44,52] (by decide)) 109⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 36 1 [44,52,4] (by decide)) 109,resolve unit (up 44 1 [36,12] (by decide)) 109⟩,⟨resolve unit (up 44 1 [36,60] (by decide)) 109,⟨resolve unit (up 44 1 [40,12] (by decide)) 109,resolve unit (up 44 1 [40,36] (by decide)) 109⟩⟩⟩,⟨⟨resolve unit (up 44 1 [40,60] (by decide)) 109,resolve unit (up 44 1 [45,12] (by decide)) 109⟩,⟨resolve unit (up 44 1 [45,36] (by decide)) 109,⟨resolve unit (up 44 1 [45,40] (by decide)) 109,resolve unit (up 44 1 [45,46] (by decide)) 109⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 44 1 [45,60] (by decide)) 109,resolve unit (up 44 1 [46,12] (by decide)) 109⟩,⟨resolve unit (up 44 1 [46,36] (by decide)) 109,⟨resolve unit (up 44 1 [46,40] (by decide)) 109,resolve unit (up 44 1 [46,60] (by decide)) 109⟩⟩⟩,⟨⟨resolve unit (up 44 1 [60,12] (by decide)) 109,resolve unit (up 45 1 [44,37,61] (by decide)) 109⟩,⟨resolve unit (up 45 1 [44,41,37] (by decide)) 109,⟨resolve unit (up 45 1 [44,41,61] (by decide)) 109,resolve unit (up 45 1 [44,47,37] (by decide)) 109⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 45 1 [44,47,41] (by decide)) 109,resolve unit (up 45 1 [44,47,61] (by decide)) 109⟩,⟨resolve unit (up 60 1 [52,44,28] (by decide)) 109,⟨resolve unit (up 60 1 [56,44,28] (by decide)) 109,resolve unit (up 60 1 [61,44,28] (by decide)) 109⟩⟩⟩,⟨⟨resolve unit (up 60 1 [61,52,44] (by decide)) 109,⟨resolve unit (up 60 1 [61,56,44] (by decide)) 109,resolve unit (up 60 1 [61,62,44] (by decide)) 109⟩⟩,⟨resolve unit (up 60 1 [62,44,28] (by decide)) 109,⟨resolve unit (up 60 1 [62,52,44] (by decide)) 109,resolve unit (up 60 1 [62,56,44] (by decide)) 109⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224423x113 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*113)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 42, 44, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*113) ^^^ 2^(2*113)) ||| (mask x s ns ^^^ 2^(2*113+1)))
    (((((D 48 1 [32,16] ∧ (D 48 1 [49,16] ∧ D 48 1 [49,32])) ∧ (D 48 1 [49,50] ∧ (D 48 1 [49,52] ∧ D 48 1 [49,56]))) ∧ ((D 48 1 [50,16] ∧ (D 48 1 [50,32] ∧ D 48 1 [50,52])) ∧ (D 48 1 [50,56] ∧ (D 48 1 [52,16] ∧ D 48 1 [52,32])))) ∧ (((D 48 1 [52,56] ∧ (D 48 1 [56,16] ∧ D 48 1 [56,32])) ∧ (D 49 1 [48,33,17] ∧ (D 49 1 [48,51,17] ∧ D 49 1 [48,51,33]))) ∧ ((D 49 1 [48,51,53] ∧ (D 49 1 [48,51,57] ∧ D 49 1 [48,53,17])) ∧ (D 49 1 [48,53,33] ∧ (D 49 1 [48,53,57] ∧ D 49 1 [48,57,17]))))) ∧ ((((D 49 1 [48,57,33] ∧ (D 50 1 [48,34,18] ∧ D 50 1 [48,54,18])) ∧ (D 50 1 [48,54,34] ∧ (D 50 1 [48,54,58] ∧ D 50 1 [48,58,18]))) ∧ ((D 50 1 [51,48,18] ∧ (D 50 1 [51,48,34] ∧ D 50 1 [51,48,54])) ∧ (D 50 1 [51,48,58] ∧ (D 52 1 [48,36,20] ∧ D 52 1 [48,60,20])))) ∧ (((D 52 1 [53,48,20] ∧ (D 52 1 [53,48,36] ∧ D 52 1 [53,48,60])) ∧ (D 52 1 [53,54,48] ∧ (D 52 1 [54,48,20] ∧ D 52 1 [54,48,36]))) ∧ ((D 52 1 [54,48,60] ∧ (D 56 1 [57,48,24] ∧ D 56 1 [57,58,48])) ∧ ((D 56 1 [57,60,48] ∧ D 56 1 [58,48,24]) ∧ (D 56 1 [58,60,48] ∧ D 56 1 [60,48,24])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 48 1 [32,16] (by decide)) 113,⟨resolve unit (up 48 1 [49,16] (by decide)) 113,resolve unit (up 48 1 [49,32] (by decide)) 113⟩⟩,⟨resolve unit (up 48 1 [49,50] (by decide)) 113,⟨resolve unit (up 48 1 [49,52] (by decide)) 113,resolve unit (up 48 1 [49,56] (by decide)) 113⟩⟩⟩,⟨⟨resolve unit (up 48 1 [50,16] (by decide)) 113,⟨resolve unit (up 48 1 [50,32] (by decide)) 113,resolve unit (up 48 1 [50,52] (by decide)) 113⟩⟩,⟨resolve unit (up 48 1 [50,56] (by decide)) 113,⟨resolve unit (up 48 1 [52,16] (by decide)) 113,resolve unit (up 48 1 [52,32] (by decide)) 113⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 48 1 [52,56] (by decide)) 113,⟨resolve unit (up 48 1 [56,16] (by decide)) 113,resolve unit (up 48 1 [56,32] (by decide)) 113⟩⟩,⟨resolve unit (up 49 1 [48,33,17] (by decide)) 113,⟨resolve unit (up 49 1 [48,51,17] (by decide)) 113,resolve unit (up 49 1 [48,51,33] (by decide)) 113⟩⟩⟩,⟨⟨resolve unit (up 49 1 [48,51,53] (by decide)) 113,⟨resolve unit (up 49 1 [48,51,57] (by decide)) 113,resolve unit (up 49 1 [48,53,17] (by decide)) 113⟩⟩,⟨resolve unit (up 49 1 [48,53,33] (by decide)) 113,⟨resolve unit (up 49 1 [48,53,57] (by decide)) 113,resolve unit (up 49 1 [48,57,17] (by decide)) 113⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 49 1 [48,57,33] (by decide)) 113,⟨resolve unit (up 50 1 [48,34,18] (by decide)) 113,resolve unit (up 50 1 [48,54,18] (by decide)) 113⟩⟩,⟨resolve unit (up 50 1 [48,54,34] (by decide)) 113,⟨resolve unit (up 50 1 [48,54,58] (by decide)) 113,resolve unit (up 50 1 [48,58,18] (by decide)) 113⟩⟩⟩,⟨⟨resolve unit (up 50 1 [51,48,18] (by decide)) 113,⟨resolve unit (up 50 1 [51,48,34] (by decide)) 113,resolve unit (up 50 1 [51,48,54] (by decide)) 113⟩⟩,⟨resolve unit (up 50 1 [51,48,58] (by decide)) 113,⟨resolve unit (up 52 1 [48,36,20] (by decide)) 113,resolve unit (up 52 1 [48,60,20] (by decide)) 113⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 52 1 [53,48,20] (by decide)) 113,⟨resolve unit (up 52 1 [53,48,36] (by decide)) 113,resolve unit (up 52 1 [53,48,60] (by decide)) 113⟩⟩,⟨resolve unit (up 52 1 [53,54,48] (by decide)) 113,⟨resolve unit (up 52 1 [54,48,20] (by decide)) 113,resolve unit (up 52 1 [54,48,36] (by decide)) 113⟩⟩⟩,⟨⟨resolve unit (up 52 1 [54,48,60] (by decide)) 113,⟨resolve unit (up 56 1 [57,48,24] (by decide)) 113,resolve unit (up 56 1 [57,58,48] (by decide)) 113⟩⟩,⟨⟨resolve unit (up 56 1 [57,60,48] (by decide)) 113,resolve unit (up 56 1 [58,48,24] (by decide)) 113⟩,⟨resolve unit (up 56 1 [58,60,48] (by decide)) 113,resolve unit (up 56 1 [60,48,24] (by decide)) 113⟩⟩⟩⟩⟩⟩
