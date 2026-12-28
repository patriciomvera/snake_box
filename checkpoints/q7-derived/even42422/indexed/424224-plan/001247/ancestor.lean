import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 36, 40, 48] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 117 → ¬f 121 → False)
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 36, 40, 48] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 117 → ¬f 121 → False)
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 36, 40, 48] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 50 → f 121 → False)
def H4 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 36, 40, 48] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 50 → f 121 → False)
section
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro g1 g2 g3 g4 z inj adj a b c d e len hb hc hd sh he
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h121 : f 121
  · by_cases h50 : f 50
    · exact g4 z inj adj a b c d e len hb hc hd sh he h50 h121
    · exact g3 z inj adj a b c d e len hb hc hd sh he h50 h121
  · by_cases h117 : f 117
    · exact g2 z inj adj a b c d e len hb hc hd sh he h117 h121
    · exact g1 z inj adj a b c d e len hb hc hd sh he h117 h121
end
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1

namespace Q7.Orbit001247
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

end Q7.Orbit001247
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
theorem C4Bank424224421x1 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*1)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 36, 40, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*1) ^^^ 2^(2*1)) ||| (mask x s ns ^^^ 2^(2*1+1)))
    ((((D 0 0 [1,16] ∧ (D 0 0 [1,2] ∧ D 1 0 [0,17,33])) ∧ (D 1 0 [0,3,17] ∧ (D 1 0 [0,3,33] ∧ D 1 0 [0,3,5]))) ∧ ((D 1 0 [0,3,9] ∧ (D 1 0 [0,5,17] ∧ D 1 0 [0,5,33])) ∧ ((D 1 0 [0,5,9] ∧ D 1 0 [0,9,17]) ∧ (D 1 0 [0,9,33] ∧ D 16 0 [17,0,48])))) ∧ (((D 16 0 [18,0,48] ∧ (D 16 0 [20,0,48] ∧ D 16 0 [24,0,48])) ∧ (D 2 0 [0,10,18] ∧ (D 2 0 [0,10,34] ∧ D 2 0 [0,18,34]))) ∧ ((D 2 0 [0,6,10] ∧ (D 2 0 [0,6,18] ∧ D 2 0 [0,6,34])) ∧ ((D 2 0 [3,0,10] ∧ D 2 0 [3,0,18]) ∧ (D 2 0 [3,0,34] ∧ D 2 0 [3,0,6]))))) := by
  exact ⟨⟨⟨⟨resolve unit (up 0 0 [1,16] (by decide)) 1,⟨resolve unit (up 0 0 [1,2] (by decide)) 1,resolve unit (up 1 0 [0,17,33] (by decide)) 1⟩⟩,⟨resolve unit (up 1 0 [0,3,17] (by decide)) 1,⟨resolve unit (up 1 0 [0,3,33] (by decide)) 1,resolve unit (up 1 0 [0,3,5] (by decide)) 1⟩⟩⟩,⟨⟨resolve unit (up 1 0 [0,3,9] (by decide)) 1,⟨resolve unit (up 1 0 [0,5,17] (by decide)) 1,resolve unit (up 1 0 [0,5,33] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 1 0 [0,5,9] (by decide)) 1,resolve unit (up 1 0 [0,9,17] (by decide)) 1⟩,⟨resolve unit (up 1 0 [0,9,33] (by decide)) 1,resolve unit (up 16 0 [17,0,48] (by decide)) 1⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 16 0 [18,0,48] (by decide)) 1,⟨resolve unit (up 16 0 [20,0,48] (by decide)) 1,resolve unit (up 16 0 [24,0,48] (by decide)) 1⟩⟩,⟨resolve unit (up 2 0 [0,10,18] (by decide)) 1,⟨resolve unit (up 2 0 [0,10,34] (by decide)) 1,resolve unit (up 2 0 [0,18,34] (by decide)) 1⟩⟩⟩,⟨⟨resolve unit (up 2 0 [0,6,10] (by decide)) 1,⟨resolve unit (up 2 0 [0,6,18] (by decide)) 1,resolve unit (up 2 0 [0,6,34] (by decide)) 1⟩⟩,⟨⟨resolve unit (up 2 0 [3,0,10] (by decide)) 1,resolve unit (up 2 0 [3,0,18] (by decide)) 1⟩,⟨resolve unit (up 2 0 [3,0,34] (by decide)) 1,resolve unit (up 2 0 [3,0,6] (by decide)) 1⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224421x37 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*37)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 36, 40, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*37) ^^^ 2^(2*37)) ||| (mask x s ns ^^^ 2^(2*37+1)))
    ((((D 36 0 [37,38] ∧ D 37 0 [36,33,45]) ∧ (D 37 0 [36,33,53] ∧ (D 37 0 [36,33,5] ∧ D 37 0 [36,39,33]))) ∧ ((D 37 0 [36,39,45] ∧ D 37 0 [36,39,53]) ∧ (D 37 0 [36,39,5] ∧ (D 37 0 [36,45,53] ∧ D 37 0 [36,45,5])))) ∧ (((D 37 0 [36,53,5] ∧ D 38 0 [36,34,46]) ∧ (D 38 0 [36,34,54] ∧ (D 38 0 [36,34,6] ∧ D 38 0 [36,46,54]))) ∧ ((D 38 0 [36,46,6] ∧ (D 38 0 [36,54,6] ∧ D 38 0 [39,36,34])) ∧ (D 38 0 [39,36,46] ∧ (D 38 0 [39,36,54] ∧ D 38 0 [39,36,6]))))) := by
  exact ⟨⟨⟨⟨resolve unit (up 36 0 [37,38] (by decide)) 37,resolve unit (up 37 0 [36,33,45] (by decide)) 37⟩,⟨resolve unit (up 37 0 [36,33,53] (by decide)) 37,⟨resolve unit (up 37 0 [36,33,5] (by decide)) 37,resolve unit (up 37 0 [36,39,33] (by decide)) 37⟩⟩⟩,⟨⟨resolve unit (up 37 0 [36,39,45] (by decide)) 37,resolve unit (up 37 0 [36,39,53] (by decide)) 37⟩,⟨resolve unit (up 37 0 [36,39,5] (by decide)) 37,⟨resolve unit (up 37 0 [36,45,53] (by decide)) 37,resolve unit (up 37 0 [36,45,5] (by decide)) 37⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 37 0 [36,53,5] (by decide)) 37,resolve unit (up 38 0 [36,34,46] (by decide)) 37⟩,⟨resolve unit (up 38 0 [36,34,54] (by decide)) 37,⟨resolve unit (up 38 0 [36,34,6] (by decide)) 37,resolve unit (up 38 0 [36,46,54] (by decide)) 37⟩⟩⟩,⟨⟨resolve unit (up 38 0 [36,46,6] (by decide)) 37,⟨resolve unit (up 38 0 [36,54,6] (by decide)) 37,resolve unit (up 38 0 [39,36,34] (by decide)) 37⟩⟩,⟨resolve unit (up 38 0 [39,36,46] (by decide)) 37,⟨resolve unit (up 38 0 [39,36,54] (by decide)) 37,resolve unit (up 38 0 [39,36,6] (by decide)) 37⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224421x41 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*41)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 36, 40, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*41) ^^^ 2^(2*41)) ||| (mask x s ns ^^^ 2^(2*41+1)))
    ((((D 40 0 [41,42] ∧ (D 40 0 [41,56] ∧ D 41 0 [40,33,57])) ∧ (D 41 0 [40,33,9] ∧ (D 41 0 [40,43,33] ∧ D 41 0 [40,43,45]))) ∧ ((D 41 0 [40,43,57] ∧ (D 41 0 [40,43,9] ∧ D 41 0 [40,45,33])) ∧ ((D 41 0 [40,45,57] ∧ D 41 0 [40,45,9]) ∧ (D 41 0 [40,57,9] ∧ D 42 0 [40,34,10])))) ∧ (((D 42 0 [40,34,58] ∧ (D 42 0 [40,46,10] ∧ D 42 0 [40,46,34])) ∧ (D 42 0 [40,46,58] ∧ (D 42 0 [40,58,10] ∧ D 42 0 [43,40,10]))) ∧ ((D 42 0 [43,40,34] ∧ (D 42 0 [43,40,46] ∧ D 42 0 [43,40,58])) ∧ ((D 56 0 [48,40,24] ∧ D 56 0 [57,48,40]) ∧ (D 56 0 [58,48,40] ∧ D 56 0 [60,48,40]))))) := by
  exact ⟨⟨⟨⟨resolve unit (up 40 0 [41,42] (by decide)) 41,⟨resolve unit (up 40 0 [41,56] (by decide)) 41,resolve unit (up 41 0 [40,33,57] (by decide)) 41⟩⟩,⟨resolve unit (up 41 0 [40,33,9] (by decide)) 41,⟨resolve unit (up 41 0 [40,43,33] (by decide)) 41,resolve unit (up 41 0 [40,43,45] (by decide)) 41⟩⟩⟩,⟨⟨resolve unit (up 41 0 [40,43,57] (by decide)) 41,⟨resolve unit (up 41 0 [40,43,9] (by decide)) 41,resolve unit (up 41 0 [40,45,33] (by decide)) 41⟩⟩,⟨⟨resolve unit (up 41 0 [40,45,57] (by decide)) 41,resolve unit (up 41 0 [40,45,9] (by decide)) 41⟩,⟨resolve unit (up 41 0 [40,57,9] (by decide)) 41,resolve unit (up 42 0 [40,34,10] (by decide)) 41⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 42 0 [40,34,58] (by decide)) 41,⟨resolve unit (up 42 0 [40,46,10] (by decide)) 41,resolve unit (up 42 0 [40,46,34] (by decide)) 41⟩⟩,⟨resolve unit (up 42 0 [40,46,58] (by decide)) 41,⟨resolve unit (up 42 0 [40,58,10] (by decide)) 41,resolve unit (up 42 0 [43,40,10] (by decide)) 41⟩⟩⟩,⟨⟨resolve unit (up 42 0 [43,40,34] (by decide)) 41,⟨resolve unit (up 42 0 [43,40,46] (by decide)) 41,resolve unit (up 42 0 [43,40,58] (by decide)) 41⟩⟩,⟨⟨resolve unit (up 56 0 [48,40,24] (by decide)) 41,resolve unit (up 56 0 [57,48,40] (by decide)) 41⟩,⟨resolve unit (up 56 0 [58,48,40] (by decide)) 41,resolve unit (up 56 0 [60,48,40] (by decide)) 41⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224421x49 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*49)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 36, 40, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*49) ^^^ 2^(2*49)) ||| (mask x s ns ^^^ 2^(2*49+1)))
    ((((D 48 0 [49,50] ∧ D 48 0 [50,16]) ∧ (D 48 0 [50,56] ∧ (D 49 0 [48,33,17] ∧ D 49 0 [48,51,17]))) ∧ ((D 49 0 [48,51,33] ∧ (D 49 0 [48,51,53] ∧ D 49 0 [48,51,57])) ∧ (D 49 0 [48,53,17] ∧ (D 49 0 [48,53,33] ∧ D 49 0 [48,53,57])))) ∧ (((D 49 0 [48,57,17] ∧ (D 49 0 [48,57,33] ∧ D 50 0 [48,34,18])) ∧ (D 50 0 [48,54,18] ∧ (D 50 0 [48,54,34] ∧ D 50 0 [48,54,58]))) ∧ ((D 50 0 [48,58,18] ∧ (D 50 0 [48,58,34] ∧ D 50 0 [51,48,18])) ∧ (D 50 0 [51,48,34] ∧ (D 50 0 [51,48,54] ∧ D 50 0 [51,48,58]))))) := by
  exact ⟨⟨⟨⟨resolve unit (up 48 0 [49,50] (by decide)) 49,resolve unit (up 48 0 [50,16] (by decide)) 49⟩,⟨resolve unit (up 48 0 [50,56] (by decide)) 49,⟨resolve unit (up 49 0 [48,33,17] (by decide)) 49,resolve unit (up 49 0 [48,51,17] (by decide)) 49⟩⟩⟩,⟨⟨resolve unit (up 49 0 [48,51,33] (by decide)) 49,⟨resolve unit (up 49 0 [48,51,53] (by decide)) 49,resolve unit (up 49 0 [48,51,57] (by decide)) 49⟩⟩,⟨resolve unit (up 49 0 [48,53,17] (by decide)) 49,⟨resolve unit (up 49 0 [48,53,33] (by decide)) 49,resolve unit (up 49 0 [48,53,57] (by decide)) 49⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 49 0 [48,57,17] (by decide)) 49,⟨resolve unit (up 49 0 [48,57,33] (by decide)) 49,resolve unit (up 50 0 [48,34,18] (by decide)) 49⟩⟩,⟨resolve unit (up 50 0 [48,54,18] (by decide)) 49,⟨resolve unit (up 50 0 [48,54,34] (by decide)) 49,resolve unit (up 50 0 [48,54,58] (by decide)) 49⟩⟩⟩,⟨⟨resolve unit (up 50 0 [48,58,18] (by decide)) 49,⟨resolve unit (up 50 0 [48,58,34] (by decide)) 49,resolve unit (up 50 0 [51,48,18] (by decide)) 49⟩⟩,⟨resolve unit (up 50 0 [51,48,34] (by decide)) 49,⟨resolve unit (up 50 0 [51,48,54] (by decide)) 49,resolve unit (up 50 0 [51,48,58] (by decide)) 49⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224421x65 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*65)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 36, 40, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*65) ^^^ 2^(2*65)) ||| (mask x s ns ^^^ 2^(2*65+1)))
    ((((D 0 1 [1,2] ∧ D 1 1 [0,17,33]) ∧ (D 1 1 [0,3,17] ∧ (D 1 1 [0,3,33] ∧ D 1 1 [0,3,5]))) ∧ ((D 1 1 [0,3,9] ∧ D 1 1 [0,5,17]) ∧ (D 1 1 [0,5,33] ∧ (D 1 1 [0,5,9] ∧ D 1 1 [0,9,17])))) ∧ (((D 1 1 [0,9,33] ∧ D 2 1 [0,10,18]) ∧ (D 2 1 [0,10,34] ∧ (D 2 1 [0,18,34] ∧ D 2 1 [0,6,10]))) ∧ ((D 2 1 [0,6,18] ∧ (D 2 1 [0,6,34] ∧ D 2 1 [3,0,10])) ∧ (D 2 1 [3,0,18] ∧ (D 2 1 [3,0,34] ∧ D 2 1 [3,0,6]))))) := by
  exact ⟨⟨⟨⟨resolve unit (up 0 1 [1,2] (by decide)) 65,resolve unit (up 1 1 [0,17,33] (by decide)) 65⟩,⟨resolve unit (up 1 1 [0,3,17] (by decide)) 65,⟨resolve unit (up 1 1 [0,3,33] (by decide)) 65,resolve unit (up 1 1 [0,3,5] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 1 1 [0,3,9] (by decide)) 65,resolve unit (up 1 1 [0,5,17] (by decide)) 65⟩,⟨resolve unit (up 1 1 [0,5,33] (by decide)) 65,⟨resolve unit (up 1 1 [0,5,9] (by decide)) 65,resolve unit (up 1 1 [0,9,17] (by decide)) 65⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 1 1 [0,9,33] (by decide)) 65,resolve unit (up 2 1 [0,10,18] (by decide)) 65⟩,⟨resolve unit (up 2 1 [0,10,34] (by decide)) 65,⟨resolve unit (up 2 1 [0,18,34] (by decide)) 65,resolve unit (up 2 1 [0,6,10] (by decide)) 65⟩⟩⟩,⟨⟨resolve unit (up 2 1 [0,6,18] (by decide)) 65,⟨resolve unit (up 2 1 [0,6,34] (by decide)) 65,resolve unit (up 2 1 [3,0,10] (by decide)) 65⟩⟩,⟨resolve unit (up 2 1 [3,0,18] (by decide)) 65,⟨resolve unit (up 2 1 [3,0,34] (by decide)) 65,resolve unit (up 2 1 [3,0,6] (by decide)) 65⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224421x101 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*101)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 36, 40, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*101) ^^^ 2^(2*101)) ||| (mask x s ns ^^^ 2^(2*101+1)))
    ((((D 36 1 [37,38] ∧ D 37 1 [36,33,45]) ∧ (D 37 1 [36,33,53] ∧ (D 37 1 [36,33,5] ∧ D 37 1 [36,39,33]))) ∧ ((D 37 1 [36,39,45] ∧ D 37 1 [36,39,53]) ∧ (D 37 1 [36,39,5] ∧ (D 37 1 [36,45,53] ∧ D 37 1 [36,45,5])))) ∧ (((D 37 1 [36,53,5] ∧ D 38 1 [36,34,46]) ∧ (D 38 1 [36,34,54] ∧ (D 38 1 [36,34,6] ∧ D 38 1 [36,46,54]))) ∧ ((D 38 1 [36,46,6] ∧ (D 38 1 [36,54,6] ∧ D 38 1 [39,36,34])) ∧ (D 38 1 [39,36,46] ∧ (D 38 1 [39,36,54] ∧ D 38 1 [39,36,6]))))) := by
  exact ⟨⟨⟨⟨resolve unit (up 36 1 [37,38] (by decide)) 101,resolve unit (up 37 1 [36,33,45] (by decide)) 101⟩,⟨resolve unit (up 37 1 [36,33,53] (by decide)) 101,⟨resolve unit (up 37 1 [36,33,5] (by decide)) 101,resolve unit (up 37 1 [36,39,33] (by decide)) 101⟩⟩⟩,⟨⟨resolve unit (up 37 1 [36,39,45] (by decide)) 101,resolve unit (up 37 1 [36,39,53] (by decide)) 101⟩,⟨resolve unit (up 37 1 [36,39,5] (by decide)) 101,⟨resolve unit (up 37 1 [36,45,53] (by decide)) 101,resolve unit (up 37 1 [36,45,5] (by decide)) 101⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 37 1 [36,53,5] (by decide)) 101,resolve unit (up 38 1 [36,34,46] (by decide)) 101⟩,⟨resolve unit (up 38 1 [36,34,54] (by decide)) 101,⟨resolve unit (up 38 1 [36,34,6] (by decide)) 101,resolve unit (up 38 1 [36,46,54] (by decide)) 101⟩⟩⟩,⟨⟨resolve unit (up 38 1 [36,46,6] (by decide)) 101,⟨resolve unit (up 38 1 [36,54,6] (by decide)) 101,resolve unit (up 38 1 [39,36,34] (by decide)) 101⟩⟩,⟨resolve unit (up 38 1 [39,36,46] (by decide)) 101,⟨resolve unit (up 38 1 [39,36,54] (by decide)) 101,resolve unit (up 38 1 [39,36,6] (by decide)) 101⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224421x105 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*105)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 36, 40, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*105) ^^^ 2^(2*105)) ||| (mask x s ns ^^^ 2^(2*105+1)))
    ((((D 40 1 [41,42] ∧ D 41 1 [40,33,57]) ∧ (D 41 1 [40,33,9] ∧ (D 41 1 [40,43,33] ∧ D 41 1 [40,43,45]))) ∧ ((D 41 1 [40,43,57] ∧ D 41 1 [40,43,9]) ∧ (D 41 1 [40,45,33] ∧ (D 41 1 [40,45,57] ∧ D 41 1 [40,45,9])))) ∧ (((D 41 1 [40,57,9] ∧ D 42 1 [40,34,10]) ∧ (D 42 1 [40,34,58] ∧ (D 42 1 [40,46,10] ∧ D 42 1 [40,46,34]))) ∧ ((D 42 1 [40,46,58] ∧ (D 42 1 [40,58,10] ∧ D 42 1 [43,40,10])) ∧ (D 42 1 [43,40,34] ∧ (D 42 1 [43,40,46] ∧ D 42 1 [43,40,58]))))) := by
  exact ⟨⟨⟨⟨resolve unit (up 40 1 [41,42] (by decide)) 105,resolve unit (up 41 1 [40,33,57] (by decide)) 105⟩,⟨resolve unit (up 41 1 [40,33,9] (by decide)) 105,⟨resolve unit (up 41 1 [40,43,33] (by decide)) 105,resolve unit (up 41 1 [40,43,45] (by decide)) 105⟩⟩⟩,⟨⟨resolve unit (up 41 1 [40,43,57] (by decide)) 105,resolve unit (up 41 1 [40,43,9] (by decide)) 105⟩,⟨resolve unit (up 41 1 [40,45,33] (by decide)) 105,⟨resolve unit (up 41 1 [40,45,57] (by decide)) 105,resolve unit (up 41 1 [40,45,9] (by decide)) 105⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 41 1 [40,57,9] (by decide)) 105,resolve unit (up 42 1 [40,34,10] (by decide)) 105⟩,⟨resolve unit (up 42 1 [40,34,58] (by decide)) 105,⟨resolve unit (up 42 1 [40,46,10] (by decide)) 105,resolve unit (up 42 1 [40,46,34] (by decide)) 105⟩⟩⟩,⟨⟨resolve unit (up 42 1 [40,46,58] (by decide)) 105,⟨resolve unit (up 42 1 [40,58,10] (by decide)) 105,resolve unit (up 42 1 [43,40,10] (by decide)) 105⟩⟩,⟨resolve unit (up 42 1 [43,40,34] (by decide)) 105,⟨resolve unit (up 42 1 [43,40,46] (by decide)) 105,resolve unit (up 42 1 [43,40,58] (by decide)) 105⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224421x113 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*113)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 36, 40, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*113) ^^^ 2^(2*113)) ||| (mask x s ns ^^^ 2^(2*113+1)))
    ((((D 48 1 [49,50] ∧ D 49 1 [48,33,17]) ∧ (D 49 1 [48,51,17] ∧ (D 49 1 [48,51,33] ∧ D 49 1 [48,51,53]))) ∧ ((D 49 1 [48,51,57] ∧ D 49 1 [48,53,17]) ∧ (D 49 1 [48,53,33] ∧ (D 49 1 [48,53,57] ∧ D 49 1 [48,57,17])))) ∧ (((D 49 1 [48,57,33] ∧ D 50 1 [48,34,18]) ∧ (D 50 1 [48,54,18] ∧ (D 50 1 [48,54,34] ∧ D 50 1 [48,54,58]))) ∧ ((D 50 1 [48,58,18] ∧ (D 50 1 [48,58,34] ∧ D 50 1 [51,48,18])) ∧ (D 50 1 [51,48,34] ∧ (D 50 1 [51,48,54] ∧ D 50 1 [51,48,58]))))) := by
  exact ⟨⟨⟨⟨resolve unit (up 48 1 [49,50] (by decide)) 113,resolve unit (up 49 1 [48,33,17] (by decide)) 113⟩,⟨resolve unit (up 49 1 [48,51,17] (by decide)) 113,⟨resolve unit (up 49 1 [48,51,33] (by decide)) 113,resolve unit (up 49 1 [48,51,53] (by decide)) 113⟩⟩⟩,⟨⟨resolve unit (up 49 1 [48,51,57] (by decide)) 113,resolve unit (up 49 1 [48,53,17] (by decide)) 113⟩,⟨resolve unit (up 49 1 [48,53,33] (by decide)) 113,⟨resolve unit (up 49 1 [48,53,57] (by decide)) 113,resolve unit (up 49 1 [48,57,17] (by decide)) 113⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 49 1 [48,57,33] (by decide)) 113,resolve unit (up 50 1 [48,34,18] (by decide)) 113⟩,⟨resolve unit (up 50 1 [48,54,18] (by decide)) 113,⟨resolve unit (up 50 1 [48,54,34] (by decide)) 113,resolve unit (up 50 1 [48,54,58] (by decide)) 113⟩⟩⟩,⟨⟨resolve unit (up 50 1 [48,58,18] (by decide)) 113,⟨resolve unit (up 50 1 [48,58,34] (by decide)) 113,resolve unit (up 50 1 [51,48,18] (by decide)) 113⟩⟩,⟨resolve unit (up 50 1 [51,48,34] (by decide)) 113,⟨resolve unit (up 50 1 [51,48,54] (by decide)) 113,resolve unit (up 50 1 [51,48,58] (by decide)) 113⟩⟩⟩⟩⟩
