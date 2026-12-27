import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,17,33,62] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 16 → f 23 → ¬f 55 → ¬f 57 → ¬f 61 → f 76 → ¬f 78 → ¬f 79 → ¬f 91 → ¬f 95 → f 96 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 113 → ¬f 115 → f 120 → ¬f 123 → f 124 → ¬f 125 → ¬f 126 → False) ∧ (¬f 7 → f 15 → ¬f 16 → ¬f 23 → ¬f 40 → ¬f 43 → f 53 → ¬f 55 → f 56 → ¬f 61 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 85 → ¬f 95 → f 97 → ¬f 99 → f 112 → ¬f 119 → ¬f 120 → False)
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,17,33,62] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 7 → ¬f 16 → f 23 → ¬f 40 → f 53 → ¬f 57 → ¬f 72 → ¬f 79 → ¬f 91 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 117 → ¬f 120 → ¬f 124 → ¬f 126 → False) ∧ (¬f 7 → f 15 → ¬f 23 → ¬f 40 → ¬f 67 → ¬f 69 → ¬f 72 → ¬f 73 → ¬f 79 → f 97 → ¬f 99 → ¬f 100 → ¬f 102 → f 104 → ¬f 112 → ¬f 113 → ¬f 117 → False) ∧ (¬f 16 → f 23 → ¬f 39 → ¬f 43 → ¬f 61 → ¬f 67 → ¬f 69 → ¬f 73 → f 79 → ¬f 95 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 113 → False)
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,17,33,62] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 7 → ¬f 16 → ¬f 55 → ¬f 59 → ¬f 61 → ¬f 72 → ¬f 79 → ¬f 91 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 115 → ¬f 126 → False) ∧ (¬f 16 → f 23 → ¬f 40 → ¬f 55 → ¬f 59 → ¬f 61 → ¬f 78 → ¬f 79 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 126 → False)
def H4 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,17,33,62] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 23 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 79 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 105 → ¬f 106 → ¬f 113 → False) ∧ (f 15 → ¬f 23 → ¬f 40 → f 61 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → ¬f 99 → ¬f 101 → ¬f 105 → ¬f 112 → False) ∧ (¬f 53 → ¬f 117 → False)
section
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro g1 g2 g3 g4 z inj adj a b c d e len hb hc hd sh he
  obtain ⟨v0,v1⟩ := g1 z inj adj a b c d e len hb hc hd sh he
  obtain ⟨v2,v3,v4⟩ := g2 z inj adj a b c d e len hb hc hd sh he
  obtain ⟨v5,v6⟩ := g3 z inj adj a b c d e len hb hc hd sh he
  obtain ⟨v7,v8,v9⟩ := g4 z inj adj a b c d e len hb hc hd sh he
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩
end
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
