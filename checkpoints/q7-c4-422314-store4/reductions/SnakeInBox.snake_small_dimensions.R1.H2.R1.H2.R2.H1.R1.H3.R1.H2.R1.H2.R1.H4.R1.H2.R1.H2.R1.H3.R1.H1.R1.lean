import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,5,6,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 2 → f 20 → ¬f 25 → f 29 → ¬f 37 → f 43 → f 45 → ¬f 49 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 59 → ¬f 60 → ¬f 64 → ¬f 84 → f 96 → ¬f 100 → f 106 → f 112 → f 114 → f 115 → ¬f 120 → ¬f 123 → f 127 → False) ∧ (f 20 → ¬f 25 → f 27 → ¬f 28 → f 36 → ¬f 37 → f 43 → ¬f 49 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → f 81 → ¬f 82 → ¬f 84 → ¬f 91 → ¬f 96 → f 102 → f 105 → f 106 → f 112 → f 114 → f 115 → False) ∧ (¬f 2 → f 27 → f 42 → f 45 → f 53 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → f 96 → ¬f 105 → f 107 → f 112 → ¬f 113 → f 115 → ¬f 117 → ¬f 120 → ¬f 122 → f 127 → ¬f 128 → False) ∧ (f 29 → f 45 → f 46 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → ¬f 100 → ¬f 107 → f 112 → f 115 → ¬f 117 → ¬f 120 → f 127 → False) ∧ (¬f 2 → ¬f 25 → f 27 → f 29 → f 45 → ¬f 49 → f 50 → f 53 → ¬f 54 → f 55 → f 56 → ¬f 58 → ¬f 60 → f 62 → f 64 → ¬f 89 → ¬f 91 → ¬f 114 → ¬f 122 → False) ∧ (f 36 → f 43 → f 45 → ¬f 46 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 58 → ¬f 60 → ¬f 64 → ¬f 93 → ¬f 100 → f 114 → f 115 → ¬f 117 → ¬f 120 → f 190 → False) ∧ (¬f 2 → ¬f 25 → f 27 → f 29 → ¬f 41 → f 43 → f 45 → ¬f 49 → f 53 → ¬f 54 → ¬f 55 → ¬f 58 → ¬f 59 → ¬f 60 → f 62 → f 64 → ¬f 93 → ¬f 117 → False)
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,5,6,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 f 109 → (¬f 52 → f 53 → f 55 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → f 115 → ¬f 120 → f 127 → False)
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,5,6,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 ¬f 109 → f 124 → (¬f 52 → f 53 → f 55 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → f 115 → ¬f 120 → f 127 → False)
def H4 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,5,6,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 ¬f 109 → ¬f 124 → (¬f 52 → f 53 → f 55 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → f 115 → ¬f 120 → f 127 → False)
section
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 z inj adj a b c d e len hb hc hd sh he
  let f := fun n : Nat => if n ≤ 128 then
   ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
  else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := h1 z inj adj a b c d e len hb hc hd sh he
  refine ⟨a1,a2,a3,a4,a5,a6,a7,?_⟩
  by_cases h : f 109
  · exact h2 z inj adj a b c d e len hb hc hd sh he h
  by_cases t : f 124
  · exact h3 z inj adj a b c d e len hb hc hd sh he h t
  exact h4 z inj adj a b c d e len hb hc hd sh he h t
end
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
