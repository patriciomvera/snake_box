import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
 (¬f 28 → ¬f 31 → f 32 → ¬f 44 → ¬f 48 → f 50 → ¬f 52 → ¬f 58 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → f 90 → ¬f 105 → ¬f 108 → f 112 → ¬f 114 → ¬f 122 → ¬f 123 → ¬f 125 → ¬f 191 → False)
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
 (¬f 28 → ¬f 31 → f 32 → ¬f 44 → ¬f 48 → f 50 → ¬f 52 → ¬f 58 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → f 90 → ¬f 105 → ¬f 108 → f 112 → ¬f 114 → ¬f 122 → ¬f 123 → ¬f 125 → f 191 → False)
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
 (¬f 28 → ¬f 31 → f 32 → ¬f 44 → ¬f 48 → f 50 → ¬f 52 → ¬f 58 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → f 90 → f 105 → ¬f 108 → f 112 → ¬f 114 → ¬f 122 → ¬f 123 → ¬f 125 → ¬f 191 → False)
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
 (¬f 28 → ¬f 31 → f 32 → ¬f 44 → ¬f 48 → f 50 → ¬f 52 → ¬f 58 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → f 90 → f 105 → ¬f 108 → f 112 → ¬f 114 → ¬f 122 → ¬f 123 → ¬f 125 → f 191 → False)
section
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro g1 g2 g3 g4 z inj adj a b c d e len hb hc hd sh he
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  dsimp only
  intro h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h90 h108 h112 h114 h122 h123 h125
  by_cases h105 : f 105
  · by_cases h191 : f 191
    · exact g4 z inj adj a b c d e len hb hc hd sh he h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h90 h105 h108 h112 h114 h122 h123 h125 h191
    · exact g3 z inj adj a b c d e len hb hc hd sh he h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h90 h105 h108 h112 h114 h122 h123 h125 h191
  · by_cases h191 : f 191
    · exact g2 z inj adj a b c d e len hb hc hd sh he h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h90 h105 h108 h112 h114 h122 h123 h125 h191
    · exact g1 z inj adj a b c d e len hb hc hd sh he h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h90 h105 h108 h112 h114 h122 h123 h125 h191
end
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
