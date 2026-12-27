import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) ↔ False) →
False
def H2 : Prop :=
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ ([0,36,40,48,33,31,34]:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) ↔ True) →
False
def H3 : Prop :=
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ ([0,36,40,48,33,31,34]:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) ↔ False) →
False
def H4 : Prop :=
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ ([0,36,40,48,33,31,34]:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) ↔ True) →
False
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro A B C D z inj adj ends l holes seen dbl _s _n orient
  by_cases e0 : (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1)
  · by_cases e1 : (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1)
    · exact D z inj adj ends l holes seen dbl orient (by simp [e0]) (by simp [e1])
    · exact C z inj adj ends l holes seen dbl orient (by simp [e0]) (by simp [e1])
  · by_cases e1 : (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1)
    · exact B z inj adj ends l holes seen dbl orient (by simp [e0]) (by simp [e1])
    · exact A z inj adj ends l holes seen dbl orient (by simp [e0]) (by simp [e1])
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
