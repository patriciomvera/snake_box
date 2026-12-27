import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
import Mathlib
namespace U60WholeTop
def H1 : Prop :=
∀ ls ∈ ([[0,60,12,48,21,22,25],[0,60,12,48,21,25,37]] : List (List Nat)), ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ (ls:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ False) →
False
def H2 : Prop :=
∀ ls ∈ ([[0,60,12,48,21,22,25],[0,60,12,48,21,25,37]] : List (List Nat)), ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ (ls:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ True) →
False
def H3 : Prop :=
∀ ls ∈ ([[0,60,12,48,21,22,25],[0,60,12,48,21,25,37]] : List (List Nat)), ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ (ls:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ False) →
False
def H4 : Prop :=
∀ ls ∈ ([[0,60,12,48,21,22,25],[0,60,12,48,21,25,37]] : List (List Nat)), ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ (ls:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ True) →
False
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro A B C D d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  by_cases e0 : (∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1)
  · by_cases e1 : (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1)
    · exact D d mem z inj adj ends l holes seen dbl orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp [e0]) (by simp [e1])
    · exact C d mem z inj adj ends l holes seen dbl orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp [e0]) (by simp [e1])
  · by_cases e1 : (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1)
    · exact B d mem z inj adj ends l holes seen dbl orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp [e0]) (by simp [e1])
    · exact A d mem z inj adj ends l holes seen dbl orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp [e0]) (by simp [e1])
end U60WholeTop

namespace U60WholeChild2
def H1 : Prop :=
∀ ls ∈ ([[0,60,12,48,21,22,25],[0,60,12,48,21,25,37]] : List (List Nat)), ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ (ls:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) ↔ False) →
False
def H2 : Prop :=
∀ ls ∈ ([[0,60,12,48,21,22,25],[0,60,12,48,21,25,37]] : List (List Nat)), ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ (ls:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) ↔ True) →
False
def H3 : Prop :=
∀ ls ∈ ([[0,60,12,48,21,22,25],[0,60,12,48,21,25,37]] : List (List Nat)), ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ (ls:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) ↔ False) →
False
def H4 : Prop :=
∀ ls ∈ ([[0,60,12,48,21,22,25],[0,60,12,48,21,25,37]] : List (List Nat)), ∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ (ls:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) ↔ True) →
False
theorem main : H1 → H2 → H3 → H4 → U60WholeTop.H2 := by
  intro A B C D d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1)
  · by_cases e1 : (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1)
    · exact D d mem z inj adj ends l holes seen dbl orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp [e0]) (by simp [e1])
    · exact C d mem z inj adj ends l holes seen dbl orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp [e0]) (by simp [e1])
  · by_cases e1 : (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1)
    · exact B d mem z inj adj ends l holes seen dbl orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp [e0]) (by simp [e1])
    · exact A d mem z inj adj ends l holes seen dbl orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp [e0]) (by simp [e1])
end U60WholeChild2

namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega


def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2
end Wedge
namespace Q7.Orbit001247
def adjacent (x y : Nat) := [1,2,4,8,16,32].contains (x ^^^ y)
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1≠(p j).1
end Q7.Orbit001247
namespace Higher
open Q7.Orbit001247
structure Sheet (p : Path) (_ : Nat) (t d : List Nat) : Prop where
  holes : ((List.range 64).filter fun y => !t.contains y).length = 19
  seen : ∀ x, x ∈ t ↔ ∃ i, col p i=x
  ports : ∀ x, x ∈ d ↔ Double p x
theorem close {p : Path} (h : Good p) {i j} (e : col p i=col p j) :
    i=j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases b : (p i).1=(p j).1
  · exact .inl (h.1 (Prod.ext b (Fin.ext e)))
  exact .inr ((h.2 i j).mp (.inr ⟨b,Fin.ext e⟩))
namespace Slack
def side (b : Bool) := (List.range 64).filter (fun x => (x.testBit |> (List.range 6).countP) % 2 == b.toNat)
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
end Slack
end Higher
section
namespace Higher.Glued
open Q7.Orbit001247
set_option maxHeartbeats 5000000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 5000000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 5000000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 5000000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 5000000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 5000000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 5000000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 5000000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 5000000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 5000000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 5000000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 5000000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 5000000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 5000000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 5000000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 5000000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 5000000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 5000000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 5000000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 5000000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 5000000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 5000000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 5000000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 5000000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 5000000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li
set_option maxHeartbeats 5000000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
end Higher.Glued
end
section
namespace Higher.Glued
open  Q7.Orbit001247
variable {p : Path} {x : Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))
end Higher.Glued
end
section
namespace Higher.Glued
open Q7.Orbit001247
variable {p : Path} {x y z m i j : Nat}
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
theorem chooseC (h : Labels f idx p m) (hm : 0 < m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i < m) (hj : j < m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i < m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)
end Higher.Glued
end
section
namespace Higher.Glued
open Q7.Orbit001247
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
def ind (n x i : Nat) := n + 128*i + x
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
end Higher.Glued
end
section
namespace CertV
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end CertV

namespace CertV
open Q7.Orbit001247
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

abbrev columns := Higher.Slack.side
abbrev mult := Higher.Slack.mult ports
def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

end CertV

open Q7.Orbit001247
namespace Q7.VReach
open  CertV
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Higher.Sheet p 7 t d
  num : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  have a := h.num
  exact if_neg (Ne.symm a)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
    (a : assign p (257+2*k) = true) (b : assign p (258+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨s,i,hs,hi,dx⟩ := a
  obtain ⟨u,j,hu,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : s = u ∧ i = j := by
    cases bx : (endCol p s).testBit i <;> cases byy : (endCol p u).testBit j <;>
      simp only [bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> omega
  rw [eq.1,eq.2] at dx
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

end Q7.VReach
end
section
namespace Q7.VReach
open  CertV Q7.Orbit001247
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))
end Q7.VReach
end
section
namespace Q7.VReach
open  CertV Q7.Orbit001247
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    assign p (endpoint (project x) (sheet x)) = true ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z
end Q7.VReach
end
section
namespace Higher.Glued.VCount
open Higher.Glued
open Q7.Orbit001247
set_option maxHeartbeats 2000000 in
def miss (w : List Nat) (x : Nat) := ((List.range x).filter fun y => !w.contains y).length
set_option maxHeartbeats 2000000 in
def hole (x : Nat) := 345+x
set_option maxHeartbeats 2000000 in
def threshold (x j : Nat) := 408+20*x+j
set_option maxHeartbeats 2000000 in
noncomputable def counter (w : List Nat) (f : Assignment) (n : Nat) : Bool :=
  if n ≤ 344 then f n else if n ≤ 408 then !(w.contains (n-345))
  else decide ((n-409)%20+1 ≤ miss w ((n-409)/20))
set_option maxHeartbeats 2000000 in
theorem step (w : List Nat) (x : Nat) :
    miss w (x+1) = miss w x + if x ∈ w then 0 else 1 := by
  unfold miss
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
variable {f : Assignment} {w : List Nat}
set_option maxHeartbeats 2000000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (hole x) = true ↔ x ∉ w)
  value : ∀ x j, x≤64 → 1≤j → j≤20 → (f (threshold x j) = true ↔ j ≤ miss w x)
set_option maxHeartbeats 2000000 in
theorem counterOK (w : List Nat) (f : Assignment) : Counts (counter w f) w := by
  constructor
  · intro x hx
    rw [counter,if_neg (by unfold hole;omega),if_pos (by unfold hole;omega)]
    simp [hole]
  intro x j _ h l
  unfold counter threshold
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
      show (408+20*x+j-409)%20+1=j by omega,show (408+20*x+j-409)/20=x by omega]
set_option maxHeartbeats 2000000 in
theorem stayC (h : Counts f w) (x j : Nat) (hx : x < 64) (ok : 1≤j ∧ j≤20) :
    Valid f (neg (threshold x j) ||| pos (threshold (x+1) j)) := by
  by_cases b : f (threshold x j)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) ok.1 ok.2] at b
    rw [h.value _ _ (by omega) ok.1 ok.2]
    rw [step];omega
  exact left (negOk b)
set_option maxHeartbeats 2000000 in
theorem firstC (h : Counts f w) (x : Nat) (hx : x<64) :
    Valid f (neg (hole x) ||| pos (threshold (x+1) 1)) := by
  by_cases a : f (hole x)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) (by decide) (by decide),step,if_neg ((h.empty _ hx).mp a)]
    omega
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem incC (h : Counts f w) (x j : Nat) (ok : x<64 ∧ 2≤j ∧ j≤20) :
    Valid f (neg (hole x) ||| (neg (threshold x (j-1)) ||| pos (threshold (x+1) j))) := by
  by_cases a : f (hole x)
  · apply right
    by_cases b : f (threshold x (j-1))
    · apply right; apply posOk
      obtain ⟨hx,l,u⟩ := ok
      rw [h.value _ _ (by omega) (by omega) (by omega)] at b
      rw [h.value _ _ (by omega) (by omega) u,step,if_neg ((h.empty _ hx).mp a)]
      omega
    exact left (negOk b)
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem capC {p : Path} {d} (s : Sheet p 7 w d) (h : Counts f w) :
    Valid f (neg (threshold 64 20)) := by
  apply negOk
  rw [ne_eq,h.value _ _ (by decide) (by decide) (by decide)]
  have b : miss w 64 = 12+7 := s.holes
  omega
end Higher.Glued.VCount
end
section
namespace Q7.VReach
open Q7.Orbit001247 CertV
open scoped Classical
noncomputable def start (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else decide (n-281 ∈ d)
noncomputable def middle (p : Path) (d t : List Nat) (n : Nat) : Bool :=
  if n ≤ 1708 then Higher.Glued.VCount.counter t (start p d) n else Higher.Glued.phase p (n-1708)
noncomputable def total (t : List Nat) (p : Path) (d : List Nat) :=
  Higher.Glued.extend p (middle p d t) 1836
variable {p : Path} {d t : List Nat}
theorem small (n : Nat) (b : n ≤ 1708) :
    total t p d n = Higher.Glued.VCount.counter t (start p d) n := by
  unfold total Higher.Glued.extend
  rw [if_pos (by omega),middle,if_pos b]
theorem beforeF {x : Nat} (b : x ≤ 280) : total t p d x = assign p x := by
  rw [small _ (by omega),Higher.Glued.VCount.counter,if_pos (by omega),start,if_pos b]
theorem counters : Higher.Glued.VCount.Counts (total t p d) t := by
  constructor
  · intro x hx
    rw [small _ (by unfold Higher.Glued.VCount.hole;omega)]
    exact (Higher.Glued.VCount.counterOK _ _).empty _ hx
  intro x j hx hj jl
  rw [small _ (by unfold Higher.Glued.VCount.threshold;omega)]
  exact (Higher.Glued.VCount.counterOK _ _).value _ _ hx hj jl
theorem basePhysical (x : Nat) (b : Higher.Glued.inside x) : middle p d t x = Higher.Glued.assign p x := by
  unfold Higher.Glued.inside at b
  rw [middle,if_pos (by omega),Higher.Glued.VCount.counter,if_pos (by omega),start,if_pos (by omega)]
  unfold assign Higher.Glued.assign
  simp only [decide_eq_decide,if_pos b.2] <;> rfl
theorem labels : Higher.Glued.Labels (total t p d) (Higher.Glued.ind 1836) p 3 ∧
    Higher.Glued.Labels (total t p d) (Higher.Glued.ind 2220) p 5 :=
  (Higher.Glued.extendLabels (n:=1836) (by decide) (basePhysical (p:=p) (d:=d) (t:=t))).2
end Q7.VReach
end
section
namespace Q7.VReach
open Q7.Orbit001247 CertV
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def D (x : Nat) := 281+x
set_option maxHeartbeats 3000000 in
theorem delta (x : Nat) (b : x<64) : total t p d (D x) = true ↔ x ∈ d := by
  rw [small _ (by unfold D;omega),Higher.Glued.VCount.counter,if_pos (by unfold D;omega),start,
      if_neg (by unfold D;omega),decide_eq_true_eq]
  simp [D]
include h
set_option maxHeartbeats 3000000 in
theorem portPin (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (total t p d) (pos (slot x s)) := by
  obtain ⟨i,_,_,l,_⟩ := (h.sh.ports x).mp a
  have b : x < 64 := l ▸ col_lt p i
  apply posOk
  rw [beforeF (by unfold slot;omega),cell b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.sh.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 3000000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (total t p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : total t p d (D x)
  · exact right (portPin h x s ((delta _ ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 3000000 in
theorem absent (x : Nat) (b : x<64) (no : x ∉ d) :
    Valid (total t p d) (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : total t p d (slot x 0)
  · apply right;apply negOk;intro u
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at a
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.sh.ports x).mpr
    rcases Higher.close h.ord (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
end Q7.VReach
end
section
namespace Q7.VReach
open CertV Q7.Orbit001247
variable {p : Path} {d t : List Nat} (h : Physical d t p)

variable (ext : Path → List Nat → Nat → Bool) (before : ∀ {d : List Nat} {x : Nat}, x ≤ 280 → ext p d x = assign p x)
include before
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      pos (endpoint (project x) (sheet x))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with z|⟨y,hy,r⟩
    · apply right
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)
end Q7.VReach
end
section
namespace Higher.Glued
open Q7.Orbit001247
open Q7.VReach (middle basePhysical)
variable {p : Path}
theorem phaseV (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.VReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1708+x,1708+z]) := by
  let f := Q7.VReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.VReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1708+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.VReach.total extend
    rw [if_pos (by omega),middle,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (1708+x)
          · exact anyOk (x:=1708+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=1708+x) (by simp) (negOk h)
        · by_cases h : f (1708+x)
          · exact anyOk (x:=1708+x) (by simp) (posOk h)
          · exact anyOk (x:=1708+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))
end Higher.Glued
end
section
namespace Q7.VReach
open Q7.Orbit001247 CertV
variable {p : Path} {d t : List Nat} (h : Physical d t p)
include h in
theorem mustExit (S : Nat → Prop)
    (a : ∃ i, S (idAt p i)) (b : ∃ i, ¬ S (idAt p i)) :
    ∃ i j, S (idAt p i) ∧ ¬ S (idAt p j) ∧ near (idAt p i) (idAt p j) := by
  apply Classical.byContradiction
  intro no
  have same (i j : Fin 52) (e : i.val + 1 = j.val) : S (idAt p i) ↔ S (idAt p j) := by
    constructor
    · intro mem
      exact Classical.byContradiction fun n => no ⟨i,j,mem,n,(edge h _ _).mpr (.inl e)⟩
    · intro mem
      exact Classical.byContradiction fun n => no ⟨j,i,mem,n,(edge h _ _).mpr (.inr e)⟩
  have flat (n : Nat) (l : n < 52) : S (idAt p 0) ↔ S (idAt p ⟨n,l⟩) := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => exact (ih (by omega)).trans (same ⟨n,by omega⟩ _ rfl)
  obtain ⟨i,si⟩ := a
  obtain ⟨j,sj⟩ := b
  exact sj ((flat j.val j.isLt).mp ((flat i.val i.isLt).mpr si))
include h in
theorem leavePort (x : Nat) (a : x ∈ d) (ys : List Nat)
    (cover : ∀ v : Fin 128, project (v.val+1) ≠ x →
      (near (slot x 0) (v.val+1) ∨ near (slot x 1) (v.val+1)) → v.val+1 ∈ ys) :
    Valid (total t p d) (lits pos ys) := by
  have z : ∃ i, project (idAt p i) = x := by
    obtain ⟨i,_,_,e,_⟩ := (h.sh.ports x).mp a
    exact ⟨i,(proj p i).trans e⟩
  have out : ∃ i, project (idAt p i) ≠ x := by
    by_cases eq : x = 0
    · obtain ⟨i,_,_,e,_⟩ := (h.sh.ports 48).mp (h.sub (by decide))
      exact ⟨i,by rw [proj,e,eq]; decide⟩
    obtain ⟨i,_,_,e,_⟩ := (h.sh.ports 0).mp (h.sub (by decide))
    exact ⟨i,by rw [proj,e];exact Ne.symm eq⟩
  obtain ⟨i,j,u,v,b⟩ := mustExit h (fun y => project y = x) z out
  have l := bounds p j
  unfold inside at l
  have e : idAt p i = slot x (sheet (idAt p i)) := by rw [←u,inv (bounds _ _)]
  rw [e] at b
  have w := layer_lt p i
  rw [←side] at w
  have mem : idAt p j ∈ ys := by
    have q := cover ⟨idAt p j - 1,by omega⟩
    simp only [Nat.sub_add_cancel l.1] at q
    apply q v
    rcases (show sheet (idAt p i) = 0 ∨ sheet (idAt p i) = 1 by omega) with c|c
    · exact .inl (by rw [←c];exact b)
    exact .inr (by rw [←c];exact b)
  apply anyOk (g:=pos) mem
  apply posOk
  rw [beforeF (by omega)]
  exact (hit (bounds _ _)).mpr ⟨j,rfl⟩
end Q7.VReach
end
section
namespace Q7.VReach
open Q7.Orbit001247 CertV Higher
variable {p : Path}
set_option maxHeartbeats 5000000 in
def N0 : List Nat := [1,2,4,8,16,32]
set_option maxHeartbeats 5000000 in
def oriented (p : Path) :=
  ∀ x ∈ N0, Seen p x 1 → ∃ y ∈ N0, y < x ∧ Seen p y 0
set_option maxHeartbeats 5000000 in
theorem orientC (o : oriented p) (x : Nat) (xs : List Nat)
    (ok : x ∈ N0 ∧ x < 64 ∧ ∀ y ∈ N0, y < x → y ∈ xs) :
    Valid (total t p d) (neg (slot x 1) ||| lits (fun z => pos (slot z 0)) xs) := by
  by_cases a : total t p d (slot x 1)
  · apply right
    rw [beforeF (by unfold slot;omega),cell ok.2.1 (by decide)] at a
    obtain ⟨y,m,b,c⟩ := o _ ok.1 a
    apply anyOk (g:=fun z => pos (slot z 0)) (ok.2.2 y m b)
    apply posOk
    rw [beforeF (by unfold slot;omega),cell (by omega) (by decide)]
    exact c
  exact left (negOk a)
end Q7.VReach
end
section
namespace Q7.VReach
open CertV Q7.Orbit001247
variable {p : Path} {d t r : List Nat} {ps : List (Nat × Nat)}
set_option maxHeartbeats 3000000 in
def Fit (r : List Nat) (ps : List (Nat × Nat)) (d : List Nat) :=
  ∃ a ∈ ps, ∀ x, x ∈ d ↔ x ∈ r ++ [a.1,a.2]
set_option maxHeartbeats 3000000 in
theorem pc (fit : Fit r ps d) (xs ys : List Nat)
    (ok : ∀ a ∈ ps, (∃ x ∈ xs, x<64 ∧ x ∉ r++[a.1,a.2]) ∨
      (∃ y ∈ ys, y<64 ∧ y ∈ r++[a.1,a.2])) :
    Valid (total t p d) (lits (fun x => neg (D x)) xs ||| lits (fun x => pos (D x)) ys) := by
  obtain ⟨a,b,e⟩ := fit
  rcases ok a b with ⟨x,u,l,v⟩|⟨x,u,l,v⟩
  · apply left;apply anyOk (g:=fun x => neg (D x)) u
    exact negOk (fun h => v ((e x).mp ((delta x l).mp h)))
  apply right;apply anyOk (g:=fun x => pos (D x)) u
  exact posOk ((delta x l).mpr ((e x).mpr v))
variable (h : Physical d t p)
include h in
set_option maxHeartbeats 3000000 in
theorem bothC (x : Nat) (b : x<64) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| pos (D x)) := by
  by_cases a : x ∈ d
  · exact right (posOk ((delta x b).mpr a))
  exact left (absent h x b a)
include h in
set_option maxHeartbeats 3000000 in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Higher.Glued.VCount.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))
end Q7.VReach
end
namespace Wedge
theorem color27 {z : Fin 52 → Bool × Fin 64} {t d : List Nat}
    (h : Q7.VReach.Physical d t z) :
    (∀ b, (emptyCols t).countP (shade b) ≤ 10) ∧
    (emptyCols t).countP (shade (odd6 (z 0).2.val)) ≤ 9 := by
  obtain ⟨inj,adj⟩ := h.ord
  let p := restore27 z
  have pair (i j) : (p i).2=(p j).2 ↔ (z i).2=(z j).2 := by
    rw [← pack_injective.eq_iff]
    change col (restore27 z) i = col (restore27 z) j ↔ _
    rw [back27,back27,Fin.val_inj]
  have g : Good p := by
    constructor
    · intro i j e
      apply inj
      exact Prod.ext (show (p i).1 = (p j).1 from congrArg Prod.fst e) ((pair i j).mp (congrArg Prod.snd e))
    intro i j
    rw [← adj_pack,pair]
    change ((z i).1=(z j).1 ∧ adjacent (col (restore27 z) i) (col (restore27 z) j)) ∨ _ ↔ _
    rw [back27,back27]
    exact adj i j
  obtain ⟨w,v,sh⟩ := projection p g
  have he : emptyCols w = emptyCols t := by
    have eq : ∀ x, w.contains x = t.contains x := by
      intro x
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,sh.seen,h.sh.seen,p,back27]
    unfold emptyCols
    simp only [eq]
  have hz : (emptyCols t).length = 19 := h.sh.holes
  have cap := sh.capacity
  rw [he,hz] at cap
  have ar := sh.area
  have b := sh.split odd6
  rw [he,show cube.countP odd6 = 32 by decide] at b
  have bal := sh.balance
  change 2*w.countP odd6+1 = w.length + bit (col (restore27 z) 0) + bit (col (restore27 z) 51) at bal
  rw [back27,back27] at bal
  constructor
  · intro c
    have le := (cap.2 c).2
    unfold Wedge.cap at le
    omega
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  have := comp (emptyCols t)
  unfold bit at bal
  cases hx : odd6 (z 0).2.val
  · simp [hx] at bal
    split at bal <;> omega
  rw [show shade true = odd6 by funext i;simp [shade]]
  simp [hx] at bal
  split at bal <;> omega
end Wedge
namespace Q7.VReach
open CertV Q7.Orbit001247
open Wedge (cube shade emptyCols odd6)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def bank (b : Bool) := cube.filter (shade b)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem banks (b) : (bank b).length = 32 := by cases b <;> decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def holes (t : List Nat) (b : Bool) (i : Nat) :=
  ((bank b).take i).countP fun x => !t.contains x
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def idx (b : Bool) (i j : Nat) := 2860 + b.toNat*352 + i*11 + j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
noncomputable def plus (t : List Nat) (p : Path) (d : List Nat) (n : Nat) :=
  if n ≤ 2860 then total t p d n else
  decide ((n-2861)%11+1 ≤ holes t (decide (3212 < n)) ((n-2861)%352/11+1))
variable {t d : List Nat} {p : Path}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem carry {m} (h : Valid (total t p d) m) (bound : m < 2^5722) :
    Valid (plus t p d) m := by
  obtain ⟨k,u,v⟩ := h
  have le : k < 5722 := by
    apply Classical.byContradiction;intro z
    have l := Nat.pow_le_pow_right (by decide : 0<2) (show 5722 ≤ k by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound l)] at u
    contradiction
  exact ⟨k,u,by rw [plus,if_pos (by omega)]; exact v⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem val (b : Bool) (i j : Nat) (l : i<32) (a : 1 ≤ j) (e : j ≤ 11) :
    plus t p d (idx b i j) = true ↔ j ≤ holes t b (i+1) := by
  unfold plus
  rw [if_neg (by unfold idx;omega),decide_eq_true_eq]
  have z : decide (3212 < idx b i j) = b := by cases b <;> simp [idx] <;> omega
  rw [z]
  cases b <;> simp only [idx,Bool.toNat_false,Bool.toNat_true]
  · rw [show (2860+0*352+i*11+j-2861)%11+1=j by omega,
        show (2860+0*352+i*11+j-2861)%352/11=i by omega]
  rw [show (2860+1*352+i*11+j-2861)%11+1=j by omega,
      show (2860+1*352+i*11+j-2861)%352/11=i by omega]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem step (b : Bool) (i x : Nat) (l : i<32)
    (hx : (bank b)[i]? = some x) :
    holes t b (i+1) = holes t b i + if x ∈ t then 0 else 1 := by
  have lt : i < (bank b).length := by rw [banks];exact l
  have e : (bank b)[i]=x := by rw [List.getElem?_eq_getElem lt] at hx; exact Option.some.inj hx
  unfold holes
  rw [List.take_succ_eq_append_getElem lt,e,List.countP_append]
  by_cases m : x ∈ t <;> simp [m]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem monoC (b : Bool) (i j : Nat) (ok : 0 < i ∧ i<32 ∧ 1≤j ∧ j≤11) :
    Valid (plus t p d) (neg (idx b (i-1) j) ||| pos (idx b i j)) := by
  obtain ⟨a,l,r,s⟩ := ok
  by_cases m : plus t p d (idx b (i-1) j)
  · apply right;apply posOk
    rw [val b _ _ (by omega) r s,Nat.sub_add_cancel a] at m
    rw [val b _ _ l r s]
    have e : i < (bank b).length := by rw [banks];exact l
    have := step (t:=t) b i _ l (List.getElem?_eq_getElem e)
    omega
  exact left (negOk m)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def inc (b : Bool) (i x j : Nat) :=
  neg (Higher.Glued.VCount.hole x) ||| ((if j=1 then 0 else neg (idx b (i-1) (j-1))) ||| pos (idx b i j))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem incC (b : Bool) (i x j : Nat)
    (ok : i<32 ∧ x<64 ∧ (bank b)[i]?=some x ∧ 1≤j ∧ j≤11 ∧ (j=1 ∨ i>0)) :
    Valid (plus t p d) (inc b i x j) := by
  obtain ⟨l,c,k,u,r,o⟩ := ok
  unfold inc
  by_cases a : plus t p d (Higher.Glued.VCount.hole x)
  · apply right
    rw [plus,if_pos (by unfold Higher.Glued.VCount.hole;omega),counters.empty _ c] at a
    by_cases g : j=1
    · apply right;apply posOk;rw [val b _ _ l u r,step b i x l k,if_neg a]; omega
    rw [if_neg g]
    by_cases t1 : plus t p d (idx b (i-1) (j-1))
    · apply right;apply posOk
      rw [val b _ _ (by omega) (by omega) (by omega),Nat.sub_add_cancel (by omega)] at t1
      rw [val b _ _ l u r,step b i x l k,if_neg a];omega
    exact left (negOk t1)
  exact left (negOk a)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem allH (b : Bool) : holes t b 32 = (emptyCols t).countP (shade b) := by
  unfold holes
  rw [List.take_of_length_le (by rw [banks])]
  simp only [bank,emptyCols,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm]
variable (h : Physical d t p)
include h in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem limitC (b : Bool) : Valid (plus t p d) (neg (idx b 31 11)) := by
  apply negOk;rw [ne_eq,val b _ _ (by decide) (by decide) (by decide),allH]
  exact Nat.not_le.mpr (Nat.lt_succ_of_le ((Wedge.color27 h).1 b))
include h in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem endC (x : Nat) (b : Bool) (ok : x<64 ∧ odd6 x = b) :
    Valid (plus t p d) (neg (endpoint x 0) ||| neg (idx b 31 10)) := by
  by_cases a : plus t p d (endpoint x 0)
  · apply right;apply negOk
    rw [plus,if_pos (by unfold endpoint;omega),beforeF (by unfold endpoint;omega),
      atEnd ok.1 (by decide)] at a
    change col p 0 = x at a
    rw [ne_eq,val b _ _ (by decide) (by decide) (by decide),allH]
    have bound := (Wedge.color27 h).2
    have okOdd : Wedge.odd6 (p 0).2.val = b := (congrArg Wedge.odd6 a).trans ok.2
    rw [okOdd] at bound
    omega
  exact left (negOk a)
end Q7.VReach
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact

namespace Q7.VReach.Reuse27TopA
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 57662313) (leaf 55794309)) (leaf 138005018534011)) (.fork (leaf 55827081) (leaf 87421711769627))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 56924943)) (leaf 85214097530899)) (.fork (leaf 57269049) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 58219437) (leaf 138004481400955)) (leaf 49796268086)) (.fork (leaf 56548065) (leaf 140204578791547))) (.fork (.fork (leaf 52883652708) (leaf 443643552467)) (.fork (leaf 440556167885) (leaf 54352341))))) :=
  ⟨⟨⟨⟨⟨(monoC true 27 10 (by decide)),(monoC true 17 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 53286355050) (leaf 464584073995)) (leaf 53221707)) (.fork (leaf 56187573) (leaf 54628696190))) (.fork (.fork (leaf 250) (leaf 130)) (.fork (leaf 57645927) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 140204578660475)) (leaf 9328181252)) (.fork (leaf 56908557) (leaf 452637237995))) (.fork (.fork (leaf 50601672770) (leaf 72020360585219)) (.fork (leaf 120409073868827) (leaf 451294896871))))) :=
  ⟨⟨⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 3 3 (by decide))⟩,⟨(monoC true 19 8 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(incC true 13 26 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 470893077275) (leaf 55614063)) (leaf 53582199)) (.fork (leaf 56007327) (leaf 53959077))) (.fork (.fork (.fork (leaf 58022805) (leaf 55269957)) (leaf 154)) (.fork (leaf 470758843163) (leaf 54680061)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 55466589)) (leaf 46574649350)) (.fork (leaf 56728311) (leaf 455724622579))) (.fork (.fork (leaf 125909316690019) (leaf 48453926946)) (.fork (leaf 48185458718) (leaf 54712833))))) :=
  ⟨⟨⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 16 6 (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 18 8 (by decide)),(monoC true 7 4 (by decide))⟩⟩,⟨⟨⟨(monoC true 29 10 (by decide)),(monoC true 14 7 (by decide))⟩,(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 9 (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(monoC true 15 8 (by decide))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 129207851573347) (leaf 102815008776219)) (leaf 432904823479)) (.fork (leaf 56367819) (leaf 137997233135739))) (.fork (.fork (leaf 56892171) (leaf 464718308107)) (.fork (leaf 473846227747) (leaf 85218258280467)))) (.fork (.fork (.fork (.fork (leaf 98) (leaf 125909316427875)) (leaf 133)) (.fork (leaf 57088803) (leaf 133606032564323))) (.fork (.fork (leaf 455858856691) (leaf 139105067163771)) (.fork (leaf 120407060602907) (leaf 55974555))))) :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,(incC true 1 2 2 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 7 (by decide)),(incC true 22 44 8 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 473980461859) (leaf 56335047)) (leaf 139105067032699)) (.fork (leaf 55990941) (leaf 442032743119))) (.fork (.fork (.fork (leaf 476933612333) (leaf 57105189)) (leaf 72022508068867)) (.fork (leaf 54516201) (leaf 54860307)))) (.fork (.fork (.fork (.fork (leaf 58399683) (leaf 140204578398331)) (leaf 46843117578)) (.fork (leaf 452771472107) (leaf 140204578857083))) (.fork (.fork (leaf 56711925) (leaf 57285435)) (.fork (leaf 50064736314) (leaf 54532587))))) :=
  ⟨⟨⟨⟨⟨(incC true 28 56 11 (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 24 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(monoC true 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 7 (by decide)),(monoC true 25 9 (by decide))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133605898084451) (leaf 55253571)) (leaf 434515632827)) (.fork (leaf 55630449) (leaf 478410187567))) (.fork (.fork (leaf 122) (leaf 2)) (.fork (leaf 54155709) (leaf 54139323)))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 464852542219)) (leaf 1105924)) (.fork (leaf 54876693) (leaf 52212482138))) (.fork (.fork (leaf 56351433) (leaf 133606435217507)) (.fork (leaf 120407194820635) (leaf 452905706219))))) :=
  ⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(monoC true 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(incC true 14 28 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 53823291506) (leaf 56515293)) (leaf 53401953)) (.fork (leaf 55810695) (leaf 53762445))) (.fork (.fork (leaf 57842559) (leaf 26)) (.fork (leaf 54335955) (leaf 54499815)))) (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 55646835)) (leaf 46440415236)) (.fork (leaf 451160662759) (leaf 55433817))) (.fork (.fork (leaf 56531679) (leaf 107213323526147)) (.fork (leaf 48051224604) (leaf 54893079))))) :=
  ⟨⟨⟨⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 4 3 (by decide))⟩,⟨(monoC true 17 7 (by decide)),(monoC true 6 3 (by decide))⟩⟩,⟨⟨(monoC true 28 10 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(monoC true 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(monoC true 16 8 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 6 (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩,⟨⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 58039191) (leaf 102814874558491)) (leaf 52642485)) (.fork (leaf 55450203) (leaf 58203051))) (.fork (.fork (leaf 467671458581) (leaf 467805692693)) (.fork (leaf 442166977231) (leaf 443777786579)))) (.fork (.fork (.fork (.fork (leaf 54494462076) (leaf 129207986053219)) (leaf 124801482793059)) (.fork (leaf 54696447) (leaf 138005018271867))) (.fork (.fork (leaf 56171187) (leaf 57465681)) (.fork (leaf 138004481663099) (leaf 56154801))))) :=
  ⟨⟨⟨⟨⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(incC true 0 1 1 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(monoC true 30 10 (by decide))⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(incC true 7 14 5 (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 7 (by decide)),(monoC true 26 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57662313) (leaf 55794309)) (leaf 138005018534011)) (.fork (leaf 55827081) (leaf 87421711769627))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 56924943)) (leaf 85214097530899)) (.fork (leaf 57269049) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 58219437) (leaf 138004481400955)) (leaf 49796268086)) (.fork (leaf 56548065) (leaf 140204578791547))) (.fork (.fork (leaf 52883652708) (leaf 443643552467)) (.fork (leaf 440556167885) (leaf 54352341))))) (.fork (.fork (.fork (.fork (.fork (leaf 53286355050) (leaf 464584073995)) (leaf 53221707)) (.fork (leaf 56187573) (leaf 54628696190))) (.fork (.fork (leaf 250) (leaf 130)) (.fork (leaf 57645927) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 140204578660475)) (leaf 9328181252)) (.fork (leaf 56908557) (leaf 452637237995))) (.fork (.fork (leaf 50601672770) (leaf 72020360585219)) (.fork (leaf 120409073868827) (leaf 451294896871)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470893077275) (leaf 55614063)) (leaf 53582199)) (.fork (leaf 56007327) (leaf 53959077))) (.fork (.fork (.fork (leaf 58022805) (leaf 55269957)) (leaf 154)) (.fork (leaf 470758843163) (leaf 54680061)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 55466589)) (leaf 46574649350)) (.fork (leaf 56728311) (leaf 455724622579))) (.fork (.fork (leaf 125909316690019) (leaf 48453926946)) (.fork (leaf 48185458718) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 129207851573347) (leaf 102815008776219)) (leaf 432904823479)) (.fork (leaf 56367819) (leaf 137997233135739))) (.fork (.fork (leaf 56892171) (leaf 464718308107)) (.fork (leaf 473846227747) (leaf 85218258280467)))) (.fork (.fork (.fork (.fork (leaf 98) (leaf 125909316427875)) (leaf 133)) (.fork (leaf 57088803) (leaf 133606032564323))) (.fork (.fork (leaf 455858856691) (leaf 139105067163771)) (.fork (leaf 120407060602907) (leaf 55974555))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 473980461859) (leaf 56335047)) (leaf 139105067032699)) (.fork (leaf 55990941) (leaf 442032743119))) (.fork (.fork (.fork (leaf 476933612333) (leaf 57105189)) (leaf 72022508068867)) (.fork (leaf 54516201) (leaf 54860307)))) (.fork (.fork (.fork (.fork (leaf 58399683) (leaf 140204578398331)) (leaf 46843117578)) (.fork (leaf 452771472107) (leaf 140204578857083))) (.fork (.fork (leaf 56711925) (leaf 57285435)) (.fork (leaf 50064736314) (leaf 54532587))))) (.fork (.fork (.fork (.fork (.fork (leaf 133605898084451) (leaf 55253571)) (leaf 434515632827)) (.fork (leaf 55630449) (leaf 478410187567))) (.fork (.fork (leaf 122) (leaf 2)) (.fork (leaf 54155709) (leaf 54139323)))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 464852542219)) (leaf 1105924)) (.fork (leaf 54876693) (leaf 52212482138))) (.fork (.fork (leaf 56351433) (leaf 133606435217507)) (.fork (leaf 120407194820635) (leaf 452905706219)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53823291506) (leaf 56515293)) (leaf 53401953)) (.fork (leaf 55810695) (leaf 53762445))) (.fork (.fork (leaf 57842559) (leaf 26)) (.fork (leaf 54335955) (leaf 54499815)))) (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 55646835)) (leaf 46440415236)) (.fork (leaf 451160662759) (leaf 55433817))) (.fork (.fork (leaf 56531679) (leaf 107213323526147)) (.fork (leaf 48051224604) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 58039191) (leaf 102814874558491)) (leaf 52642485)) (.fork (leaf 55450203) (leaf 58203051))) (.fork (.fork (leaf 467671458581) (leaf 467805692693)) (.fork (leaf 442166977231) (leaf 443777786579)))) (.fork (.fork (.fork (.fork (leaf 54494462076) (leaf 129207986053219)) (leaf 124801482793059)) (.fork (leaf 54696447) (leaf 138005018271867))) (.fork (.fork (leaf 56171187) (leaf 57465681)) (.fork (leaf 138004481663099) (leaf 56154801))))))))
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨bLLL h ori sub fit,bLLR h ori sub fit⟩,⟨bLRL h ori sub fit,bLRR h ori sub fit⟩⟩,⟨⟨bRLL h ori sub fit,bRLR h ori sub fit⟩,⟨bRRL h ori sub fit,bRRR h ori sub fit⟩⟩⟩
def a0 : List Nat := [9768717381629379374689203208764038436006002939,7961989875542820998430720314,20727089596683885151561291367138192786231904007499153872,310873379053519081027489387198966022550033924723,1877172519548,552720114389501975889365208597103250]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 147 (Replay.Compact.unpack 512 147 27599712521454200607063368571501760978774867134969205122271541364694551012503856079570892428665164275304527078015094884375447407050733639817598299180589668638264609067564524588960989853349400699079419078972149229049526729395974170400430150539172523551107585261893050474369716155569949325660013176602737361108270217499109924117683147129684948499567240388403776639487257884650915675524019984030027461118147052948614430335501564006605945755806242769898146404464996335901988652827372762260605508452047594425769063535213984834011461485098447119859273398509067164550196225159857941545041926299400411308511037447213409970347949446075236060712118965258510418192451882598200014458497660366163314682495865087054839419598032481348443465417524381496961024627607833162330006871079667964825132615457966126710344081647694788901837810519360744809445816941041433428518417930535421081354152170088157910368989123404688164905169747299601240440873129316757798722698645028646105343590577351007481470011406035562300213341917393018988658877585887002926622629658594853111845141675543349467088214697837653382763068885020111242886915900516529257774242689637626493889579973543003552057133330743319123896626949107714085118734985604944614564310178480569913548622852924141726105907393264389222723122980396975777319416357124920991063920429512948541125532508427835711608218571602935516438951154446833675937041910234124823521180033153932529330262200544523973298600577833573430642495696704673022386375054593354626657997712778147863851056110136405869768679466442563075027947204879205019642920680319563718479853727126706353829146188157697287310086421827140997747416829141625435024277117237964246680767375222290889524201556475946091938179666603749605226422036084948841617383765858688897901899175916483653209800215178614187006703634568576246119478283016285736995871294963436926310980061956281484623816899698446085891512219245760130837348838185599640199731065844459777120000507595532218362313366741623092018850885200237608847913610734257715560244548893131455043430031128888895389564876870133956364720024090650297537593935271567181128328250861296759442141240606093676415790361166381737972721535188619330453045547231302800995875900373347926722021794141031209173624829831362037876791684923094955150121589429056023438666716448222992304098703023632326475374998226682156256489389584085151731773508538931708605786365169084783469794768652860940216976946638277657267376957256805734756587602946248282022966507576924963960397133303795094510724722297088840778628032964072252887251949394795521872503066490911745930351449864574126182541167824148340411768474527875221877109562436432197065382331391675161044133007883327680409581422971800996937730)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [120968104543653513572697619535484814092]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 122 s1 659 (Replay.Compact.unpack 122 659 184887976473164870433598147488663163182480988087020434846033495721634474571745861402150433652734281451481490088441569195200511465690403533935982355663503461045579443453402429453952735566664702672567127131786620678502546240584675373857422334616603120188733121472199076399856794874959020557877289244227209117953529595066693453999436535586005759374853598622552007614407699156959001629944616492868436483885573377523261287148252249946894745950747013045372230615773686605805074504843322174058135597979589906910928453556784254206749419841001628534414731564334635174862474103029465091572086455848988156289237669237313020278441003974881)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
set_option maxHeartbeats 2000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 6129982163463555433433398249806038560616413238095512656 := by
  have h := step1 (step0 (init c)) 780
  rw [show get s2 780 = 6129982163463555433433398249806038560616413238095512656 by decide +kernel] at h
  exact h
end Reuse27TopA
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27TopA {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27TopA (f : Nat → Bool) (h : Replay.Sat f 6129982163463555433433398249806038560616413238095512656)
    (b2 : f 2 = false)
    (b3 : f 3 = false)
    (b5 : f 5 = false)
    (b9 : f 9 = true)
    (b15 : f 15 = false)
    (b27 : f 27 = false)
    (b29 : f 29 = false)
    (b51 : f 51 = true)
    (b91 : f 91 = false)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 6129982163463555433433398249806038560616413238095512656 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (6129982163463555433433398249806038560616413238095512656 : Nat).testBit z.val → z.val=4 ∨ z.val=6 ∨ z.val=10 ∨ z.val=19 ∨ z.val=30 ∨ z.val=54 ∨ z.val=58 ∨ z.val=103 ∨ z.val=182 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b5,b9,b15,b27,b29,b51,b91] at ok
set_option maxHeartbeats 2000000 in
theorem U60WholeTop.caseTopA : U60WholeTop.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  have incl : [0,60,12,48,21] ⊆ d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> decide
  have hp : Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      (incl ((show CertV.ports ⊆ [0,60,12,48,21] by decide) hx))⟩
  have fit : Fit [0,60,12,48,21] [(22,25),(25,37)] d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨(22,25),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(25,37),by decide,fun _ => Iff.rfl⟩
  have result := Reuse27TopA.last (plus l z d) (Reuse27TopA.link hp orient incl fit)
  have b2 : plus l z d 2 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b3 : plus l z d 3 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j2.mp (eq.mp a))
  have b5 : plus l z d 5 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b9 : plus l z d 9 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 8 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b27 : plus l z d 27 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 27 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 26 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b91 : plus l z d 91 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 91 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 26 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
  exact block27TopA (plus l z d) result b2 b3 b5 b9 b15 b27 b29 b51 b91


namespace Q7.VReach.Reuse27TopC
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57662313) (leaf 136904835670185)) (.fork (leaf 53418339) (leaf 460154348287))) (.fork (.fork (leaf 100617059377319) (leaf 102814874558491)) (leaf 455858856691))) (.fork (.fork (.fork (leaf 55056939) (leaf 461630923525)) (.fork (leaf 629) (leaf 56875785))) (.fork (.fork (leaf 44) (leaf 50601672770)) (leaf 4555235)))) :=
  ⟨⟨⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 4 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 13 5 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 139105067163771) (leaf 134702322065461)) (.fork (leaf 44562194537) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 39729766433) (leaf 478275953455)) (leaf 464718308107))) (.fork (.fork (.fork (leaf 46843117578) (leaf 66527500754985)) (leaf 54532587)) (.fork (.fork (leaf 14844816416771) (leaf 911196409186092209084383756336)) (leaf 4432411)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58219437) (leaf 846815668756377456688769843222)) (.fork (leaf 1084509830362490931464203583542) (leaf 132505178579145))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 455590388467)) (leaf 56367819))) (.fork (.fork (.fork (leaf 120407194820635) (leaf 136905775308983)) (leaf 105014166282395)) (.fork (.fork (leaf 68725987057749) (leaf 124808731320451)) (leaf 4424149)))) :=
  ⟨⟨⟨⟨(monoC true 30 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,(monoC true 20 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 1153833264669796396540917596242)) (.fork (leaf 841863304062539150880236142612) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 139105066262651) (leaf 138004481400955)) (leaf 56171187))) (.fork (.fork (.fork (leaf 26) (leaf 139100905971885)) (leaf 55073325)) (.fork (.fork (leaf 43219853397) (leaf 1247920940039705221736103870584)) (leaf 48453926946)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(monoC true 13 6 (by decide))⟩,⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53286355050) (leaf 1084509830362490931464203714614)) (.fork (leaf 103915996946589) (leaf 4440525))) (.fork (.fork (leaf 54225993848) (leaf 56335047)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 50064736314) (leaf 124805644050563)) (leaf 136903762043033)) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 125909316690019)) (leaf 4456887)))) :=
  ⟨⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 250) (leaf 4456857)) (.fork (leaf 137997233135739) (leaf 4407707))) (.fork (.fork (leaf 54628696190) (leaf 57105189)) (leaf 140204578660475))) (.fork (.fork (.fork (leaf 1105924) (leaf 679)) (leaf 58384761)) (.fork (.fork (leaf 134705544077493) (leaf 141304358969585)) (leaf 4440451)))) :=
  ⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 66526963769431)) (.fork (leaf 1010224360840220446634527490072) (leaf 653))) (.fork (.fork (leaf 47245819920) (leaf 54860307)) (leaf 56548065))) (.fork (.fork (.fork (leaf 53221707) (leaf 4555189)) (leaf 53975463)) (.fork (.fork (leaf 140204444672183) (leaf 1143928535577249675705230868558)) (leaf 4563499)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩,(monoC true 21 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 3 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54696447) (leaf 4555191)) (.fork (leaf 69827109511271) (leaf 57629541))) (.fork (.fork (leaf 38118957065) (leaf 133605897822307)) (leaf 55433817))) (.fork (.fork (.fork (leaf 53762445) (leaf 467805692693)) (leaf 58203051)) (.fork (.fork (leaf 68727597867061) (leaf 1158785629216065251710269030484)) (leaf 464584073995)))) :=
  ⟨⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(monoC true 6 3 (by decide)),(incC true 24 49 9 (by decide +kernel))⟩,(monoC true 30 10 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 470893077275) (leaf 4424117)) (.fork (leaf 53778831) (leaf 124807791796355))) (.fork (.fork (leaf 49259331630) (leaf 56892171)) (leaf 55827081))) (.fork (.fork (.fork (leaf 452637237995) (leaf 124806583574659)) (leaf 69825498701911)) (.fork (.fork (leaf 40134926016521) (leaf 55614063)) (leaf 4489723)))) :=
  ⟨⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58022805) (leaf 4440501)) (.fork (leaf 1198399711211152762293703704676) (leaf 53332287348809))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 55237185)) (leaf 85218258280467))) (.fork (.fork (.fork (leaf 46440415236) (leaf 4506025)) (leaf 54712833)) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 68727060930605)) (leaf 4505987)))) :=
  ⟨⟨⟨⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 11 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 119311307448473)) (.fork (leaf 88521357598865) (leaf 43756789853))) (.fork (.fork (leaf 35737416605713) (leaf 452503003883)) (leaf 57088803))) (.fork (.fork (.fork (leaf 53582199) (leaf 4538837)) (leaf 440690401997)) (.fork (.fork (leaf 136903762026649) (leaf 57731273482311)) (leaf 4424093)))) :=
  ⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57465681) (leaf 4538839)) (.fork (leaf 117110136316053) (leaf 58006419))) (.fork (.fork (leaf 5021876) (leaf 140204578791547)) (leaf 55810695))) (.fork (.fork (.fork (leaf 442032743119) (leaf 466194883345)) (leaf 58383297)) (.fork (.fork (leaf 645) (leaf 4407759)) (leaf 72020360585219)))) :=
  ⟨⟨⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(monoC true 17 7 (by decide))⟩⟩,⟨⟨⟨(incC true 7 14 4 (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 129207851573347) (leaf 118209782161559)) (.fork (leaf 172) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 35737953542185) (leaf 55974555)) (leaf 57269049))) (.fork (.fork (.fork (leaf 48051224604) (leaf 54139323)) (leaf 70927023611969)) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 1163737993836125587323841855574)) (leaf 4424185)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 140204444672215)) (.fork (leaf 124801482793059) (leaf 139104127393965))) (.fork (.fork (leaf 139104664461493) (leaf 129207986053219)) (leaf 56531679))) (.fork (.fork (.fork (leaf 85214097530899) (leaf 119311441666201)) (leaf 58384725)) (.fork (.fork (leaf 121510330736797) (leaf 141304358985951)) (leaf 443643552467)))) :=
  ⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 98) (leaf 53332287348821)) (.fork (leaf 931005867666333557036501762136) (leaf 56630687948871))) (.fork (.fork (leaf 88521223381137) (leaf 54499815)) (leaf 56908557))) (.fork (.fork (.fork (leaf 432904823479) (leaf 139104933028021)) (leaf 445254361817)) (.fork (.fork (leaf 649) (leaf 62129856716879)) (leaf 4497955)))) :=
  ⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 23 8 (by decide))⟩⟩,⟨⟨⟨(incC true 1 2 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54876693) (leaf 454113813233)) (.fork (leaf 45636067449) (leaf 57252663))) (.fork (.fork (leaf 593) (leaf 138005018534011)) (leaf 130307497500845))) (.fork (.fork (.fork (leaf 5014111) (leaf 647)) (leaf 55450203)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 472369652513)) (leaf 48934106603593)))) :=
  ⟨⟨⟨⟨(monoC true 12 5 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 15 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 473980461859) (leaf 1079557465668652625655670014100)) (.fork (leaf 53598585) (leaf 124808194449539))) (.fork (.fork (leaf 136904835899561) (leaf 125909316427875)) (leaf 457335431929))) (.fork (.fork (.fork (leaf 442166977231) (leaf 463107498759)) (.fork (leaf 846815668756404478836625522710) (leaf 56695539))) (.fork (.fork (leaf 51004375112) (leaf 72022508068867)) (leaf 4522451)))) :=
  ⟨⟨⟨⟨(incC true 28 56 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 476933612333) (leaf 4440565)) (.fork (leaf 51944013910) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 46173003905) (leaf 55253571)) (leaf 52212482138))) (.fork (.fork (.fork (leaf 46574649350) (leaf 45501833335)) (leaf 448207512287)) (.fork (.fork (leaf 2) (leaf 62126769446957)) (leaf 4538755)))) :=
  ⟨⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,(incC true 11 22 6 (by decide +kernel))⟩,⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58399683) (leaf 56630687899719)) (.fork (leaf 99517816021045) (leaf 53332555767885))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 55417431)) (leaf 52615184480))) (.fork (.fork (.fork (leaf 120407060602907) (leaf 1158785629363652716749034520660)) (leaf 100615985504407)) (.fork (.fork (leaf 51809779796) (leaf 124807926014083)) (leaf 4424105)))) :=
  ⟨⟨⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57645927) (leaf 122606352326811)) (.fork (leaf 66528305913909) (leaf 58186665))) (.fork (.fork (leaf 101717107974297) (leaf 138004481663099)) (leaf 55990941))) (.fork (.fork (.fork (leaf 87421711769627) (leaf 139105066770555)) (leaf 478410187567)) (.fork (.fork (leaf 80814775779332) (leaf 4456953)) (leaf 127008827564131)))) :=
  ⟨⟨⟨⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 133605898084451) (leaf 41743278143)) (.fork (leaf 112711552966797) (leaf 4456905))) (.fork (.fork (leaf 69823350956079) (leaf 56154801)) (leaf 56187573))) (.fork (.fork (.fork (leaf 48185458718) (leaf 140204578398331)) (leaf 14844950634499)) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 4407767)) (leaf 4424189)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(monoC true 19 8 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 122) (leaf 1163737994057491022557568221270)) (.fork (leaf 665) (leaf 4473301))) (.fork (.fork (leaf 139103053652125) (leaf 57285435)) (leaf 139105067032699))) (.fork (.fork (.fork (leaf 133) (leaf 66527500755017)) (leaf 58384727)) (.fork (.fork (leaf 119311441764505) (leaf 141304358969537)) (leaf 4407683)))) :=
  ⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 226) (leaf 1084509830141125496230477217846)) (.fork (leaf 1010224360840251973481320742936) (leaf 4456919))) (.fork (.fork (leaf 50467438656) (leaf 54680061)) (leaf 466329117457))) (.fork (.fork (.fork (leaf 434515632827) (leaf 139103053717709)) (leaf 443777786579)) (.fork (.fork (leaf 136905641205941) (leaf 42951385169)) (leaf 4530727)))) :=
  ⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54335955) (leaf 445120127705)) (.fork (leaf 70927023808609) (leaf 470624609051))) (.fork (.fork (leaf 689) (leaf 138005018271867)) (leaf 125906229502117))) (.fork (.fork (.fork (leaf 5014110) (leaf 52883652708)) (leaf 454248047345)) (.fork (.fork (leaf 68723570810925) (leaf 58384753)) (leaf 56711925)))) :=
  ⟨⟨⟨⟨(monoC true 9 5 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(monoC true 22 7 (by decide))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53823291506) (leaf 4407735)) (.fork (leaf 99516339658901) (leaf 641))) (.fork (.fork (leaf 48856629288) (leaf 56515293)) (leaf 56007327))) (.fork (.fork (.fork (leaf 440556167885) (leaf 124805778268291)) (leaf 69826975162455)) (.fork (.fork (leaf 136904835899593) (leaf 107213323526147)) (leaf 4489627)))) :=
  ⟨⟨⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 18 8 (by decide))⟩⟩,⟨⟨⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 473846227747) (leaf 4440477)) (.fork (leaf 140200551833759) (leaf 4489677))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 56924943)) (leaf 56728311))) (.fork (.fork (.fork (leaf 9328181252) (leaf 4522393)) (leaf 54893079)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 53689057392)) (leaf 4473219)))) :=
  ⟨⟨⟨⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 22 8 (by decide))⟩⟩,⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 12 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 931005867666333557036501631032)) (.fork (leaf 106113677910169) (leaf 66528037642343))) (.fork (.fork (leaf 35738221977645) (leaf 55040553)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 53401953) (leaf 4407763)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 43488321625) (leaf 51407077454)) (leaf 4424089)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 4 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4440531)) (.fork (leaf 1010214688548219814063071363096) (leaf 473711993635))) (.fork (.fork (leaf 5021748) (leaf 133606032564323)) (leaf 455724622579))) (.fork (.fork (.fork (leaf 53959077) (leaf 467671458581)) (leaf 452771472107)) (.fork (.fork (leaf 70926889590881) (leaf 4440533)) (leaf 130)))) :=
  ⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 4 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58039191) (leaf 623)) (.fork (leaf 70926889394241) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 66524816023605) (leaf 55794309)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 120409073868827) (leaf 4440475)) (leaf 1084492905179650891422031331382)) (.fork (.fork (leaf 68727329169461) (leaf 140204310192311)) (leaf 4424165)))) :=
  ⟨⟨⟨⟨(monoC true 29 11 (by decide)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 133606435217507) (leaf 66526963769429)) (.fork (leaf 42145980485) (leaf 136905372803273))) (.fork (.fork (leaf 140204713140347) (leaf 129207851311203)) (leaf 56351433))) (.fork (.fork (.fork (leaf 154) (leaf 43354087511)) (leaf 58384705)) (.fork (.fork (leaf 125908377247941) (leaf 141304358985967)) (leaf 955748349207967563039883952259)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(endC h 31 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54494462076) (leaf 1238016210762704572061983604852)) (.fork (leaf 66528440279127) (leaf 114912858317001))) (.fork (.fork (leaf 106113677893785) (leaf 54319569)) (leaf 464852542219))) (.fork (.fork (.fork (leaf 52642485) (leaf 139104664330421)) (leaf 54352341)) (.fork (.fork (leaf 45631544647683) (leaf 911196409186092210184164016176)) (leaf 4465183)))) :=
  ⟨⟨⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 0 1 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,(monoC true 9 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54155709) (leaf 457201197817)) (.fork (leaf 681) (leaf 467537224469))) (.fork (.fork (leaf 569) (leaf 140204578857083)) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 102815008776219)) (leaf 475457037097)) (.fork (.fork (leaf 436126442177) (leaf 55630449)) (leaf 136905641074869)))) :=
  ⟨⟨⟨⟨(monoC true 8 5 (by decide)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨⟨(incC true 3 7 4 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57662313) (leaf 136904835670185)) (.fork (leaf 53418339) (leaf 460154348287))) (.fork (.fork (leaf 100617059377319) (leaf 102814874558491)) (leaf 455858856691))) (.fork (.fork (.fork (leaf 55056939) (leaf 461630923525)) (.fork (leaf 629) (leaf 56875785))) (.fork (.fork (leaf 44) (leaf 50601672770)) (leaf 4555235)))) (.fork (.fork (.fork (.fork (leaf 139105067163771) (leaf 134702322065461)) (.fork (leaf 44562194537) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 39729766433) (leaf 478275953455)) (leaf 464718308107))) (.fork (.fork (.fork (leaf 46843117578) (leaf 66527500754985)) (leaf 54532587)) (.fork (.fork (leaf 14844816416771) (leaf 911196409186092209084383756336)) (leaf 4432411))))) (.fork (.fork (.fork (.fork (.fork (leaf 58219437) (leaf 846815668756377456688769843222)) (.fork (leaf 1084509830362490931464203583542) (leaf 132505178579145))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 455590388467)) (leaf 56367819))) (.fork (.fork (.fork (leaf 120407194820635) (leaf 136905775308983)) (leaf 105014166282395)) (.fork (.fork (leaf 68725987057749) (leaf 124808731320451)) (leaf 4424149)))) (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 1153833264669796396540917596242)) (.fork (leaf 841863304062539150880236142612) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 139105066262651) (leaf 138004481400955)) (leaf 56171187))) (.fork (.fork (.fork (leaf 26) (leaf 139100905971885)) (leaf 55073325)) (.fork (.fork (leaf 43219853397) (leaf 1247920940039705221736103870584)) (leaf 48453926946)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53286355050) (leaf 1084509830362490931464203714614)) (.fork (leaf 103915996946589) (leaf 4440525))) (.fork (.fork (leaf 54225993848) (leaf 56335047)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 50064736314) (leaf 124805644050563)) (leaf 136903762043033)) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 125909316690019)) (leaf 4456887)))) (.fork (.fork (.fork (.fork (leaf 250) (leaf 4456857)) (.fork (leaf 137997233135739) (leaf 4407707))) (.fork (.fork (leaf 54628696190) (leaf 57105189)) (leaf 140204578660475))) (.fork (.fork (.fork (leaf 1105924) (leaf 679)) (leaf 58384761)) (.fork (.fork (leaf 134705544077493) (leaf 141304358969585)) (leaf 4440451))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 66526963769431)) (.fork (leaf 1010224360840220446634527490072) (leaf 653))) (.fork (.fork (leaf 47245819920) (leaf 54860307)) (leaf 56548065))) (.fork (.fork (.fork (leaf 53221707) (leaf 4555189)) (leaf 53975463)) (.fork (.fork (leaf 140204444672183) (leaf 1143928535577249675705230868558)) (leaf 4563499)))) (.fork (.fork (.fork (.fork (leaf 54696447) (leaf 4555191)) (.fork (leaf 69827109511271) (leaf 57629541))) (.fork (.fork (leaf 38118957065) (leaf 133605897822307)) (leaf 55433817))) (.fork (.fork (.fork (leaf 53762445) (leaf 467805692693)) (leaf 58203051)) (.fork (.fork (leaf 68727597867061) (leaf 1158785629216065251710269030484)) (leaf 464584073995))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470893077275) (leaf 4424117)) (.fork (leaf 53778831) (leaf 124807791796355))) (.fork (.fork (leaf 49259331630) (leaf 56892171)) (leaf 55827081))) (.fork (.fork (.fork (leaf 452637237995) (leaf 124806583574659)) (leaf 69825498701911)) (.fork (.fork (leaf 40134926016521) (leaf 55614063)) (leaf 4489723)))) (.fork (.fork (.fork (.fork (leaf 58022805) (leaf 4440501)) (.fork (leaf 1198399711211152762293703704676) (leaf 53332287348809))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 55237185)) (leaf 85218258280467))) (.fork (.fork (.fork (leaf 46440415236) (leaf 4506025)) (leaf 54712833)) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 68727060930605)) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 119311307448473)) (.fork (leaf 88521357598865) (leaf 43756789853))) (.fork (.fork (leaf 35737416605713) (leaf 452503003883)) (leaf 57088803))) (.fork (.fork (.fork (leaf 53582199) (leaf 4538837)) (leaf 440690401997)) (.fork (.fork (leaf 136903762026649) (leaf 57731273482311)) (leaf 4424093)))) (.fork (.fork (.fork (.fork (leaf 57465681) (leaf 4538839)) (.fork (leaf 117110136316053) (leaf 58006419))) (.fork (.fork (leaf 5021876) (leaf 140204578791547)) (leaf 55810695))) (.fork (.fork (.fork (leaf 442032743119) (leaf 466194883345)) (leaf 58383297)) (.fork (.fork (leaf 645) (leaf 4407759)) (leaf 72020360585219)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129207851573347) (leaf 118209782161559)) (.fork (leaf 172) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 35737953542185) (leaf 55974555)) (leaf 57269049))) (.fork (.fork (.fork (leaf 48051224604) (leaf 54139323)) (leaf 70927023611969)) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 1163737993836125587323841855574)) (leaf 4424185)))) (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 140204444672215)) (.fork (leaf 124801482793059) (leaf 139104127393965))) (.fork (.fork (leaf 139104664461493) (leaf 129207986053219)) (leaf 56531679))) (.fork (.fork (.fork (leaf 85214097530899) (leaf 119311441666201)) (leaf 58384725)) (.fork (.fork (leaf 121510330736797) (leaf 141304358985951)) (leaf 443643552467))))) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 53332287348821)) (.fork (leaf 931005867666333557036501762136) (leaf 56630687948871))) (.fork (.fork (leaf 88521223381137) (leaf 54499815)) (leaf 56908557))) (.fork (.fork (.fork (leaf 432904823479) (leaf 139104933028021)) (leaf 445254361817)) (.fork (.fork (leaf 649) (leaf 62129856716879)) (leaf 4497955)))) (.fork (.fork (.fork (.fork (leaf 54876693) (leaf 454113813233)) (.fork (leaf 45636067449) (leaf 57252663))) (.fork (.fork (leaf 593) (leaf 138005018534011)) (leaf 130307497500845))) (.fork (.fork (.fork (leaf 5014111) (leaf 647)) (leaf 55450203)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 472369652513)) (leaf 48934106603593)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 473980461859) (leaf 1079557465668652625655670014100)) (.fork (leaf 53598585) (leaf 124808194449539))) (.fork (.fork (leaf 136904835899561) (leaf 125909316427875)) (leaf 457335431929))) (.fork (.fork (.fork (leaf 442166977231) (leaf 463107498759)) (.fork (leaf 846815668756404478836625522710) (leaf 56695539))) (.fork (.fork (leaf 51004375112) (leaf 72022508068867)) (leaf 4522451)))) (.fork (.fork (.fork (.fork (leaf 476933612333) (leaf 4440565)) (.fork (leaf 51944013910) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 46173003905) (leaf 55253571)) (leaf 52212482138))) (.fork (.fork (.fork (leaf 46574649350) (leaf 45501833335)) (leaf 448207512287)) (.fork (.fork (leaf 2) (leaf 62126769446957)) (leaf 4538755))))) (.fork (.fork (.fork (.fork (.fork (leaf 58399683) (leaf 56630687899719)) (.fork (leaf 99517816021045) (leaf 53332555767885))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 55417431)) (leaf 52615184480))) (.fork (.fork (.fork (leaf 120407060602907) (leaf 1158785629363652716749034520660)) (leaf 100615985504407)) (.fork (.fork (leaf 51809779796) (leaf 124807926014083)) (leaf 4424105)))) (.fork (.fork (.fork (.fork (leaf 57645927) (leaf 122606352326811)) (.fork (leaf 66528305913909) (leaf 58186665))) (.fork (.fork (leaf 101717107974297) (leaf 138004481663099)) (leaf 55990941))) (.fork (.fork (.fork (leaf 87421711769627) (leaf 139105066770555)) (leaf 478410187567)) (.fork (.fork (leaf 80814775779332) (leaf 4456953)) (leaf 127008827564131)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133605898084451) (leaf 41743278143)) (.fork (leaf 112711552966797) (leaf 4456905))) (.fork (.fork (leaf 69823350956079) (leaf 56154801)) (leaf 56187573))) (.fork (.fork (.fork (leaf 48185458718) (leaf 140204578398331)) (leaf 14844950634499)) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 4407767)) (leaf 4424189)))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 1163737994057491022557568221270)) (.fork (leaf 665) (leaf 4473301))) (.fork (.fork (leaf 139103053652125) (leaf 57285435)) (leaf 139105067032699))) (.fork (.fork (.fork (leaf 133) (leaf 66527500755017)) (leaf 58384727)) (.fork (.fork (leaf 119311441764505) (leaf 141304358969537)) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 1084509830141125496230477217846)) (.fork (leaf 1010224360840251973481320742936) (leaf 4456919))) (.fork (.fork (leaf 50467438656) (leaf 54680061)) (leaf 466329117457))) (.fork (.fork (.fork (leaf 434515632827) (leaf 139103053717709)) (leaf 443777786579)) (.fork (.fork (leaf 136905641205941) (leaf 42951385169)) (leaf 4530727)))) (.fork (.fork (.fork (.fork (leaf 54335955) (leaf 445120127705)) (.fork (leaf 70927023808609) (leaf 470624609051))) (.fork (.fork (leaf 689) (leaf 138005018271867)) (leaf 125906229502117))) (.fork (.fork (.fork (leaf 5014110) (leaf 52883652708)) (leaf 454248047345)) (.fork (.fork (leaf 68723570810925) (leaf 58384753)) (leaf 56711925))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53823291506) (leaf 4407735)) (.fork (leaf 99516339658901) (leaf 641))) (.fork (.fork (leaf 48856629288) (leaf 56515293)) (leaf 56007327))) (.fork (.fork (.fork (leaf 440556167885) (leaf 124805778268291)) (leaf 69826975162455)) (.fork (.fork (leaf 136904835899593) (leaf 107213323526147)) (leaf 4489627)))) (.fork (.fork (.fork (.fork (leaf 473846227747) (leaf 4440477)) (.fork (leaf 140200551833759) (leaf 4489677))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 56924943)) (leaf 56728311))) (.fork (.fork (.fork (leaf 9328181252) (leaf 4522393)) (leaf 54893079)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 53689057392)) (leaf 4473219))))) (.fork (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 931005867666333557036501631032)) (.fork (leaf 106113677910169) (leaf 66528037642343))) (.fork (.fork (leaf 35738221977645) (leaf 55040553)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 53401953) (leaf 4407763)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 43488321625) (leaf 51407077454)) (leaf 4424089)))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4440531)) (.fork (leaf 1010214688548219814063071363096) (leaf 473711993635))) (.fork (.fork (leaf 5021748) (leaf 133606032564323)) (leaf 455724622579))) (.fork (.fork (.fork (leaf 53959077) (leaf 467671458581)) (leaf 452771472107)) (.fork (.fork (leaf 70926889590881) (leaf 4440533)) (leaf 130)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58039191) (leaf 623)) (.fork (leaf 70926889394241) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 66524816023605) (leaf 55794309)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 120409073868827) (leaf 4440475)) (leaf 1084492905179650891422031331382)) (.fork (.fork (leaf 68727329169461) (leaf 140204310192311)) (leaf 4424165)))) (.fork (.fork (.fork (.fork (leaf 133606435217507) (leaf 66526963769429)) (.fork (leaf 42145980485) (leaf 136905372803273))) (.fork (.fork (leaf 140204713140347) (leaf 129207851311203)) (leaf 56351433))) (.fork (.fork (.fork (leaf 154) (leaf 43354087511)) (leaf 58384705)) (.fork (.fork (leaf 125908377247941) (leaf 141304358985967)) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (.fork (.fork (leaf 54494462076) (leaf 1238016210762704572061983604852)) (.fork (leaf 66528440279127) (leaf 114912858317001))) (.fork (.fork (leaf 106113677893785) (leaf 54319569)) (leaf 464852542219))) (.fork (.fork (.fork (leaf 52642485) (leaf 139104664330421)) (leaf 54352341)) (.fork (.fork (leaf 45631544647683) (leaf 911196409186092210184164016176)) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 54155709) (leaf 457201197817)) (.fork (leaf 681) (leaf 467537224469))) (.fork (.fork (leaf 569) (leaf 140204578857083)) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 102815008776219)) (leaf 475457037097)) (.fork (.fork (leaf 436126442177) (leaf 55630449)) (leaf 136905641074869)))))))))
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨bLLLLL h ori sub fit,bLLLLR h ori sub fit⟩,⟨bLLLRL h ori sub fit,bLLLRR h ori sub fit⟩⟩,⟨⟨bLLRLL h ori sub fit,bLLRLR h ori sub fit⟩,⟨bLLRRL h ori sub fit,bLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRLLL h ori sub fit,bLRLLR h ori sub fit⟩,⟨bLRLRL h ori sub fit,bLRLRR h ori sub fit⟩⟩,⟨⟨bLRRLL h ori sub fit,bLRRLR h ori sub fit⟩,⟨bLRRRL h ori sub fit,bLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLLLL h ori sub fit,bRLLLR h ori sub fit⟩,⟨bRLLRL h ori sub fit,bRLLRR h ori sub fit⟩⟩,⟨⟨bRLRLL h ori sub fit,bRLRLR h ori sub fit⟩,⟨bRLRRL h ori sub fit,bRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRLLL h ori sub fit,bRRLLR h ori sub fit⟩,⟨bRRLRL h ori sub fit,bRRLRR h ori sub fit⟩⟩,⟨⟨bRRRLL h ori sub fit,bRRRLR h ori sub fit⟩,⟨bRRRRL h ori sub fit,bRRRRR h ori sub fit⟩⟩⟩⟩⟩
def a0 : List Nat := [15377821974364591,15377802915447252,547140450409178414441164419906011633,7961989875542820998430720518,20054535,7645928748693107513850354827947,61016460552965504444615685473862356,440796417381564104955284788877038056150786024581581590831729220229680366673150192779728978251821483444675021924824060693605682224847535634120721546709532549076979721539508372385]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 418 (Replay.Compact.unpack 512 418 24775709701632557949584718507352484463474202664558788601426906316517775988211280590131254742134510084306504924882110519382224329259995562511291044966285083702028211334671210661745326749073151623732887809163269208371031520500912191709993994696216222458860939087494075176502304667400185142811204636824086533554582536087263351648187022821664423010231808560236411323044713643724194787844681237058151764248015427591255368236509246675887250041607749344721457094010713775648895611689294294181524409770110470240816207237397001916814491447399907967362400692554095842957229017958417559284279461721289922956289993764386071042767638972812517114353468504475800107982072776885328068829338552887858345330659806518166285691154607902284830361885498415834426946326976525237219251318675651961730159171055152215467142515649778041805828139432389334355338244431278790545838377424070863126368558652592638178578705325097169821817761350306299667670584535730534610205617627786238773938058342910334791157399471118889519719510311287437421810601459715578369061761634537929829011357854166383433270949944301089954999286582157926890133261124250558057340898395783130648873429599061071380604330260351978933632048528165783817838985939604716753691027737264901879209695018198709721308438164545186475209758121340569987176412287510816408891134261491243075757866186584325211499204490989073576646358682069031544793259111789915649396383918403714885297802240950141172994203121990725916877574679010411505486860250904489063875790415058045954976537767983771378499911558378613189896758164642449697360694266291551583714634191512192246241189463945043795920736862761844984491122660804863778898136439355700871442523690308100378757202986375622342016324839404136270299628610311016027565716007932989147193422011820861076442674764712118790508104336732841390738607556157517308321526208376400247864694270863583841251979201009410402963527503035206244536335988965009866807758808143143107755117675595136097415830936007311548470888057098497651253302100777945626754917249778882304694011494971539920308502176030135493318042417605519908084583014251271924680171622712284296368037896480982986386903176336110435745367940838689040796770615482181207389121316434521858503623823135459624549470522258316320927893611328488574789063557677260384402192835149544292712644591689395086006701211983303455374563628186738206469679688404161162887573697032984627455711920553288377239444742043416393318170371665161262912940419969722297734747020092042354247633498660906272086069827571920702397674082249079023793539885114392598358811186625253655001046511131490585368310316453468698506835788490666925100235259794154414686411795740057682151937423572974371536223262354900089525042847681618653609986)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [231916310008906813734375975162703948809990512522753632704809001010720228955080171527869673139995597,4601017814264244167025890866113420592090,295257856498082645477301399293707124768873009218670,21184129453204881385605620476360537579642828809426545994185741595728388928028811687025563131425658702458364180158926451441274325179843535049983164,62797727395581925578178721632322863,1411821466674015648791220439672399687534041422703025011371731600988393212322733949393202586218438485730037279357799397085220431224838619140060719242937761]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 930 (Replay.Compact.unpack 512 930 7519301684557776435963707819916021361720669798477222565751792501354802166148145337290309265694317360510320876569751865694747650159521615212088987000430303803919612495422054857249290122814422485381556700252652826958764603414464904020433847641856337023648193853133932378021963192823859695034296316181791285796507815355085941492062317761392849826508325129279736304821275224805454728883938619353186797899126907911464653469831287269200235292814970479214529572911934202284302846350914554833189311389638201348621408471172846626121941404502683390250754929972806819039479800346829199350749320148329325079550810473583167592768170734544470133634625341526984107512811624203486322533509088409396259750344333863078889604297051345769186555515372683018223369084884495622895816250213478694610368927781018187435826619625777858696392104828458298499492934899708458805335476562270825539801954133913474249046960618388809228754444690116858855617472733681244636396222006459471745412668617463912647104018528090037511084890219150373672082250516117843674101831133905050658571736232782058945573515597376438456029312271468432152130144724122497647294531210264139894572072213723390135493392242180498827360980319265247260143367562122402646056370816083105643428389284710331004755893227013578110899366558172959109202910988177410824087774001292493094941423623557750837517453857777347858428528941964601347936209665920154254019960688892863335467718461408297644033700993210405977486531134192285035980385245592712735905240297444364121353276729615816901209585002216762017999321381710805582063447099756235953071729186874052070128524388200981961625723690918280247479910143609290308425746582199350000230069504198001057644090088558309301390691286109566198240164128400205284971684700202191722856192348675151683450849754743205584085259974495059403964923697301278076758025163096672343993120703887640393988674587258202260735625017374993869849255076488274456441090225871163490986237526527023943320553036689403327179484209320433122514235286188747393213623538598313499754189538729033580135501144436922501999156703977543458542062276051201459686135933476534057074163073553771937782032049068348546781390629188791235733252133956491191983866131458862640672458461579378099573797830111519850224507128349454233822923650497461238273012133193722884539790791516915836075820987445864122194219641659453327780238723739052087434699750943944401655779417682799217725642220979563587862612767694702002175658575130880170032820254749848477756988338171351453854817689079079361369659669312951551955893564443669043559904720992200928667828129996607083332552662653256403959832411083947599648628173579185094805111711296485209287453908240670145522939775048714889828130882480)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [44999292405364776886342797652701415991305522396629678032029412,431217559300026592276455260628966576115619788333757918254450402640781618107985053222676,28162144964404396992843949471708633552624013280001881731346917073958864678,522604326586917685415945674015118991641564547961683603534983202320011016022559458437456117394000006217022692946514732622962329505]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 1442 (Replay.Compact.unpack 512 1442 133768339278098151350812227024371900776495513655107485886959812129210668438824987821203147817443222989197004507559306371272904861903279637082694400955247293927167893796106988416253341607704124786755851290244659998332046782403047241447073887450502408038735513492585376159333341611275147044073025431848422885341610682103606750339074774300771367808320303996075856812228658316398722832801740533891997407728625112672890932060107740442110141642319496177773101054481298962015097509920826124234014212140617274648496831302528862340095165399187711648983315374386667530987409329741325354824326515428007593124140461193466624930851964689577943617727018239738152240111176790120762390063293664201086734508653469456033749471289042297041627145506551728044377614285791211392614181568458490444404124580996817405626974867803635440268318758505154046465400570824483906259633231842308347830953725467716940433830681814554793362744335949973414695673177463434634850147802376044331925478627153650361847636425690387311158418134224110093584159672551613268069520909023050761861032565288198605908410534429925892692405002400148252517886863971177467213476743107767297885890382465531539502149951252535665936978740800421814523356054687386960987502884122657988879567163793385243535752393237579893140378476026642635423259989863108266934252803218960304999616999016043121822177779716114092824450746111514797145990584885928611886115153003387132705175281129634469364155486020098061976436864113213547546972480325229120389767690797034099648725470719240281115025602489341202359255985080625045026693514572798403378055490872479935097945743718279525047203384858267014726581213089924277410917309168737041508310666541994714076196968110589487290227140632921333699630820093988813045663131586953736883099242103309810933878834777734971323286434441176284027470446377593863128266785674734202710029843352431280908173480704266479196367330386419243745237730738049163192086456410564817594049802071430638814526223067634257504198920116790367561676377894970379562198565228181403315619377233325374853352214786088494707603112022713019557404699683434059482968305978001793856033407652151540765996556531412869775311247885898496407449940958744006951939427363552095670414200923629677514410067231635619582083310684567839884656873896330273913167479153175259579516976076007747516729964279029147449354446674521573731806576449322666441896664623317675776308260440033330052741628511196993779644071647192504101931837805859877477259017249620722429657618138685535077027247315223070811930806243418281778316142736969069213807700203052618613208396252689142347316926203027727056135232623997102549526148445407545785400303183781246739539588120839312)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [383949020811278310742345538490198561240569530261049236342446379956019564815859875166947243,1354654264388010983569045424789537802652325206293107830945875960,51025775982905122535628677377769641356188027586817143307635018,39409977586973617812136335938784122769794554220511853968505721018763908214250118127948557100295007107446683678897771502237727311661473]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 1954 (Replay.Compact.unpack 512 1954 1857963989593551384573285157247507418201997059209097148923582652972937607015590615925294112785076749622098485667496084491356642502859470025556750442576128114126313221199787343858670092622143040480828586774878428503783306317931946607362626259992532707992993820688189586022655920500088493970781499666693596923399040401267028187339004973713901582310877858903876186327470794056940823455651632559321252513153522922185322598986072224313461650437623830821322042248041734369670429499863210366941264708479372968431595910933989929604928848787875838214433162990038532836731328573640551518149452654163579985700790178451344971746817103957548430001722785269313088526131015907867392301607944639324914965571389885412959130879037264862307951398296563765731765068096243780062840130506424577849716390197453585433699385181154299021250258808197518214496418435051979141094307245518364311370247250818459743120961506782868959559494870935354032969402929333088775398800188290747353042809294455736270842120187866937266703695208771324656548193418836665993234006215479592324162808872627089634654107503936024619999703864234901373842623880791250540467279079326918052613540069899491617512875605819047579713184835925940359935753152276973542904520199993850307164017337552833562088638805189702844299527243403657874484293912799145990180606474518562999214474452382029921808709067045377434788631153795253651248688930925777641283406389686007342981402855025961355604403493869256824779394400810568026828349379522385789200150859717563317144556729452267259971116022897995304379570560168549155293393128892629085339373591641437121039653154968806828456279508825012681423904896266291740416461413840730605165695344555616019558262093104258449293023478183254544354951040524211439382079531919322423272264511174158138810882230828945423967153290099511222617615329472263158233860515720037057322540159413535916103296216765731162416340724826824964529787989082398302344708567932346482616910665458431775840652857922626894024501414772010293608537113581158411127035781667297241291903392022717869508798698072170613736011683463272452430763226287204586752277388260681303151682586669230152711673451303494185688428733868971561672679178956735015916983172983738887115630919674247955928397029740340776258890601850347914397614761126793749302166881702504504640065030152790685062371246603297995101308075954241958404337790993833840743264629470146528718882169567281575201227510343331174487995863731576432311510422214895230733140150473559570436246067205101447837514114608770382071528071734926516960492977301270440143340776756676556963848542406611775254470564839383301873217091080912274425979020913835098262974856322122027251923653830511821800)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5493077682181287171380945937728726108082534213470786816506]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 89 s4 2466 (Replay.Compact.unpack 89 2466 6105841572494373782298824040723607882362043924138234977719739283807317544433098466413346780099615935957207493588699649081122801139601776901839998907305044048783560719886729878533907721706455800190394009176274902768351576573578813542459967813045856150905931199080623948967564822920279534159531051285350574929910782409198568048814459347989956485169300051503600316701273584089934854516796607461815163751442232593061328178277387150680155604790348172279850598761)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
set_option maxHeartbeats 2000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 26959998089180316046694177522215100056247298696087060861292248565328 := by
  have h := step4 (step3 (step2 (step1 (step0 (init c))))) 2554
  rw [show get s5 2554 = 26959998089180316046694177522215100056247298696087060861292248565328 by decide +kernel] at h
  exact h
end Reuse27TopC
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27TopC {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27TopC (f : Nat → Bool) (h : Replay.Sat f 26959998089180316046694177522215100056247298696087060861292248565328)
    (b2 : f 2 = false)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b5 : f 5 = false)
    (b9 : f 9 = true)
    (b12 : f 12 = false)
    (b15 : f 15 = false)
    (b27 : f 27 = false)
    (b29 : f 29 = false)
    (b51 : f 51 = true)
    (b76 : f 76 = true)
    (b91 : f 91 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 26959998089180316046694177522215100056247298696087060861292248565328 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (26959998089180316046694177522215100056247298696087060861292248565328 : Nat).testBit z.val → z.val=4 ∨ z.val=6 ∨ z.val=9 ∨ z.val=10 ∨ z.val=19 ∨ z.val=24 ∨ z.val=30 ∨ z.val=54 ∨ z.val=58 ∨ z.val=103 ∨ z.val=153 ∨ z.val=183 ∨ z.val=205 ∨ z.val=224 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b5,b9,b12,b15,b27,b29,b51,b76,b91,b102,b112] at ok
set_option maxHeartbeats 2000000 in
theorem U60WholeTop.caseTopC : U60WholeTop.H3 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  have incl : [0,60,12,48,21] ⊆ d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> decide
  have hp : Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      (incl ((show CertV.ports ⊆ [0,60,12,48,21] by decide) hx))⟩
  have fit : Fit [0,60,12,48,21] [(22,25),(25,37)] d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨(22,25),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(25,37),by decide,fun _ => Iff.rfl⟩
  have result := Reuse27TopC.last (plus l z d) (Reuse27TopC.link hp orient incl fit)
  have b2 : plus l z d 2 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b3 : plus l z d 3 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j2.mp (eq.mp a))
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b5 : plus l z d 5 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b9 : plus l z d 9 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 8 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b12 : plus l z d 12 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j3.mp (eq.mp a))
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b27 : plus l z d 27 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 27 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 26 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b91 : plus l z d 91 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 91 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 26 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j5.mpr trivial)
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  exact block27TopC (plus l z d) result b2 b3 b4 b5 b9 b12 b15 b27 b29 b51 b76 b91 b102 b112


namespace Q7.VReach.Reuse27TopD
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem b {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (leaf 41206341687) (leaf 615)) :=
  ⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩
def s0 : Store := (.fork (leaf 41206341687) (leaf 615))
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  b h ori sub fit
def a0 : List Nat := [49125490690]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 1 s0 2 (Replay.Compact.unpack 1 2 1)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
set_option maxHeartbeats 2000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 12259964326927110866866776217202473468985941774487781376 := by
  have h := step0 (init c) 2
  rw [show get s1 2 = 12259964326927110866866776217202473468985941774487781376 by decide +kernel] at h
  exact h
end Reuse27TopD
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27TopD {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27TopD (f : Nat → Bool) (h : Replay.Sat f 12259964326927110866866776217202473468985941774487781376)
    (b27 : f 27 = true)
    (b91 : f 91 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 12259964326927110866866776217202473468985941774487781376 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (12259964326927110866866776217202473468985941774487781376 : Nat).testBit z.val → z.val=55 ∨ z.val=183 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl <;> simp [b27,b91] at ok
set_option maxHeartbeats 2000000 in
theorem U60WholeTop.caseTopD : U60WholeTop.H4 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  have incl : [0,60,12,48,21] ⊆ d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> decide
  have hp : Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      (incl ((show CertV.ports ⊆ [0,60,12,48,21] by decide) hx))⟩
  have fit : Fit [0,60,12,48,21] [(22,25),(25,37)] d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨(22,25),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(25,37),by decide,fun _ => Iff.rfl⟩
  have result := Reuse27TopD.last (plus l z d) (Reuse27TopD.link hp orient incl fit)
  have b27 : plus l z d 27 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 27 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 26 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  have b91 : plus l z d 91 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 91 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 26 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
  exact block27TopD (plus l z d) result b27 b91


namespace Q7.VReach.Reuse27ChildA
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 57645927) (leaf 138004481400955)) (leaf 54893079)) (.fork (leaf 436126442177) (leaf 55450203))) (.fork (.fork (.fork (leaf 98) (leaf 133605898084451)) (leaf 2)) (.fork (leaf 48453926946) (leaf 56367819)))) (.fork (.fork (.fork (.fork (leaf 138004481663099) (leaf 478410187567)) (leaf 54499815)) (.fork (leaf 9328181252) (leaf 129207851573347))) (.fork (.fork (leaf 440690401997) (leaf 464718308107)) (.fork (leaf 55417431) (leaf 56924943))))) :=
  ⟨⟨⟨⟨⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(monoC true 12 6 (by decide))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,(monoC true 10 4 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 5 (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(monoC true 23 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 476933612333) (leaf 56154801)) (leaf 55614063)) (.fork (leaf 47245819920) (leaf 57285435))) (.fork (.fork (leaf 473980461859) (leaf 57269049)) (.fork (leaf 50601672770) (leaf 120407194820635)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 140204578791547)) (leaf 53778831)) (.fork (leaf 154) (leaf 455858856691))) (.fork (.fork (leaf 102815008776219) (leaf 56171187)) (.fork (leaf 54172095) (leaf 455724622579))))) :=
  ⟨⟨⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(monoC true 16 6 (by decide))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩,⟨⟨(incC true 28 56 11 (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩,⟨(monoC true 8 6 (by decide)),(incC true 16 32 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 58022805) (leaf 56515293)) (leaf 55253571)) (.fork (leaf 432904823479) (leaf 56908557))) (.fork (.fork (.fork (leaf 122) (leaf 140204578857083)) (leaf 442166977231)) (.fork (leaf 107213323526147) (leaf 56728311)))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 140204578398331)) (leaf 54139323)) (.fork (leaf 133) (leaf 124801482793059))) (.fork (.fork (leaf 48185458718) (leaf 56531679)) (.fork (leaf 452503003883) (leaf 139105067163771))))) :=
  ⟨⟨⟨⟨⟨(monoC true 29 10 (by decide)),(monoC true 21 6 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨(incC true 1 2 2 (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(monoC true 8 4 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 53823291506) (leaf 55794309)) (leaf 54860307)) (.fork (leaf 46574649350) (leaf 470893077275))) (.fork (.fork (leaf 58039191) (leaf 52212482138)) (.fork (leaf 455590388467) (leaf 125909316427875)))) (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 57662313)) (leaf 72020360585219)) (.fork (leaf 443643552467) (leaf 56007327))) (.fork (.fork (leaf 53598585) (leaf 55810695)) (.fork (leaf 54532587) (leaf 464584073995))))) :=
  ⟨⟨⟨⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩,(monoC true 12 4 (by decide))⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 11 (by decide)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(monoC true 17 7 (by decide))⟩,⟨(monoC true 10 6 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 473846227747) (leaf 139105066770555)) (leaf 55073325)) (.fork (leaf 434515632827) (leaf 452771472107))) (.fork (.fork (.fork (leaf 250) (leaf 138005018271867)) (leaf 87421711769627)) (.fork (leaf 54516201) (leaf 56548065)))) (.fork (.fork (.fork (.fork (leaf 138005018534011) (leaf 54628696190)) (leaf 54319569)) (.fork (leaf 1105924) (leaf 125909316690019))) (.fork (.fork (leaf 442301211343) (leaf 56711925)) (.fork (leaf 452637237995) (leaf 57105189))))) :=
  ⟨⟨⟨⟨⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(monoC true 13 6 (by decide))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(monoC true 21 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(monoC true 9 4 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(incC true 14 28 6 (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 53286355050) (leaf 55974555)) (leaf 55040553)) (.fork (leaf 46843117578) (leaf 443777786579))) (.fork (.fork (leaf 57842559) (leaf 467671458581)) (.fork (leaf 54876693) (leaf 120407060602907)))) (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 137997233135739)) (leaf 72022508068867)) (.fork (leaf 26) (leaf 55827081))) (.fork (.fork (leaf 102814874558491) (leaf 55990941)) (.fork (leaf 54352341) (leaf 54155709))))) :=
  ⟨⟨⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 13 4 (by decide))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 10 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(monoC true 9 6 (by decide)),(monoC true 8 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 470758843163) (leaf 56335047)) (leaf 55433817)) (.fork (leaf 52642485) (leaf 467805692693))) (.fork (.fork (leaf 139105067229307) (leaf 53975463)) (.fork (leaf 54696447) (leaf 57088803)))) (.fork (.fork (.fork (.fork (leaf 58399683) (leaf 140204578660475)) (leaf 53959077)) (.fork (leaf 85214097530899) (leaf 85218258280467))) (.fork (.fork (leaf 48051224604) (leaf 56351433)) (.fork (leaf 50064736314) (leaf 57465681))))) :=
  ⟨⟨⟨⟨⟨(incC true 26 52 9 (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(monoC true 15 6 (by decide))⟩,⟨(incC true 0 1 1 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,⟨(monoC true 11 5 (by decide)),(monoC true 24 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 7 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 54494462076) (leaf 58203051)) (leaf 54680061)) (.fork (leaf 46440415236) (leaf 52883652708))) (.fork (.fork (leaf 58219437) (leaf 56892171)) (.fork (leaf 55056939) (leaf 464852542219)))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 133606435217507)) (leaf 130)) (.fork (leaf 54335955) (leaf 56187573))) (.fork (.fork (leaf 53418339) (leaf 55630449)) (.fork (leaf 54712833) (leaf 120409073868827))))) :=
  ⟨⟨⟨⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 11 (by decide)),(monoC true 23 7 (by decide))⟩,⟨(monoC true 13 5 (by decide)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(monoC true 19 8 (by decide))⟩⟩,⟨⟨(monoC true 4 4 (by decide)),(monoC true 16 7 (by decide))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57645927) (leaf 138004481400955)) (leaf 54893079)) (.fork (leaf 436126442177) (leaf 55450203))) (.fork (.fork (.fork (leaf 98) (leaf 133605898084451)) (leaf 2)) (.fork (leaf 48453926946) (leaf 56367819)))) (.fork (.fork (.fork (.fork (leaf 138004481663099) (leaf 478410187567)) (leaf 54499815)) (.fork (leaf 9328181252) (leaf 129207851573347))) (.fork (.fork (leaf 440690401997) (leaf 464718308107)) (.fork (leaf 55417431) (leaf 56924943))))) (.fork (.fork (.fork (.fork (.fork (leaf 476933612333) (leaf 56154801)) (leaf 55614063)) (.fork (leaf 47245819920) (leaf 57285435))) (.fork (.fork (leaf 473980461859) (leaf 57269049)) (.fork (leaf 50601672770) (leaf 120407194820635)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 140204578791547)) (leaf 53778831)) (.fork (leaf 154) (leaf 455858856691))) (.fork (.fork (leaf 102815008776219) (leaf 56171187)) (.fork (leaf 54172095) (leaf 455724622579)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58022805) (leaf 56515293)) (leaf 55253571)) (.fork (leaf 432904823479) (leaf 56908557))) (.fork (.fork (.fork (leaf 122) (leaf 140204578857083)) (leaf 442166977231)) (.fork (leaf 107213323526147) (leaf 56728311)))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 140204578398331)) (leaf 54139323)) (.fork (leaf 133) (leaf 124801482793059))) (.fork (.fork (leaf 48185458718) (leaf 56531679)) (.fork (leaf 452503003883) (leaf 139105067163771))))) (.fork (.fork (.fork (.fork (.fork (leaf 53823291506) (leaf 55794309)) (leaf 54860307)) (.fork (leaf 46574649350) (leaf 470893077275))) (.fork (.fork (leaf 58039191) (leaf 52212482138)) (.fork (leaf 455590388467) (leaf 125909316427875)))) (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 57662313)) (leaf 72020360585219)) (.fork (leaf 443643552467) (leaf 56007327))) (.fork (.fork (leaf 53598585) (leaf 55810695)) (.fork (leaf 54532587) (leaf 464584073995))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 473846227747) (leaf 139105066770555)) (leaf 55073325)) (.fork (leaf 434515632827) (leaf 452771472107))) (.fork (.fork (.fork (leaf 250) (leaf 138005018271867)) (leaf 87421711769627)) (.fork (leaf 54516201) (leaf 56548065)))) (.fork (.fork (.fork (.fork (leaf 138005018534011) (leaf 54628696190)) (leaf 54319569)) (.fork (leaf 1105924) (leaf 125909316690019))) (.fork (.fork (leaf 442301211343) (leaf 56711925)) (.fork (leaf 452637237995) (leaf 57105189))))) (.fork (.fork (.fork (.fork (.fork (leaf 53286355050) (leaf 55974555)) (leaf 55040553)) (.fork (leaf 46843117578) (leaf 443777786579))) (.fork (.fork (leaf 57842559) (leaf 467671458581)) (.fork (leaf 54876693) (leaf 120407060602907)))) (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 137997233135739)) (leaf 72022508068867)) (.fork (leaf 26) (leaf 55827081))) (.fork (.fork (leaf 102814874558491) (leaf 55990941)) (.fork (leaf 54352341) (leaf 54155709)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470758843163) (leaf 56335047)) (leaf 55433817)) (.fork (leaf 52642485) (leaf 467805692693))) (.fork (.fork (leaf 139105067229307) (leaf 53975463)) (.fork (leaf 54696447) (leaf 57088803)))) (.fork (.fork (.fork (.fork (leaf 58399683) (leaf 140204578660475)) (leaf 53959077)) (.fork (leaf 85214097530899) (leaf 85218258280467))) (.fork (.fork (leaf 48051224604) (leaf 56351433)) (.fork (leaf 50064736314) (leaf 57465681))))) (.fork (.fork (.fork (.fork (.fork (leaf 54494462076) (leaf 58203051)) (leaf 54680061)) (.fork (leaf 46440415236) (leaf 52883652708))) (.fork (.fork (leaf 58219437) (leaf 56892171)) (.fork (leaf 55056939) (leaf 464852542219)))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 133606435217507)) (leaf 130)) (.fork (leaf 54335955) (leaf 56187573))) (.fork (.fork (leaf 53418339) (leaf 55630449)) (.fork (leaf 54712833) (leaf 120409073868827))))))))
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨bLLL h ori sub fit,bLLR h ori sub fit⟩,⟨bLRL h ori sub fit,bLRR h ori sub fit⟩⟩,⟨⟨bRLL h ori sub fit,bRLR h ori sub fit⟩,⟨bRRL h ori sub fit,bRRR h ori sub fit⟩⟩⟩
def a0 : List Nat := [15478957985202355,534483484018624654551725096768241934,20864831109895520132498237520179696421309366463235228026,2563509687659285552588536584704936834209883437007327,293404794956977334388948531199331234954991127101974,36972773845819758972424014149197274760217127,6448946823977890179379466746187506183544892546968000681154034728195714596340370]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 147 (Replay.Compact.unpack 512 147 2383696017969073117798785079953781867142338429694633679091490904406269175764545389108755775261433212373124829486281640532786350031734998117823483298358833276141743361412857416120972195348883889364963067969512990997418426586250987364480636527107587673613966425699684820039773181933048001727720136192939403275385168403791571691699785465187620428773452731590743925693896713489503499798304343894222716737002717027368947152803738781415844859153199274956070265504820651746529073565614757616956439922036965421573674792084268550449079661851167249272096731161677904383922133204294605794036414758337000814681371256047525053916058426640949788443929209674335818698530531601792585419009293689879492908687583897230771550154468069432147835065839931566519932235929828571829572552587658121352058633027206900753090630137301352672157133043629263744699119259424309510775702886219124689355969248646448985803619979952138575241289723212425017273126887078726035615941434605026416825203353297713950909969970156170454830923052967403829665161478062635640956818296241579622780502757153013854318000443673479963150377488710559426578189191286518169838820838588579948968436629654916749924881224207985077027788135238657367249485273525564603670903513721231927222866226965089679688982892130449357825449494018942458836783996363901258396156195209424460308362822715121677646600119664847011169915221477474840128131218928045740910943756122491055376508236656220411178777471407915421531624491746196118627901700713907012387475473097398711338806082646487199562093433778767822377148857459181475609618928035308376546431233056145086384981621547180860173676090622407763359719031281556029779267942626704794990827452099246180241720122191513331382121229657658302112618877285738892204027652310930448631357739077276239364248802046202625423203854134846895633932598114445424636430206841317875991588893355068234378373303751724898612706009745583843131308005728838902009026867534513663488393943583380188328856767191685692636924530735395395898095730346894756742804999804775809977158788651429076728618083605758674618302943895019011259497608862813056281237971836807029110873507707080789629703340187967055137801174967545098848038807621805632059746827763298034235061812721380415392750705369083969367221960322444548829740240855065672153246462815300215105785474572365458266017668931912393756993277558746632474564088873349812709624629323192627895504347461168582438579040294922920461470413404065313503448822760913363038766046964428337595458833842069977055091239709146737778807401206406992968311626442549071385562308879677212996805009066846760810552887594353068676264282753535027350982693961711240369201603931683292800395886767891686466179972023805000975617490946)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [95712772623711096144487012607996330726]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 84 s1 659 (Replay.Compact.unpack 84 659 596049216380414920351655477258975833656579538346764406307232615391206663362747990655495419670473626668955949817494077107765172541391336439855740047104594415690819770787110275055284755346370918259971991038367583851902803675099337744005533207621954716914903678527422502808198050631152064298248298625770888103467183364803920465042199412761536328232576390404588745853192713750311739852485217033141658226699773120175641630816200312357237)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
set_option maxHeartbeats 2000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 22300745198540764346337544396090712357667920 := by
  have h := step1 (step0 (init c)) 742
  rw [show get s2 742 = 22300745198540764346337544396090712357667920 by decide +kernel] at h
  exact h
end Reuse27ChildA
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27ChildA {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27ChildA (f : Nat → Bool) (h : Replay.Sat f 22300745198540764346337544396090712357667920)
    (b2 : f 2 = false)
    (b3 : f 3 = false)
    (b5 : f 5 = false)
    (b8 : f 8 = false)
    (b9 : f 9 = true)
    (b15 : f 15 = false)
    (b29 : f 29 = false)
    (b51 : f 51 = true)
    (b72 : f 72 = false)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 22300745198540764346337544396090712357667920 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (22300745198540764346337544396090712357667920 : Nat).testBit z.val → z.val=4 ∨ z.val=6 ∨ z.val=10 ∨ z.val=16 ∨ z.val=19 ∨ z.val=30 ∨ z.val=58 ∨ z.val=103 ∨ z.val=144 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b5,b8,b9,b15,b29,b51,b72] at ok
set_option maxHeartbeats 2000000 in
theorem U60WholeTop.caseChildA : U60WholeChild2.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  have incl : [0,60,12,48,21] ⊆ d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> decide
  have hp : Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      (incl ((show CertV.ports ⊆ [0,60,12,48,21] by decide) hx))⟩
  have fit : Fit [0,60,12,48,21] [(22,25),(25,37)] d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨(22,25),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(25,37),by decide,fun _ => Iff.rfl⟩
  have result := Reuse27ChildA.last (plus l z d) (Reuse27ChildA.link hp orient incl fit)
  have b2 : plus l z d 2 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b3 : plus l z d 3 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j2.mp (eq.mp a))
  have b5 : plus l z d 5 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b8 : plus l z d 8 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
  have b9 : plus l z d 9 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 8 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b72 : plus l z d 72 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
  exact block27ChildA (plus l z d) result b2 b3 b5 b8 b9 b15 b29 b51 b72


namespace Q7.VReach.Reuse27ChildB
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 470758843163) (leaf 140204578791547)) (.fork (leaf 1163737994057491022557568614486) (leaf 4489627))) (.fork (.fork (leaf 48051224604) (leaf 4424137)) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 55777923) (leaf 138004481400955)) (.fork (leaf 80814775779332) (leaf 69826975162423))) (.fork (.fork (leaf 56351433) (leaf 58384737)) (leaf 58384705)))) :=
  ⟨⟨⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 7 (by decide)),(endC h 47 true (by decide))⟩,(endC h 31 true (by decide))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 133606435217507) (leaf 124806583574659)) (.fork (leaf 641) (leaf 4440573))) (.fork (.fork (leaf 56335047) (leaf 56631493189671)) (leaf 140202699579599))) (.fork (.fork (.fork (leaf 53401953) (leaf 56548065)) (leaf 136903761928345)) (.fork (.fork (leaf 58399683) (leaf 1049828770395719859609753681960)) (leaf 452637237995)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 4 3 (by decide)),(monoC true 21 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 133605898084451) (leaf 1252872095844639916863203786938)) (.fork (leaf 4432411) (leaf 4440533))) (.fork (.fork (leaf 54876693) (leaf 4489665)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 54843921) (leaf 470624609051)) (.fork (leaf 134702322065461) (leaf 57842559))) (.fork (.fork (leaf 54893079) (leaf 466329117457)) (leaf 464584073995)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 3 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩,⟨⟨(monoC true 12 6 (by decide)),(incC true 23 47 9 (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56498907) (leaf 120409073868827)) (.fork (leaf 5014111) (leaf 139103053652125))) (.fork (.fork (leaf 54494462076) (leaf 140202699579551)) (leaf 1010214688548219814063071363096))) (.fork (.fork (.fork (leaf 9328181252) (leaf 1129071441495734758279226654792)) (leaf 141304358969585)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 448207512287)) (leaf 48453926946)))) :=
  ⟨⟨⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 467671458581) (leaf 457335431929)) (.fork (leaf 4407767) (leaf 4505987))) (.fork (.fork (leaf 54155709) (leaf 125907840344261)) (leaf 792339658304644127970357018656))) (.fork (.fork (.fork (leaf 55401045) (leaf 58006419)) (.fork (leaf 68725987057749) (leaf 4473257))) (.fork (.fork (leaf 55630449) (leaf 139105066770555)) (leaf 445254361817)))) :=
  ⟨⟨⟨⟨(incC true 24 49 8 (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 4 (by decide)),(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 120407194820635) (leaf 103915996946589)) (.fork (leaf 51004375112) (leaf 141304224751809))) (.fork (.fork (leaf 87421711769627) (leaf 1153833264669796396540917596242)) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 52642485) (leaf 62129856913511)) (leaf 649)) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 40132468775)) (leaf 57285435)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 0 1 1 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [51, 52, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,(monoC true 25 9 (by decide))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 4424117)) (.fork (leaf 4424185) (leaf 99517413531813))) (.fork (.fork (leaf 455590388467) (leaf 106115557138605)) (leaf 53689057392))) (.fork (.fork (.fork (leaf 54122937) (leaf 55827081)) (leaf 14844816416771)) (.fork (.fork (leaf 443777786579) (leaf 106113677910169)) (leaf 460154348287)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 3 (by decide)),(monoC true 17 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56138415) (leaf 464852542219)) (.fork (leaf 647) (leaf 4424129))) (.fork (.fork (leaf 58022805) (leaf 445120127705)) (leaf 1020129090227928585098253926428))) (.fork (.fork (.fork (leaf 154) (leaf 132507057627309)) (leaf 57731273482279)) (.fork (.fork (leaf 106113677893785) (leaf 1193447346517305449837751713954)) (leaf 58039191)))) :=
  ⟨⟨⟨⟨(monoC true 19 5 (by decide)),(incC true 22 44 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 10 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(monoC true 29 11 (by decide))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57269049) (leaf 125909316427875)) (.fork (leaf 4489713) (leaf 4530727))) (.fork (.fork (leaf 102814874558491) (leaf 1129071441495703231432567619656)) (leaf 54225993848))) (.fork (.fork (.fork (leaf 455456154355) (leaf 478275953455)) (.fork (leaf 2) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 55990941) (leaf 56924943)) (leaf 472369652513)))) :=
  ⟨⟨⟨⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 5 (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 7 (by decide)),(monoC true 23 9 (by decide))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57465681) (leaf 50601672770)) (.fork (leaf 48856629288) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 56695539) (leaf 140204578398331)) (leaf 4424089))) (.fork (.fork (.fork (leaf 434515632827) (leaf 62128917192721)) (leaf 65427854778423)) (.fork (.fork (leaf 250) (leaf 97318524526761)) (leaf 56908557)))) :=
  ⟨⟨⟨⟨(monoC true 26 9 (by decide)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,(monoC true 23 8 (by decide))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 125909316690019) (leaf 129207986053219)) (.fork (leaf 4473337) (leaf 4456873))) (.fork (.fork (leaf 55237185) (leaf 132504104607917)) (leaf 62125695672337))) (.fork (.fork (.fork (leaf 54483429) (leaf 467537224469)) (.fork (leaf 5021748) (leaf 140204713140347))) (.fork (.fork (leaf 54532587) (leaf 35738221977645)) (leaf 454248047345)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 10 3 (by decide)),(incC true 24 49 7 (by decide +kernel))⟩,⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 138005018534011)) (.fork (leaf 140204444672215) (leaf 4440501))) (.fork (.fork (leaf 476933612333) (leaf 4407763)) (leaf 4440477))) (.fork (.fork (.fork (leaf 133) (leaf 132505178579145)) (leaf 593)) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 125906229502117)) (leaf 124808731320451)))) :=
  ⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53286355050) (leaf 4489723)) (.fork (leaf 4497955) (leaf 127008827564131))) (.fork (.fork (leaf 54516201) (leaf 463241732871)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 452368769771) (leaf 462973264647)) (.fork (leaf 51809779796) (leaf 124805778268291))) (.fork (.fork (leaf 452771472107) (leaf 139105067163771)) (leaf 52615184480)))) :=
  ⟨⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(incC true 21 42 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 4 (by decide +kernel)),(incC true 21 42 6 (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 464449839883) (leaf 72022508068867)) (.fork (leaf 136905372803273) (leaf 41877512257))) (.fork (.fork (leaf 54628696190) (leaf 1163737994057491022557568221270)) (leaf 43756789853))) (.fork (.fork (.fork (leaf 46574649350) (leaf 53332690018391)) (leaf 136901614280857)) (.fork (.fork (leaf 70926889394241) (leaf 56628540153895)) (leaf 443643552467)))) :=
  ⟨⟨⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 226) (leaf 133605897822307)) (.fork (leaf 38118957065) (leaf 31339772813353))) (.fork (.fork (leaf 55974555) (leaf 767577834835439090877182820374)) (leaf 44562194537))) (.fork (.fork (.fork (leaf 53762445) (leaf 56187573)) (leaf 56630687899719)) (.fork (.fork (leaf 140204578660475) (leaf 846815668756404478836625522710)) (leaf 55614063)))) :=
  ⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 6 3 (by decide)),(monoC true 19 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(monoC true 16 6 (by decide))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 55958169) (leaf 455858856691)) (.fork (leaf 1005271996146404660473263865878) (leaf 139100905971885))) (.fork (.fork (leaf 56711925) (leaf 136905641205941)) (leaf 58384753))) (.fork (.fork (.fork (leaf 440556167885) (leaf 124807791796355)) (leaf 68727597867061)) (.fork (.fork (leaf 140204578824415) (leaf 4555235)) (leaf 72020360585219)))) :=
  ⟨⟨⟨⟨(monoC true 18 5 (by decide)),(incC true 16 32 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(endC h 55 true (by decide))⟩⟩,⟨⟨⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57645927) (leaf 140204578857083)) (.fork (leaf 4538777) (leaf 4424105))) (.fork (.fork (leaf 102815008776219) (leaf 4407683)) (leaf 70926889590881))) (.fork (.fork (.fork (leaf 54860307) (leaf 138005018271867)) (.fork (leaf 14844950634499) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 56171187) (leaf 124808194449539)) (leaf 58384695)))) :=
  ⟨⟨⟨⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 470893077275) (leaf 124805644050563)) (.fork (leaf 569) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 56515293) (leaf 58384727)) (leaf 141304358985951))) (.fork (.fork (.fork (leaf 53221707) (leaf 55220799)) (leaf 43488321625)) (.fork (.fork (leaf 7129) (leaf 106115288703145)) (leaf 464718308107)))) :=
  ⟨⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 6 (by decide)),(endC h 42 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 3 3 (by decide)),(monoC true 14 4 (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 129207851573347) (leaf 133606032564323)) (.fork (leaf 4555257) (leaf 139103053717709))) (.fork (.fork (leaf 55056939) (leaf 1109271653573455062324326301760)) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 54663675) (leaf 57252663)) (.fork (leaf 5021876) (leaf 68723570810925))) (.fork (.fork (leaf 54712833) (leaf 792339655980340863884071403552)) (leaf 463107498759)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 3 (by decide)),(monoC true 25 7 (by decide))⟩,⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 138004481663099)) (.fork (leaf 43354087511) (leaf 4473241))) (.fork (.fork (leaf 478410187567) (leaf 1015176725534081272640691126410)) (leaf 4456857))) (.fork (.fork (.fork (leaf 1105924) (leaf 140203907735759)) (leaf 681)) (.fork (.fork (leaf 50467438656) (leaf 139104664461493)) (leaf 107213323526147)))) :=
  ⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 31 62 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53823291506) (leaf 4473219)) (.fork (leaf 4563499) (leaf 599))) (.fork (.fork (leaf 54335955) (leaf 42280214599)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 452503003883) (leaf 473711993635)) (.fork (leaf 53332287348821) (leaf 124806046703747))) (.fork (.fork (leaf 55450203) (leaf 139105066262651)) (leaf 475457037097)))) :=
  ⟨⟨⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 48185458718) (leaf 112711552966797)) (.fork (leaf 136905372803241) (leaf 53330676293649))) (.fork (.fork (leaf 53959077) (leaf 117110136316053)) (leaf 121510330736797))) (.fork (.fork (.fork (leaf 46843117578) (leaf 846815668756404478286534066198)) (leaf 39729766433)) (.fork (.fork (leaf 68725987057741) (leaf 56628540203047)) (leaf 57662313)))) :=
  ⟨⟨⟨⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,(monoC true 27 10 (by decide))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124801482793059) (leaf 1079557465668652625655670014100)) (.fork (leaf 1247920940039705215139034103928) (leaf 70927023808609))) (.fork (.fork (leaf 55794309) (leaf 41743278143)) (leaf 53331750412305))) (.fork (.fork (.fork (leaf 53942691) (leaf 56007327)) (leaf 1247920940039696207939779362936)) (.fork (.fork (leaf 120407060602907) (leaf 1010224360840251973481320742936)) (leaf 457201197817)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 3 (by decide)),(monoC true 18 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54499815) (leaf 56728311)) (.fork (leaf 1010224360840220446634527490072) (leaf 139104933028021))) (.fork (.fork (leaf 56892171) (leaf 1247918824308831417896466317432)) (leaf 58384761))) (.fork (.fork (.fork (leaf 26) (leaf 45099130993)) (leaf 767577834835412069279418597398)) (.fork (.fork (leaf 43891023967) (leaf 1074605100974805312646807699506)) (leaf 58219437)))) :=
  ⟨⟨⟨⟨(monoC true 10 4 (by decide)),(monoC true 22 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(monoC true 30 11 (by decide))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 473846227747) (leaf 455724622579)) (.fork (leaf 4440525) (leaf 4538755))) (.fork (.fork (leaf 50064736314) (leaf 136904835899593)) (leaf 28039358603267))) (.fork (.fork (.fork (leaf 55040553) (leaf 58186665)) (.fork (leaf 841863304062557166928214507540) (leaf 4440493))) (.fork (.fork (leaf 55810695) (leaf 57105189)) (leaf 58383297)))) :=
  ⟨⟨⟨⟨(incC true 28 56 10 (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 13 4 (by decide)),(monoC true 30 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 7 (by decide)),(monoC true 24 9 (by decide))⟩,(monoC true 31 10 (by decide))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 52212482138) (leaf 99516339658901)) (.fork (leaf 40134926016521) (leaf 106114751766697))) (.fork (.fork (leaf 85214097530899) (leaf 623)) (leaf 665))) (.fork (.fork (.fork (leaf 432904823479) (leaf 911196409186092210184163819568)) (leaf 51944013910)) (.fork (.fork (leaf 122) (leaf 49259331630)) (leaf 467805692693)))) :=
  ⟨⟨⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 1 2 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 4407803)) (.fork (leaf 4456953) (leaf 66528305913909))) (.fork (.fork (leaf 55417431) (leaf 141304358969537)) (leaf 70926889525345))) (.fork (.fork (.fork (leaf 54303183) (leaf 56875785)) (.fork (leaf 45631544647683) (leaf 140204577906811))) (.fork (.fork (leaf 54352341) (leaf 69823350956087)) (leaf 461630923525)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 3 (by decide)),(monoC true 23 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54319569) (leaf 57088803)) (.fork (leaf 136903762043033) (leaf 4407731))) (.fork (.fork (leaf 58203051) (leaf 4407707)) (leaf 4424093))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 56630687948871)) (leaf 931005867666333557036501762104)) (.fork (.fork (leaf 121506840682651) (leaf 461765157637)) (leaf 124807926014083)))) :=
  ⟨⟨⟨⟨(monoC true 9 4 (by decide)),(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 52883652708) (leaf 955748349207967563039883952259)) (.fork (leaf 4465183) (leaf 1158785629363639204299945443412))) (.fork (.fork (leaf 54696447) (leaf 631)) (leaf 44))) (.fork (.fork (.fork (leaf 55024167) (leaf 57629541)) (.fork (leaf 136905641074869) (leaf 106115288703129))) (.fork (.fork (leaf 55073325) (leaf 139105067229307)) (leaf 466194883345)))) :=
  ⟨⟨⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 13 3 (by decide)),(monoC true 27 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 442032743119) (leaf 172)) (.fork (leaf 5014110) (leaf 625))) (.fork (.fork (leaf 137997233135739) (leaf 118208171548823)) (leaf 653))) (.fork (.fork (.fork (leaf 46440415236) (leaf 4473289)) (leaf 45636067449)) (.fork (.fork (leaf 42951385169) (leaf 767577834835439091427274276886)) (leaf 473980461859)))) :=
  ⟨⟨⟨⟨(incC true 7 14 4 (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 98) (leaf 129207851311203)) (.fork (leaf 655) (leaf 4456897))) (.fork (.fork (leaf 56154801) (leaf 454113813233)) (leaf 51407077454))) (.fork (.fork (.fork (leaf 53582199) (leaf 56367819)) (leaf 846815668756377456688769843222)) (.fork (.fork (leaf 139105067032699) (leaf 69825498701911)) (leaf 55433817)))) :=
  ⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 6 (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 3 (by decide)),(monoC true 20 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54680061) (leaf 55253571)) (.fork (leaf 4407703) (leaf 139104127393965))) (.fork (.fork (leaf 56531679) (leaf 1163737993836125587323841855574)) (leaf 58384725))) (.fork (.fork (.fork (leaf 442166977231) (leaf 673)) (leaf 66524279136309)) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 4522419)) (leaf 130)))) :=
  ⟨⟨⟨⟨(monoC true 11 4 (by decide)),(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩⟩,⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 470758843163) (leaf 140204578791547)) (.fork (leaf 1163737994057491022557568614486) (leaf 4489627))) (.fork (.fork (leaf 48051224604) (leaf 4424137)) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 55777923) (leaf 138004481400955)) (.fork (leaf 80814775779332) (leaf 69826975162423))) (.fork (.fork (leaf 56351433) (leaf 58384737)) (leaf 58384705)))) (.fork (.fork (.fork (.fork (leaf 133606435217507) (leaf 124806583574659)) (.fork (leaf 641) (leaf 4440573))) (.fork (.fork (leaf 56335047) (leaf 56631493189671)) (leaf 140202699579599))) (.fork (.fork (.fork (leaf 53401953) (leaf 56548065)) (leaf 136903761928345)) (.fork (.fork (leaf 58399683) (leaf 1049828770395719859609753681960)) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 133605898084451) (leaf 1252872095844639916863203786938)) (.fork (leaf 4432411) (leaf 4440533))) (.fork (.fork (leaf 54876693) (leaf 4489665)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 54843921) (leaf 470624609051)) (.fork (leaf 134702322065461) (leaf 57842559))) (.fork (.fork (leaf 54893079) (leaf 466329117457)) (leaf 464584073995)))) (.fork (.fork (.fork (.fork (leaf 56498907) (leaf 120409073868827)) (.fork (leaf 5014111) (leaf 139103053652125))) (.fork (.fork (leaf 54494462076) (leaf 140202699579551)) (leaf 1010214688548219814063071363096))) (.fork (.fork (.fork (leaf 9328181252) (leaf 1129071441495734758279226654792)) (leaf 141304358969585)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 448207512287)) (leaf 48453926946)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 467671458581) (leaf 457335431929)) (.fork (leaf 4407767) (leaf 4505987))) (.fork (.fork (leaf 54155709) (leaf 125907840344261)) (leaf 792339658304644127970357018656))) (.fork (.fork (.fork (leaf 55401045) (leaf 58006419)) (.fork (leaf 68725987057749) (leaf 4473257))) (.fork (.fork (leaf 55630449) (leaf 139105066770555)) (leaf 445254361817)))) (.fork (.fork (.fork (.fork (leaf 120407194820635) (leaf 103915996946589)) (.fork (leaf 51004375112) (leaf 141304224751809))) (.fork (.fork (leaf 87421711769627) (leaf 1153833264669796396540917596242)) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 52642485) (leaf 62129856913511)) (leaf 649)) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 40132468775)) (leaf 57285435))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 4424117)) (.fork (leaf 4424185) (leaf 99517413531813))) (.fork (.fork (leaf 455590388467) (leaf 106115557138605)) (leaf 53689057392))) (.fork (.fork (.fork (leaf 54122937) (leaf 55827081)) (leaf 14844816416771)) (.fork (.fork (leaf 443777786579) (leaf 106113677910169)) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 56138415) (leaf 464852542219)) (.fork (leaf 647) (leaf 4424129))) (.fork (.fork (leaf 58022805) (leaf 445120127705)) (leaf 1020129090227928585098253926428))) (.fork (.fork (.fork (leaf 154) (leaf 132507057627309)) (leaf 57731273482279)) (.fork (.fork (leaf 106113677893785) (leaf 1193447346517305449837751713954)) (leaf 58039191))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57269049) (leaf 125909316427875)) (.fork (leaf 4489713) (leaf 4530727))) (.fork (.fork (leaf 102814874558491) (leaf 1129071441495703231432567619656)) (leaf 54225993848))) (.fork (.fork (.fork (leaf 455456154355) (leaf 478275953455)) (.fork (leaf 2) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 55990941) (leaf 56924943)) (leaf 472369652513)))) (.fork (.fork (.fork (.fork (leaf 57465681) (leaf 50601672770)) (.fork (leaf 48856629288) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 56695539) (leaf 140204578398331)) (leaf 4424089))) (.fork (.fork (.fork (leaf 434515632827) (leaf 62128917192721)) (leaf 65427854778423)) (.fork (.fork (leaf 250) (leaf 97318524526761)) (leaf 56908557))))) (.fork (.fork (.fork (.fork (.fork (leaf 125909316690019) (leaf 129207986053219)) (.fork (leaf 4473337) (leaf 4456873))) (.fork (.fork (leaf 55237185) (leaf 132504104607917)) (leaf 62125695672337))) (.fork (.fork (.fork (leaf 54483429) (leaf 467537224469)) (.fork (leaf 5021748) (leaf 140204713140347))) (.fork (.fork (leaf 54532587) (leaf 35738221977645)) (leaf 454248047345)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 138005018534011)) (.fork (leaf 140204444672215) (leaf 4440501))) (.fork (.fork (leaf 476933612333) (leaf 4407763)) (leaf 4440477))) (.fork (.fork (.fork (leaf 133) (leaf 132505178579145)) (leaf 593)) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 125906229502117)) (leaf 124808731320451)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53286355050) (leaf 4489723)) (.fork (leaf 4497955) (leaf 127008827564131))) (.fork (.fork (leaf 54516201) (leaf 463241732871)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 452368769771) (leaf 462973264647)) (.fork (leaf 51809779796) (leaf 124805778268291))) (.fork (.fork (leaf 452771472107) (leaf 139105067163771)) (leaf 52615184480)))) (.fork (.fork (.fork (.fork (leaf 464449839883) (leaf 72022508068867)) (.fork (leaf 136905372803273) (leaf 41877512257))) (.fork (.fork (leaf 54628696190) (leaf 1163737994057491022557568221270)) (leaf 43756789853))) (.fork (.fork (.fork (leaf 46574649350) (leaf 53332690018391)) (leaf 136901614280857)) (.fork (.fork (leaf 70926889394241) (leaf 56628540153895)) (leaf 443643552467))))) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 133605897822307)) (.fork (leaf 38118957065) (leaf 31339772813353))) (.fork (.fork (leaf 55974555) (leaf 767577834835439090877182820374)) (leaf 44562194537))) (.fork (.fork (.fork (leaf 53762445) (leaf 56187573)) (leaf 56630687899719)) (.fork (.fork (leaf 140204578660475) (leaf 846815668756404478836625522710)) (leaf 55614063)))) (.fork (.fork (.fork (.fork (leaf 55958169) (leaf 455858856691)) (.fork (leaf 1005271996146404660473263865878) (leaf 139100905971885))) (.fork (.fork (leaf 56711925) (leaf 136905641205941)) (leaf 58384753))) (.fork (.fork (.fork (leaf 440556167885) (leaf 124807791796355)) (leaf 68727597867061)) (.fork (.fork (leaf 140204578824415) (leaf 4555235)) (leaf 72020360585219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57645927) (leaf 140204578857083)) (.fork (leaf 4538777) (leaf 4424105))) (.fork (.fork (leaf 102815008776219) (leaf 4407683)) (leaf 70926889590881))) (.fork (.fork (.fork (leaf 54860307) (leaf 138005018271867)) (.fork (leaf 14844950634499) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 56171187) (leaf 124808194449539)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 470893077275) (leaf 124805644050563)) (.fork (leaf 569) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 56515293) (leaf 58384727)) (leaf 141304358985951))) (.fork (.fork (.fork (leaf 53221707) (leaf 55220799)) (leaf 43488321625)) (.fork (.fork (leaf 7129) (leaf 106115288703145)) (leaf 464718308107))))) (.fork (.fork (.fork (.fork (.fork (leaf 129207851573347) (leaf 133606032564323)) (.fork (leaf 4555257) (leaf 139103053717709))) (.fork (.fork (leaf 55056939) (leaf 1109271653573455062324326301760)) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 54663675) (leaf 57252663)) (.fork (leaf 5021876) (leaf 68723570810925))) (.fork (.fork (leaf 54712833) (leaf 792339655980340863884071403552)) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 138004481663099)) (.fork (leaf 43354087511) (leaf 4473241))) (.fork (.fork (leaf 478410187567) (leaf 1015176725534081272640691126410)) (leaf 4456857))) (.fork (.fork (.fork (leaf 1105924) (leaf 140203907735759)) (leaf 681)) (.fork (.fork (leaf 50467438656) (leaf 139104664461493)) (leaf 107213323526147)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53823291506) (leaf 4473219)) (.fork (leaf 4563499) (leaf 599))) (.fork (.fork (leaf 54335955) (leaf 42280214599)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 452503003883) (leaf 473711993635)) (.fork (leaf 53332287348821) (leaf 124806046703747))) (.fork (.fork (leaf 55450203) (leaf 139105066262651)) (leaf 475457037097)))) (.fork (.fork (.fork (.fork (leaf 48185458718) (leaf 112711552966797)) (.fork (leaf 136905372803241) (leaf 53330676293649))) (.fork (.fork (leaf 53959077) (leaf 117110136316053)) (leaf 121510330736797))) (.fork (.fork (.fork (leaf 46843117578) (leaf 846815668756404478286534066198)) (leaf 39729766433)) (.fork (.fork (leaf 68725987057741) (leaf 56628540203047)) (leaf 57662313))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801482793059) (leaf 1079557465668652625655670014100)) (.fork (leaf 1247920940039705215139034103928) (leaf 70927023808609))) (.fork (.fork (leaf 55794309) (leaf 41743278143)) (leaf 53331750412305))) (.fork (.fork (.fork (leaf 53942691) (leaf 56007327)) (leaf 1247920940039696207939779362936)) (.fork (.fork (leaf 120407060602907) (leaf 1010224360840251973481320742936)) (leaf 457201197817)))) (.fork (.fork (.fork (.fork (leaf 54499815) (leaf 56728311)) (.fork (leaf 1010224360840220446634527490072) (leaf 139104933028021))) (.fork (.fork (leaf 56892171) (leaf 1247918824308831417896466317432)) (leaf 58384761))) (.fork (.fork (.fork (leaf 26) (leaf 45099130993)) (leaf 767577834835412069279418597398)) (.fork (.fork (leaf 43891023967) (leaf 1074605100974805312646807699506)) (leaf 58219437))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 473846227747) (leaf 455724622579)) (.fork (leaf 4440525) (leaf 4538755))) (.fork (.fork (leaf 50064736314) (leaf 136904835899593)) (leaf 28039358603267))) (.fork (.fork (.fork (leaf 55040553) (leaf 58186665)) (.fork (leaf 841863304062557166928214507540) (leaf 4440493))) (.fork (.fork (leaf 55810695) (leaf 57105189)) (leaf 58383297)))) (.fork (.fork (.fork (.fork (leaf 52212482138) (leaf 99516339658901)) (.fork (leaf 40134926016521) (leaf 106114751766697))) (.fork (.fork (leaf 85214097530899) (leaf 623)) (leaf 665))) (.fork (.fork (.fork (leaf 432904823479) (leaf 911196409186092210184163819568)) (leaf 51944013910)) (.fork (.fork (leaf 122) (leaf 49259331630)) (leaf 467805692693))))) (.fork (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 4407803)) (.fork (leaf 4456953) (leaf 66528305913909))) (.fork (.fork (leaf 55417431) (leaf 141304358969537)) (leaf 70926889525345))) (.fork (.fork (.fork (leaf 54303183) (leaf 56875785)) (.fork (leaf 45631544647683) (leaf 140204577906811))) (.fork (.fork (leaf 54352341) (leaf 69823350956087)) (leaf 461630923525)))) (.fork (.fork (.fork (.fork (leaf 54319569) (leaf 57088803)) (.fork (leaf 136903762043033) (leaf 4407731))) (.fork (.fork (leaf 58203051) (leaf 4407707)) (leaf 4424093))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 56630687948871)) (leaf 931005867666333557036501762104)) (.fork (.fork (leaf 121506840682651) (leaf 461765157637)) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52883652708) (leaf 955748349207967563039883952259)) (.fork (leaf 4465183) (leaf 1158785629363639204299945443412))) (.fork (.fork (leaf 54696447) (leaf 631)) (leaf 44))) (.fork (.fork (.fork (leaf 55024167) (leaf 57629541)) (.fork (leaf 136905641074869) (leaf 106115288703129))) (.fork (.fork (leaf 55073325) (leaf 139105067229307)) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 442032743119) (leaf 172)) (.fork (leaf 5014110) (leaf 625))) (.fork (.fork (leaf 137997233135739) (leaf 118208171548823)) (leaf 653))) (.fork (.fork (.fork (leaf 46440415236) (leaf 4473289)) (leaf 45636067449)) (.fork (.fork (leaf 42951385169) (leaf 767577834835439091427274276886)) (leaf 473980461859))))) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 129207851311203)) (.fork (leaf 655) (leaf 4456897))) (.fork (.fork (leaf 56154801) (leaf 454113813233)) (leaf 51407077454))) (.fork (.fork (.fork (leaf 53582199) (leaf 56367819)) (leaf 846815668756377456688769843222)) (.fork (.fork (leaf 139105067032699) (leaf 69825498701911)) (leaf 55433817)))) (.fork (.fork (.fork (.fork (leaf 54680061) (leaf 55253571)) (.fork (leaf 4407703) (leaf 139104127393965))) (.fork (.fork (leaf 56531679) (leaf 1163737993836125587323841855574)) (leaf 58384725))) (.fork (.fork (.fork (leaf 442166977231) (leaf 673)) (leaf 66524279136309)) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 4522419)) (leaf 130)))))))))
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨bLLLLL h ori sub fit,bLLLLR h ori sub fit⟩,⟨bLLLRL h ori sub fit,bLLLRR h ori sub fit⟩⟩,⟨⟨bLLRLL h ori sub fit,bLLRLR h ori sub fit⟩,⟨bLLRRL h ori sub fit,bLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRLLL h ori sub fit,bLRLLR h ori sub fit⟩,⟨bLRLRL h ori sub fit,bLRLRR h ori sub fit⟩⟩,⟨⟨bLRRLL h ori sub fit,bLRRLR h ori sub fit⟩,⟨bLRRRL h ori sub fit,bLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLLLL h ori sub fit,bRLLLR h ori sub fit⟩,⟨bRLLRL h ori sub fit,bRLLRR h ori sub fit⟩⟩,⟨⟨bRLRLL h ori sub fit,bRLRLR h ori sub fit⟩,⟨bRLRRL h ori sub fit,bRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRLLL h ori sub fit,bRRLLR h ori sub fit⟩,⟨bRRLRL h ori sub fit,bRRLRR h ori sub fit⟩⟩,⟨⟨bRRRLL h ori sub fit,bRRRLR h ori sub fit⟩,⟨bRRRRL h ori sub fit,bRRRRR h ori sub fit⟩⟩⟩⟩⟩
def a0 : List Nat := [127196925745800905146,127197083701276279236,561424575057037646130242052256039443,7961989875542820998430720552,4067535423693911889209075444055692233802328,7527555573602047698673055597179,20054652,62635448354041901457937115107656346,288072538557071735454685787868461125664889302669050858133314578482232823059878655454638669670523051570784134854128909063009999169198164673210,4399420359569744221447574130397809444750024,4094490128335484001356104969036567964844754,213008471212124756008986068747027130020688630522778510655287650773196469438930502615242082565836899174,15377838080492406,20864782783021166844097367606809383577302864400471950225,168832402401734523174760990772012647328,10914309342995246462637983974020424345047285050963842334032454026155]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 428 (Replay.Compact.unpack 512 428 72325537028808569946990222439401799524304822873225368802881147346461323999754204186890819312473247103879955389551755915573808642207285694887480506116025488898183745394896793881207619239184252024117403824638531882250595171372894026476189071815726828235845679403847414736213329396657848452598392796393623148233276534425212397286046367751958890008174521941360053022664302440606744529839776338474484429028493751000881713411194899376243974407948811106644034081804577434465635009824028623333378253577511661273207384605227557708101916821971108355945200216550763217869442612207972931196557623062938579725573095278228835595548722097120261730691394473616356318678748327211717766685081883889529770179927647847524537492524807094399316345530448076115100689288722215779245169045144122869095302907337058215585597478127651487773747261320499951620987881514106502475595548314965114090554233659332571508048968210160001297165428451632372377608203293885530600933583208478876770598007718648251079750852220729992644545828297013943615893742791790109740064827613581199038082172969982094822681814869406107145996416085274712947720517484343427767107014746941368275629116056146875332354082291293926406679004774169487352809907267663705863906301057497316549430604926090594251857501770954884868630755993145557477077784120595708481311170590707040225398793651145109741500574501673546607747695030598834294500339376145127722411790879317138166421999248389843523200246669330130871322056650792756128330856701979627534312306819663135656810369066466945615064106835408339429258657718800685866244837815056641337772751251364620023815012078000136748235783979746133216985606105964138306528206416113297747085465341003733232066159479059269947680751875483889861356915714701659354548028624092303624901299095245278566988073602243300405149191680541558107340119059671157542483740092905193330591414708910955441371986766270697620278727573375082623862402747501899693008206716392176834306192959412225764009601078205859534429462733753584452892311045761691607841375245163640451947105844666153179991010511323002803567783944875059204788692801353619436062295641550222262280141910907028968039228920110278377221824114194475973824569902531206596944318015404979508418307307221875941605180983346638472869155611180108443568909746012614123514088572257509625037937931732335557409037747723800509697150505993295384619438495465372906662312807759833530899276856788879219032544701766906387134533833844682672516698160232544380814700148524523521423341548761685182193599243784495375305278996053689122234858671164632001551206238909675459112982999080778890804960466831068701158293096929656317793675150869322917816387082619138255718390417153980095426758152443721865878761624548247024708918397609960871690242)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [127197026892280726509,547041038872263641263568920634328065,69927032793855442821356605506596,1041996888187077330043961,38442810243431305352640536527515304169964655,1418293748291072101082453381469673755650655579256008057978750224,15612914473772501578949168794214282175775511551590492042372454759947451384645830489307760420561108059948394,2546238733182910120460093600880672220278010966836613,2579852123344056051496536969826546136336207255307690,244597423605431251003613933494442952107]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 940 (Replay.Compact.unpack 512 940 209296349938565480221686103026816883243385045732924852820384150661241995945170982066384710944177999046933613114881602072855704623181508618259389853152575928043154043681059062839088104989839880390685367254230787237766281313380249168169182615254181523714906115060293981608200636017999288507733952231228403013276823103836375428934134051463697841455335973257442765823505756744937892370989887611749041046353042247829862421209938945288498599584357840794959321170374331945281753781884542539463637039571041229185292393126057324484845379086237436804390572384886995373389618186089807661339142320448632200680631545533190249791481272925314219921714291165471180731638701463847582804016949606491022549523729769292153663208695646042831182095634585639128147398941299058789860403738717462066103406722329681537136357907418344819000132307765042727560414272572942162700006716225971290329018022278549890551483405710859475980463560779550492027120028916438492256332038932960702253053988250692792806090195324065578915194117268331020353048100432308628164773812769711309115157468672653219512445179549397911209483899862524479633023789492762214089701100000864156434663545634385929427020598023400015806110660505692857549934417277420681684012527248409101159081471595808037112231726710234729465101040160192108606996216685746408032788397799236537254092261138845290863996901734424740961513577517237679961180668842644213838894088424387960119597580033023341363439633056656948343817759925626194773267569787583829251238320215865186170216154570478320501651432146958685715675244281109805555388685166216934783032459770210707996969631286991588713310081435312943205047454674523335913037202290493638676126950352142168588970779603841385323806309920265685089862009110317296401833230095350781822590232011741796188896228682645967639895709850390084405217972736278009689121122379002532998989893980299106314100556688605354630305368729579679691883824883779796511731228248150830584012221695073794088955735310971932589763942591727998609828695874310939473773054090842306678882115004033743696333820280594143402569413060732652051523824905199589713614831132799997021384996452631498854288142395042016540687553681869032080201134451940353594990766435246431253721897854503197449722679474495274640579015518802992400718542106938115752640266387374634951860263637610837105332569915141294406339177230699647309159973895736036304152744478401048044862307290507762840952620907150825358912802806417503275075878686985172937062337318268469797129095016645162604113346456693135947363864543186747299525838114025022751681645652482033323793214396083556827223205981817845846367881466600062146366424575371486757242051665976290663542216396035655829291288)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [15612914473705739749427094286234192780982891551139457882662854508486575412706850253619449045830219742709402,38655628639108784107004013193199934055812492166822288619223851127107454016215138679506097039886028249073367068971841878464256752584619]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 1452 (Replay.Compact.unpack 512 1452 351777088375218051098762604728399745666986730626348874023766379398109033105813719681710177839321663823384698348118290118136993634268562655530091606382063614490154649086615291026005755920228103540780701845223614435556849210744057388762989169092366637250566529257906773381253256999392504025833133147959137179789954042599708377125151751177472546166997647285347454306085517069027253512109171271970134048889446070035198297415936542413570232134113746976213763544395536809788510108071495007045933712349578923009333423442111330658577147893321500840163046926502027873337883313723372711548122697261319656539329622222842038969795896031905463813285198568630192901003110065301202593042109761802984733526943704063465631838642594194404479840607689503218983105746882198305955552339694529755422053559595345956947565727046169258898718769496428203331695251061204126969065521473828671508210487284066663760921249357952043315003273788033138582532724750742518083920803118163313779312082853788818037383967719035076437379499746982889280918515092848182642100132187355836876471993916756518935056318381627445306468462222279313744477186260942849085836431255245430764033943166476208985318153806179895771052456846668359730506781279835949288004851867053746240437437095246917197811158428689751027216655306946347149891645758108849505186009855426554652059110613210814956701008531582953455348430755794922496166847404177382602621442253861638103596394488899325366071215947359335807696109625075978350897703019690195492167018019148941575390934205017609495012082781920346168979665310461337348106604849239243176326816086111131807130232519062240339341444853211565104491528856779434194787182540020689111286777162884386939951961541580804752986066233901470678516696381504567340002298623884384879261782851660135156930867638229043273502052427981549955201640847309554189378869390753888039431895352984581428310181056319519558112136503490806425576907416323544725373479914188469037155019953817031984746218766973319719495328943810950194136884799090601421179581268831417754132877092124629242268935371020650255223390785792973344659987712031407286672122890940828004779741682021775727181173852774843278319505323073430047242769979345116563246250823861174810042141338196893846886915679509160425314640649264114247452927394536417151320766923908820089287127080962601368042370864552402019069994662598029083733100031946949025797132134878547644119904186325024069664102731191821904782192816513861451860923582392716967030798496502155153682326328718184603713373711712659238733564231939760148934020633294121781705080066479815349502896979744935488528227393863571023777157637875630346981450072313672461224629419211117766185261045121828)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [15612914492264286457723875471595427194558846011234990648822875551807938028052101234204143991422963702433804,69035715089582083452545364756510,15575749909940263,517749476620740978441761830785983318120,1400214616418484830597483330739005470770932442468661683499960429,1400211330665042880963723842518641451497847086558425952834160765,565542397779344306269117372261042330,61012657408945319181636391972407461,3070311339342494953845203503410,386875005916199831506291013,316667397861518351658755058134279252136092450785028108420652730882672825318170547324252581706413119401593197641858465513025888726286469547]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 1964 (Replay.Compact.unpack 512 1964 4833601876802439152633756502200991420604622496862509642250600885552884000216266008419933339654190544134958181157554805770108229284817136296046514356044627828931090395337974723548330299171204375994325811656678653404174361071499466176145686774850142055898211211658517580253989088099717388318947461950226855433166109019847095673735035196533550436599549672288515060609168769191288055084298792609941334872077612590582609563725033605857934801207668757920726495911669596657798086195604950247696606069528970387783098067880736027915201578745154050768214165201274882618728233368086620738002301013807142444032542040876824977792298636765931110918882119478935066515243517869133124850932320099144501801313961217295892322763234253398049770129736053348059449010500839582466417156562599408217982665197512819386328230022126132422024784687158019963264640972882176141642484864104706883408031559785200883306662786647326400586661863371957110763618287862895214881312764908003112996688858275756900821719947870535642464778105001147651400177915990703917945291348560091890471590887939851242487465509427787623823288282328888215317114621239179348217566166628499556667443615123669864113344626584947619017709597340638735158668737874759578690477471628955066382566416834739890647273829683658260442592900580901611958680517292259760724495074806123881546208564994681023486083312990126138509786799994228505274644996672224131824418679258019163689862297394362167008279461915724701900641535818824518666530073140317931031859426397778036008519898355655195892252869320117193345614702881066056270606848962755850468058634181246568505048279290479356664759270922144794276713889457664463723696999452925723116690857910685371083567382466722447559576667382291558218759210550591971044554662462831981577176010415197680757376258323829400662134677973824439926149389419457887676355967876396463832209675468525239141980919348991977605108077968170929777758101109759552690958624345105890227398582552546523044202248167786516017958027732161316384973360322962718726608899392524898577986089314695586373143363356396072234574376308021819811518791070873085035896907165589469174465017367614416069182673676018900359299237427487645726685117566085988791503333013895152416409706716187000499024878754361198067790176099161312084445956019853910502806474561655623511556821048379520366668664942678536085879642552143395001674716746420820744772469444300967038882999244224903456343403306910121282246664397014354029512315416718982035458844186873677192935102545416188725589030160921450916642178154970663167708786494520250065568034084353676606841203880206786348279011890725869377324449613105587006408325248299911605668092239799183009553064416899937756917110892309162204997190479130295319925883992)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [44999292369435949154699020610006575632468142140089989723196096]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 277 s4 2476 (Replay.Compact.unpack 277 2476 178214573274153583375399320549999273000351077240651618754798774857701955698671192959762335738983559148232501984738679977128038427579462108587761389713576606337879445115786394072102286544188944171658648696721954099731454707195588844966691473707118272937689849688109464168699594931346838334622157127973155973393610047285024990752179759685616447390200086405463535066919755511888219435428450136088589591087147138888323657713338805562327026632142896235292124102362197416712410630982169234557558095560062571642293511196718487484113521143436150878569961778667495713284111882565569025665936648368280527671183136953023296729134313410749274525775890976309853130056816889895433960419538122614866050545580112003753070999760543527839492205234050566401207008815560559991760328887933279576197130937027377759467154162915759564370730203677777590654004857055724520715342522472615873565156211908815195962487366584052533395144314843763929889218103638613553265045069219872619504056730028874888537116492374591879476202294233730720682506645477034594970586827157576857277727830468745932337602768325414392112240978599942295544101913721980275220167556865666970724091387174028425777455909986329995061625773708589248178890757521379797945598610664099014038706474876043855017021202467438881039448984688240785072613307113644167372405257118470431473927630815718635145539300601094301161116146098179577527357320985383085741989648682843399524796411940300667354888193858603567674905645429329625458)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
set_option maxHeartbeats 2000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 26959998089174186064530713966781666668138697459352603919202023769680 := by
  have h := step4 (step3 (step2 (step1 (step0 (init c))))) 2752
  rw [show get s5 2752 = 26959998089174186064530713966781666668138697459352603919202023769680 by decide +kernel] at h
  exact h
end Reuse27ChildB
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27ChildB {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27ChildB (f : Nat → Bool) (h : Replay.Sat f 26959998089174186064530713966781666668138697459352603919202023769680)
    (b2 : f 2 = false)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b5 : f 5 = false)
    (b8 : f 8 = true)
    (b9 : f 9 = true)
    (b12 : f 12 = false)
    (b15 : f 15 = false)
    (b27 : f 27 = true)
    (b29 : f 29 = false)
    (b51 : f 51 = true)
    (b76 : f 76 = true)
    (b91 : f 91 = false)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 26959998089174186064530713966781666668138697459352603919202023769680 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (26959998089174186064530713966781666668138697459352603919202023769680 : Nat).testBit z.val → z.val=4 ∨ z.val=6 ∨ z.val=9 ∨ z.val=10 ∨ z.val=17 ∨ z.val=19 ∨ z.val=24 ∨ z.val=30 ∨ z.val=55 ∨ z.val=58 ∨ z.val=103 ∨ z.val=153 ∨ z.val=182 ∨ z.val=205 ∨ z.val=224 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b5,b8,b9,b12,b15,b27,b29,b51,b76,b91,b102,b112] at ok
set_option maxHeartbeats 2000000 in
theorem U60WholeTop.caseChildB : U60WholeChild2.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  have incl : [0,60,12,48,21] ⊆ d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> decide
  have hp : Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      (incl ((show CertV.ports ⊆ [0,60,12,48,21] by decide) hx))⟩
  have fit : Fit [0,60,12,48,21] [(22,25),(25,37)] d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨(22,25),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(25,37),by decide,fun _ => Iff.rfl⟩
  have result := Reuse27ChildB.last (plus l z d) (Reuse27ChildB.link hp orient incl fit)
  have b2 : plus l z d 2 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b3 : plus l z d 3 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j2.mp (eq.mp a))
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b5 : plus l z d 5 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b8 : plus l z d 8 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
  have b9 : plus l z d 9 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 8 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b12 : plus l z d 12 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j3.mp (eq.mp a))
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b27 : plus l z d 27 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 27 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 26 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b91 : plus l z d 91 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 91 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 26 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j5.mpr trivial)
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  exact block27ChildB (plus l z d) result b2 b3 b4 b5 b8 b9 b12 b15 b27 b29 b51 b76 b91 b102 b112


namespace Q7.VReach.Reuse27ChildC
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54494462076) (leaf 88521223381137)) (leaf 69825498701903)) (.fork (.fork (leaf 54532587) (leaf 55417431)) (leaf 14844950634499))) (.fork (.fork (.fork (leaf 53582199) (leaf 1010224360840251973481186525208)) (leaf 4563499)) (.fork (leaf 120409073868827) (leaf 454113813233)))) :=
  ⟨⟨⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 473846227747) (leaf 476799378221)) (leaf 460154348287)) (.fork (.fork (leaf 130307497500845) (leaf 679)) (leaf 443643552467))) (.fork (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (leaf 66524279136309)) (.fork (leaf 56351433) (leaf 62129454243913)))) :=
  ⟨⟨⟨⟨(incC true 28 56 10 (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58219437) (leaf 132503030833297)) (leaf 132505178579089)) (.fork (.fork (leaf 50467438656) (leaf 68723570810925)) (leaf 55794309))) (.fork (.fork (.fork (leaf 46440415236) (leaf 42686259806)) (leaf 1049828770395719859609753681960)) (.fork (leaf 130) (leaf 57662313)))) :=
  ⟨⟨⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,(monoC true 17 6 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 127008827564131) (leaf 4424081)) (leaf 58383297)) (.fork (.fork (leaf 56924943) (leaf 4407719)) (leaf 54680061))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 35738221977645)) (leaf 767577834835439090877182820374)) (.fork (leaf 464718308107) (leaf 44)))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58022805) (leaf 30239724216359)) (leaf 53689057392)) (.fork (.fork (leaf 50064736314) (leaf 101716973658265)) (leaf 56515293))) (.fork (.fork (.fork (leaf 432904823479) (leaf 940910596906454227163330347068)) (leaf 133606435217507)) (.fork (leaf 138001528610971) (leaf 125909316427875)))) :=
  ⟨⟨⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,(monoC true 21 6 (by decide))⟩⟩,⟨⟨⟨(incC true 1 2 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 139105067163771) (leaf 470624609051)) (leaf 139100905971885)) (.fork (.fork (leaf 56548065) (leaf 787387293610801321311109234718)) (leaf 452503003883))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 57731273482279)) (leaf 40132468775)) (.fork (leaf 55630449) (leaf 132507057627309)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 226) (leaf 69823350956087)) (leaf 4506001)) (.fork (.fork (leaf 50601672770) (leaf 134702322327605)) (leaf 54876693))) (.fork (.fork (.fork (leaf 85214097530899) (leaf 65427854778423)) (leaf 445254361817)) (.fork (leaf 56908557) (leaf 767577832769376733023948816406)))) :=
  ⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 48185458718) (leaf 4424105)) (leaf 641)) (.fork (leaf 470893077275) (leaf 4456873))) (.fork (.fork (.fork (leaf 442032743119) (leaf 106115288703129)) (leaf 41743278143)) (.fork (leaf 955748349207967563039883952259) (leaf 911196409186092210184163819568)))) :=
  ⟨⟨⟨⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 7 14 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 476933612333) (leaf 732911281978543932467369525284)) (leaf 51004375112)) (.fork (.fork (leaf 54712833) (leaf 66527500754985)) (leaf 133605898084451))) (.fork (.fork (.fork (leaf 53221707) (leaf 51809779796)) (leaf 129207986053219)) (.fork (leaf 138005018271867) (leaf 133605897822307)))) :=
  ⟨⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 3 3 (by decide)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57465681) (leaf 473711993635)) (leaf 466194883345)) (.fork (.fork (leaf 56367819) (leaf 4235779)) (leaf 72020360585219))) (.fork (.fork (.fork (leaf 4465183) (leaf 467537224469)) (leaf 5014110)) (.fork (leaf 55990941) (leaf 70926889525345)))) :=
  ⟨⟨⟨⟨(monoC true 26 9 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 448207512287)) (leaf 990405230067978467210733617168)) (.fork (.fork (leaf 455858856691) (leaf 124807791796355)) (leaf 55433817))) (.fork (.fork (.fork (leaf 1105924) (leaf 51944013910)) (leaf 48856629288)) (.fork (leaf 139105067032699) (leaf 141304358510783)))) :=
  ⟨⟨⟨⟨(limitC h true),(incC true 11 22 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 440556167885) (leaf 4489617)) (leaf 472369652513)) (.fork (leaf 56892171) (leaf 54319569))) (.fork (.fork (.fork (leaf 172) (leaf 70926889590881)) (leaf 58384695)) (.fork (leaf 4432411) (leaf 140204578857083)))) :=
  ⟨⟨⟨⟨(incC true 6 13 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 97318524526737)) (leaf 114912724066449)) (.fork (.fork (leaf 452637237995) (leaf 1158785629216065251710269030484)) (leaf 56154801))) (.fork (.fork (.fork (leaf 46843117578) (leaf 68726792233005)) (leaf 1109271653573446052925511303232)) (.fork (leaf 85218258280467) (leaf 124805778268291)))) :=
  ⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 19 6 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 57072417)) (leaf 58384719)) (.fork (.fork (leaf 464852542219) (leaf 96218475782191)) (leaf 55040553))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 68727597867061)) (leaf 56628540153895)) (.fork (leaf 452771472107) (leaf 140204578398331)))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(endC h 38 true (by decide))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,(monoC true 13 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 250) (leaf 460288582399)) (leaf 4522433)) (.fork (.fork (leaf 125906229502117) (leaf 141304358969537)) (leaf 54516201))) (.fork (.fork (.fork (leaf 26) (leaf 58384765)) (leaf 4489665)) (.fork (leaf 56711925) (leaf 140200686117039)))) :=
  ⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,(monoC true 10 5 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 120407194820635) (leaf 767577834835412069279418597398)) (leaf 569)) (.fork (leaf 53286355050) (leaf 445120127705))) (.fork (.fork (.fork (leaf 53762445) (leaf 56695539)) (leaf 599)) (.fork (leaf 827006209981051255601953816590) (leaf 68727060930605)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 6 3 (by decide)),(monoC true 22 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 88521357598865)) (leaf 69826572574823)) (.fork (.fork (leaf 443777786579) (leaf 107213323526147)) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 53401953) (leaf 117110136316053)) (leaf 4538755)) (.fork (leaf 138004481400955) (leaf 5021876)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57645927) (leaf 58006419)) (leaf 52615184480)) (.fork (.fork (leaf 56187573) (leaf 4211007)) (leaf 48453926946))) (.fork (.fork (.fork (leaf 4440493) (leaf 139105066262651)) (leaf 5021748)) (.fork (leaf 56171187) (leaf 62129856897103)))) :=
  ⟨⟨⟨⟨(monoC true 27 9 (by decide)),(monoC true 29 9 (by decide))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58399683) (leaf 97318390276241)) (leaf 42951385169)) (.fork (.fork (leaf 454248047345) (leaf 124808731320451)) (leaf 55614063))) (.fork (.fork (.fork (leaf 9328181252) (leaf 136903762043033)) (leaf 99517413531813)) (.fork (leaf 2) (leaf 140204578660475)))) :=
  ⟨⟨⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 16 6 (by decide))⟩⟩,⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124801482793059) (leaf 4473219)) (leaf 58203051)) (.fork (leaf 57105189) (leaf 54499815))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 35737953558581)) (leaf 69826975162423)) (.fork (leaf 4424129) (leaf 140204578791547)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 30 10 (by decide))⟩,⟨(monoC true 24 9 (by decide)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 473980461859) (leaf 29140078370853)) (leaf 38521659407)) (.fork (.fork (leaf 55073325) (leaf 4424149)) (leaf 56335047))) (.fork (.fork (.fork (leaf 52642485) (leaf 68725987057741)) (leaf 138004481663099)) (.fork (leaf 124801751244899) (leaf 124806046703747)))) :=
  ⟨⟨⟨⟨(incC true 28 56 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 20 6 (by decide))⟩⟩,⟨⟨⟨(incC true 0 1 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 467805692693) (leaf 57252663)) (leaf 140204713140347)) (.fork (.fork (leaf 57269049) (leaf 653673445696395303623195672580)) (leaf 55237185))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 58384761)) (leaf 56628540203047)) (.fork (leaf 55450203) (leaf 448073278175)))) :=
  ⟨⟨⟨⟨(incC true 24 49 9 (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)) (by decide +kernel))⟩,(monoC true 14 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(incC true 11 22 5 (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 98) (leaf 58384681)) (leaf 4530727)) (.fork (.fork (leaf 56007327) (leaf 4473337)) (leaf 54696447))) (.fork (.fork (.fork (leaf 154) (leaf 66528440279095)) (leaf 4497955)) (.fork (leaf 56728311) (leaf 49259331630)))) :=
  ⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 19 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 11 5 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 48051224604) (leaf 35738356211759)) (leaf 575)) (.fork (leaf 52212482138) (leaf 5014111))) (.fork (.fork (.fork (leaf 53959077) (leaf 56875785)) (leaf 623)) (.fork (leaf 80814775779332) (leaf 62126769446957)))) :=
  ⟨⟨⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 4 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53823291506) (leaf 62129454243881)) (leaf 51407077454)) (.fork (.fork (leaf 54893079) (leaf 35737416605737)) (leaf 138005018534011))) (.fork (.fork (.fork (leaf 434515632827) (leaf 68727329169461)) (leaf 129207851573347)) (.fork (leaf 139105066770555) (leaf 129207851311203)))) :=
  ⟨⟨⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57285435) (leaf 57629541)) (leaf 54628696190)) (.fork (.fork (leaf 467671458581) (leaf 4227337)) (leaf 54155709))) (.fork (.fork (.fork (leaf 4456897) (leaf 931005867666333557036501762104)) (leaf 4972590)) (.fork (leaf 55810695) (leaf 130303738617901)))) :=
  ⟨⟨⟨⟨(monoC true 25 9 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 8 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 70926889394241)) (leaf 990414902064898750246514917392)) (.fork (.fork (leaf 55827081) (leaf 1247920940039705221736103870584)) (leaf 55056939))) (.fork (.fork (.fork (leaf 133) (leaf 65427854876711)) (leaf 4473257)) (.fork (leaf 57088803) (leaf 31339772813353)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4407707)) (leaf 38118957065)) (.fork (leaf 464584073995) (leaf 54139323))) (.fork (.fork (.fork (leaf 87421711769627) (leaf 101716972740661)) (leaf 475457037097)) (.fork (leaf 4407683) (leaf 137997233135739)))) :=
  ⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 7 (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58039191) (leaf 97318389293101)) (leaf 114912858316945)) (.fork (.fork (leaf 55253571) (leaf 134702322065461)) (leaf 55974555))) (.fork (.fork (.fork (leaf 46574649350) (leaf 5218380)) (leaf 141304224751809)) (.fork (leaf 72022508068867) (leaf 124805644050563)))) :=
  ⟨⟨⟨⟨(monoC true 29 11 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(monoC true 18 6 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 52883652708) (leaf 4489627)) (leaf 478410187567)) (.fork (.fork (leaf 470758843163) (leaf 1044890913106887354177939357734)) (leaf 54860307))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 136901614280857)) (leaf 767577834835439091427274276886)) (.fork (leaf 455724622579) (leaf 58384753)))) :=
  ⟨⟨⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(monoC true 12 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 122) (leaf 466329117457)) (leaf 457201197817)) (.fork (.fork (leaf 125909316690019) (leaf 45501833335)) (leaf 54335955))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 461630923525)) (leaf 54225993848)) (.fork (leaf 56531679) (leaf 911196409186092210184164016208)))) :=
  ⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 120407060602907) (leaf 4473241)) (leaf 4555235)) (.fork (leaf 138001260044443) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 54352341) (leaf 455590388467)) (leaf 28039358603267)) (.fork (leaf 56630151028807) (leaf 1015176725534081272640691126410)))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(incC true 16 32 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54494462076) (leaf 88521223381137)) (leaf 69825498701903)) (.fork (.fork (leaf 54532587) (leaf 55417431)) (leaf 14844950634499))) (.fork (.fork (.fork (leaf 53582199) (leaf 1010224360840251973481186525208)) (leaf 4563499)) (.fork (leaf 120409073868827) (leaf 454113813233)))) (.fork (.fork (.fork (.fork (leaf 473846227747) (leaf 476799378221)) (leaf 460154348287)) (.fork (.fork (leaf 130307497500845) (leaf 679)) (leaf 443643552467))) (.fork (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (leaf 66524279136309)) (.fork (leaf 56351433) (leaf 62129454243913))))) (.fork (.fork (.fork (.fork (.fork (leaf 58219437) (leaf 132503030833297)) (leaf 132505178579089)) (.fork (.fork (leaf 50467438656) (leaf 68723570810925)) (leaf 55794309))) (.fork (.fork (.fork (leaf 46440415236) (leaf 42686259806)) (leaf 1049828770395719859609753681960)) (.fork (leaf 130) (leaf 57662313)))) (.fork (.fork (.fork (.fork (leaf 127008827564131) (leaf 4424081)) (leaf 58383297)) (.fork (.fork (leaf 56924943) (leaf 4407719)) (leaf 54680061))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 35738221977645)) (leaf 767577834835439090877182820374)) (.fork (leaf 464718308107) (leaf 44)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58022805) (leaf 30239724216359)) (leaf 53689057392)) (.fork (.fork (leaf 50064736314) (leaf 101716973658265)) (leaf 56515293))) (.fork (.fork (.fork (leaf 432904823479) (leaf 940910596906454227163330347068)) (leaf 133606435217507)) (.fork (leaf 138001528610971) (leaf 125909316427875)))) (.fork (.fork (.fork (.fork (leaf 139105067163771) (leaf 470624609051)) (leaf 139100905971885)) (.fork (.fork (leaf 56548065) (leaf 787387293610801321311109234718)) (leaf 452503003883))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 57731273482279)) (leaf 40132468775)) (.fork (leaf 55630449) (leaf 132507057627309))))) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 69823350956087)) (leaf 4506001)) (.fork (.fork (leaf 50601672770) (leaf 134702322327605)) (leaf 54876693))) (.fork (.fork (.fork (leaf 85214097530899) (leaf 65427854778423)) (leaf 445254361817)) (.fork (leaf 56908557) (leaf 767577832769376733023948816406)))) (.fork (.fork (.fork (.fork (leaf 48185458718) (leaf 4424105)) (leaf 641)) (.fork (leaf 470893077275) (leaf 4456873))) (.fork (.fork (.fork (leaf 442032743119) (leaf 106115288703129)) (leaf 41743278143)) (.fork (leaf 955748349207967563039883952259) (leaf 911196409186092210184163819568))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 476933612333) (leaf 732911281978543932467369525284)) (leaf 51004375112)) (.fork (.fork (leaf 54712833) (leaf 66527500754985)) (leaf 133605898084451))) (.fork (.fork (.fork (leaf 53221707) (leaf 51809779796)) (leaf 129207986053219)) (.fork (leaf 138005018271867) (leaf 133605897822307)))) (.fork (.fork (.fork (.fork (leaf 57465681) (leaf 473711993635)) (leaf 466194883345)) (.fork (.fork (leaf 56367819) (leaf 4235779)) (leaf 72020360585219))) (.fork (.fork (.fork (leaf 4465183) (leaf 467537224469)) (leaf 5014110)) (.fork (leaf 55990941) (leaf 70926889525345))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 448207512287)) (leaf 990405230067978467210733617168)) (.fork (.fork (leaf 455858856691) (leaf 124807791796355)) (leaf 55433817))) (.fork (.fork (.fork (leaf 1105924) (leaf 51944013910)) (leaf 48856629288)) (.fork (leaf 139105067032699) (leaf 141304358510783)))) (.fork (.fork (.fork (.fork (leaf 440556167885) (leaf 4489617)) (leaf 472369652513)) (.fork (leaf 56892171) (leaf 54319569))) (.fork (.fork (.fork (leaf 172) (leaf 70926889590881)) (leaf 58384695)) (.fork (leaf 4432411) (leaf 140204578857083)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 97318524526737)) (leaf 114912724066449)) (.fork (.fork (leaf 452637237995) (leaf 1158785629216065251710269030484)) (leaf 56154801))) (.fork (.fork (.fork (leaf 46843117578) (leaf 68726792233005)) (leaf 1109271653573446052925511303232)) (.fork (leaf 85218258280467) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 57072417)) (leaf 58384719)) (.fork (.fork (leaf 464852542219) (leaf 96218475782191)) (leaf 55040553))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 68727597867061)) (leaf 56628540153895)) (.fork (leaf 452771472107) (leaf 140204578398331))))) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 460288582399)) (leaf 4522433)) (.fork (.fork (leaf 125906229502117) (leaf 141304358969537)) (leaf 54516201))) (.fork (.fork (.fork (leaf 26) (leaf 58384765)) (leaf 4489665)) (.fork (leaf 56711925) (leaf 140200686117039)))) (.fork (.fork (.fork (.fork (leaf 120407194820635) (leaf 767577834835412069279418597398)) (leaf 569)) (.fork (leaf 53286355050) (leaf 445120127705))) (.fork (.fork (.fork (leaf 53762445) (leaf 56695539)) (leaf 599)) (.fork (leaf 827006209981051255601953816590) (leaf 68727060930605)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 88521357598865)) (leaf 69826572574823)) (.fork (.fork (leaf 443777786579) (leaf 107213323526147)) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 53401953) (leaf 117110136316053)) (leaf 4538755)) (.fork (leaf 138004481400955) (leaf 5021876)))) (.fork (.fork (.fork (.fork (leaf 57645927) (leaf 58006419)) (leaf 52615184480)) (.fork (.fork (leaf 56187573) (leaf 4211007)) (leaf 48453926946))) (.fork (.fork (.fork (leaf 4440493) (leaf 139105066262651)) (leaf 5021748)) (.fork (leaf 56171187) (leaf 62129856897103))))) (.fork (.fork (.fork (.fork (.fork (leaf 58399683) (leaf 97318390276241)) (leaf 42951385169)) (.fork (.fork (leaf 454248047345) (leaf 124808731320451)) (leaf 55614063))) (.fork (.fork (.fork (leaf 9328181252) (leaf 136903762043033)) (leaf 99517413531813)) (.fork (leaf 2) (leaf 140204578660475)))) (.fork (.fork (.fork (.fork (leaf 124801482793059) (leaf 4473219)) (leaf 58203051)) (.fork (leaf 57105189) (leaf 54499815))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 35737953558581)) (leaf 69826975162423)) (.fork (leaf 4424129) (leaf 140204578791547)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 473980461859) (leaf 29140078370853)) (leaf 38521659407)) (.fork (.fork (leaf 55073325) (leaf 4424149)) (leaf 56335047))) (.fork (.fork (.fork (leaf 52642485) (leaf 68725987057741)) (leaf 138004481663099)) (.fork (leaf 124801751244899) (leaf 124806046703747)))) (.fork (.fork (.fork (.fork (leaf 467805692693) (leaf 57252663)) (leaf 140204713140347)) (.fork (.fork (leaf 57269049) (leaf 653673445696395303623195672580)) (leaf 55237185))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 58384761)) (leaf 56628540203047)) (.fork (leaf 55450203) (leaf 448073278175))))) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 58384681)) (leaf 4530727)) (.fork (.fork (leaf 56007327) (leaf 4473337)) (leaf 54696447))) (.fork (.fork (.fork (leaf 154) (leaf 66528440279095)) (leaf 4497955)) (.fork (leaf 56728311) (leaf 49259331630)))) (.fork (.fork (.fork (.fork (leaf 48051224604) (leaf 35738356211759)) (leaf 575)) (.fork (leaf 52212482138) (leaf 5014111))) (.fork (.fork (.fork (leaf 53959077) (leaf 56875785)) (leaf 623)) (.fork (leaf 80814775779332) (leaf 62126769446957))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53823291506) (leaf 62129454243881)) (leaf 51407077454)) (.fork (.fork (leaf 54893079) (leaf 35737416605737)) (leaf 138005018534011))) (.fork (.fork (.fork (leaf 434515632827) (leaf 68727329169461)) (leaf 129207851573347)) (.fork (leaf 139105066770555) (leaf 129207851311203)))) (.fork (.fork (.fork (.fork (leaf 57285435) (leaf 57629541)) (leaf 54628696190)) (.fork (.fork (leaf 467671458581) (leaf 4227337)) (leaf 54155709))) (.fork (.fork (.fork (leaf 4456897) (leaf 931005867666333557036501762104)) (leaf 4972590)) (.fork (leaf 55810695) (leaf 130303738617901))))) (.fork (.fork (.fork (.fork (.fork (leaf 124802288115811) (leaf 70926889394241)) (leaf 990414902064898750246514917392)) (.fork (.fork (leaf 55827081) (leaf 1247920940039705221736103870584)) (leaf 55056939))) (.fork (.fork (.fork (leaf 133) (leaf 65427854876711)) (leaf 4473257)) (.fork (leaf 57088803) (leaf 31339772813353)))) (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4407707)) (leaf 38118957065)) (.fork (leaf 464584073995) (leaf 54139323))) (.fork (.fork (.fork (leaf 87421711769627) (leaf 101716972740661)) (leaf 475457037097)) (.fork (leaf 4407683) (leaf 137997233135739)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58039191) (leaf 97318389293101)) (leaf 114912858316945)) (.fork (.fork (leaf 55253571) (leaf 134702322065461)) (leaf 55974555))) (.fork (.fork (.fork (leaf 46574649350) (leaf 5218380)) (leaf 141304224751809)) (.fork (leaf 72022508068867) (leaf 124805644050563)))) (.fork (.fork (.fork (.fork (leaf 52883652708) (leaf 4489627)) (leaf 478410187567)) (.fork (.fork (leaf 470758843163) (leaf 1044890913106887354177939357734)) (leaf 54860307))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 136901614280857)) (leaf 767577834835439091427274276886)) (.fork (leaf 455724622579) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 466329117457)) (leaf 457201197817)) (.fork (.fork (leaf 125909316690019) (leaf 45501833335)) (leaf 54335955))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 461630923525)) (leaf 54225993848)) (.fork (leaf 56531679) (leaf 911196409186092210184164016208)))) (.fork (.fork (.fork (.fork (leaf 120407060602907) (leaf 4473241)) (leaf 4555235)) (.fork (leaf 138001260044443) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 54352341) (leaf 455590388467)) (leaf 28039358603267)) (.fork (leaf 56630151028807) (leaf 1015176725534081272640691126410)))))))))
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨bLLLLL h ori sub fit,bLLLLR h ori sub fit⟩,⟨bLLLRL h ori sub fit,bLLLRR h ori sub fit⟩⟩,⟨⟨bLLRLL h ori sub fit,bLLRLR h ori sub fit⟩,⟨bLLRRL h ori sub fit,bLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRLLL h ori sub fit,bLRLLR h ori sub fit⟩,⟨bLRLRL h ori sub fit,bLRLRR h ori sub fit⟩⟩,⟨⟨bLRRLL h ori sub fit,bLRRLR h ori sub fit⟩,⟨bLRRRL h ori sub fit,bLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLLLL h ori sub fit,bRLLLR h ori sub fit⟩,⟨bRLLRL h ori sub fit,bRLLRR h ori sub fit⟩⟩,⟨⟨bRLRLL h ori sub fit,bRLRLR h ori sub fit⟩,⟨bRLRRL h ori sub fit,bRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRLLL h ori sub fit,bRRLLR h ori sub fit⟩,⟨bRRLRL h ori sub fit,bRRLRR h ori sub fit⟩⟩,⟨⟨bRRRLL h ori sub fit,bRRRLR h ori sub fit⟩,⟨bRRRRL h ori sub fit,bRRRRR h ori sub fit⟩⟩⟩⟩⟩
def a0 : List Nat := [15478957985202535,65244656589678738485326519599501,65244617904052510817192929001889,10527067988155872847974754390098634680748212650,7961989875542820998430720447,4482702081246836204291052836931378479560,8374038944112958460182233616,20329804591215003466467595618549024040673494226559959607,8424820134080619172470555209,36843586135371226507474952517360113680515790,1440057932051524200116767943914621858487538117230313217893983858291475377981721890419997253167899655755889271762232677433571147234745932010850225393632088]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 345 (Replay.Compact.unpack 512 345 5096846181981385070796372536386123211486302322729313603846470827048575026606879155144263093879089507958507307681169459781911227320393323351763133211552660248647619565449071843475005098700476209459114667802835313828055398882323667222165733988835923273867876939125642886638528530858294074298450206243484268297476923047527247851806251049567212143618749678231590466336386586572834398357272038069026761520134509437367459541993740411999159453424468217612883613871168904976162106153008482796121799725002092253634735771560060440038407407730659741889355673857251990681261150909592858192437608139506898487788499298713072499147281373797701278813946929391533363484522780936872707951760932946130962245663476961521808023751176563921246580524572142665144938763717026440051658648769119910413330426480697299812189965832815407080410457566410207232811758502488108462129302482010621745597881795703774136749633584281108444540250345580986986193151004804069030962644861424829519815699323835831346792928060487506969522949404930500363329715751531465417059098215098567085903500729551788826483502606668097434792545915391018775334027249005531243571647373578278556826016417620680257824702279439171216902481358415569615186136103064237218265125539579569230258669875691439994714503870513859440715835584110485384942949566684639648499370400518026273781472596448802634461670718887245549950500527600739794863117216621275485635979580950542759673946263318215103440356625825377674776961901837443800490044885265033349475910550678057005846917873675488836153435880134119888587863953887375150671665552740816656775992738056725015903088634133436722597975925161683015967982116935353932528384380311791735285763288036601739796232220369152826898997549121254036840042506142236958305064137446064779748964032152844928767150701844207961778705055141626763707685242391078192984032591373331848208656905728199830710291983042087479694781963217251351121820498829384672569277373760381327043714678083832117119690786561493936222832839254901618152026884996455059926072357586429299646273678698076485121070058782596302821222597592432522487715588186025007216168798106044600330562282630952003388960353710521011755112680342201649754225869434381056707941611573177071945493383883249876405515917721680520698875045719956199470885536430633912084887081368723815722059435458044051931242837090357887400499992760443492276799114456782172229569947233192681595720170074273839591362254228184425739022692479457215618864276872722205423707377263379509967400003794962907802179137549073199188959924330519409006687143954156372143676955937533921508604018108086794483323599176785285748032527500375177190211038603072042150579116715484766753836432096329753907707210004811123999587303426)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3500586869666879738483658369258942454084430577831493111877037598325748294517981057734804340,66769604081021369028705112949636,20054936,35819107545393274594966244132243455116771984449,3431447878819893741837577901017162520353397452375717289556967178522951935077260236693833033,4737923105930256614989938848033773159768]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 857 (Replay.Compact.unpack 512 857 77459205604128416330672539971218223192406224777660550164296366485213447841271698186195690656323087765299926890833629544003333273411744644473699823059174943966105624426428973520258515132205450715641396649046276427943427379003093275404524562731126915685057325198433345656516536972171091242107393202290825047720311408946384089840096307493386153313510193961448382682518033290112759711524704195523921795927738064649280310403856029053456964652252493880711486163537552305274019308490800198263365600083791228352165632930505953091168874500603499141817339893302139239785646115237796306894680271977139865054847874103577153676222739310261072120215112708395582999354863652332126842036466502176642059650455906635369376803625330080767467084288326008193456170067515794513745840123106145443145819001481757700200766056220073205998913804198755006829459956137068129616862685260785648721090832047549107780950992904188663825843557529403217839121359211343006190584040953772861036589332468883310806629858203839734083272515720484839319097892274092378068295982753115568877862686124736895781984853517975874952661493142273637273502986749359882179751937907531601261556983950457613287787495666816973061447836388594608923092487765062525321629007718929849875549003947126891428037408665766183081004768683056710518580478329266360888784142351573551472626580023344961172744253071471134224865183954114387566549683425434505334027755574093905508801644653218320953745112184347950879585812876654154379958492611547367879252072826182647817933646413994133433520428811411913757691204171679130189769546012267071070550500046949473256309220254951081121757101436781984815892981596090317116205415982741509654578097268435402456197797812349798450499180510589391946549753858217814146081263054078141291906439760405162150011607085812758128145542529490469740485751485423296081512278014022430351867956970521849088563802910929498435847473884834291998091296237048926864015546380629843010050066066493979073143917774173669423342509333658064632880609508731542136156611193948518727064376471317762436529677080722325653999656219507171368892975040373312582955596423453748847832469840683815946760944391535532017099975497682919612376988586498248294802786849138772817353178654503495433955769413303976539159383877557413750197479134060406488211488587392254131562015572793547717875297434719924991806752038271723513584521959558081862011391291303873489840900502966746489997097755878521863932142162492150489107017887200200388329440299987938934861725462715277656375227788351551948645679960427603560575651808013986031082729095257132236744510303232510401359876556522844492120939783054004304926782278365097259975957524477181568952068522118941333127961)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [501803283931073205941091110246907250042,4356123420768174975282654703343104373589380,272509427239331576296920789703825950089,24500067396782919779681419634168585983790078294904871056820391649772887730376149542483614014506575,78930366642119813078917341454211790778388722255447,4372449652835111344466524593827292846884613,581634766912236457451623944267024233516034209091087473096982687259427990028178955315624011850110666269620407304045170905974590,130396372967309619174711088132002516881780708444341047302126394494002642036521784117330094033665752136614545240]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 1369 (Replay.Compact.unpack 512 1369 179453711199367165415289193900894829899377671599397310453844117999981212926374050521336485327024625427982320877590481805824525632169597932627684058600371257278377119619047218688400478091465935689446433199997893209901872613542097011151213206415808023049521801158792158363412612680952840115957903734033576222262366974373719257624639168389608601105001571016991518375023095040120730763113714744903839559787361668174154344330955956608526174099158540541023160605986499967205482043382180292189837694540194986980151431793412721802754239170030562107570710764911431698225803792782642021196918696052191890160635584909462131777969810838158901294189175040255496444021935139801970284125562799986076745108006485478889457141970244949908675705827314403224929347439319371394707886798806390620308425584520277996700646491906460892933520777638877857000435312441014091551361493114191364914949973860806146743236260485284794347842545028715927968632629628326135794643916853105009468783600059441582471090278321956403982393361126418186987189442137932564514907145201633940585208556892792283416990494316218956160189276431453090833172823405306979617131049737151789189864951260984949257736956845337367068373686900685626978743796964921328437622370834529825634761849243705061806303616337463465043517052349231212345626641735042883592427713109642889970819127235367281493812595834117649372550401173834573636017515468816752813296378921859516563550614171631453355600852855409468534577855760270791521323751971047185125431001384262336426254897862395453709078120735130965783313855914302341130239489364210736145235833098197327375733597553765305365075093534131528761010130551887859486249361853253218042462774870690146433233397433792571039665937489169441156131155744208800453448437449738245167588956635495265133500549168738065154755714788641146363339021975698540829840685414502864847813757994765905739055619691016345698487324546533057191009830613285219051454591767208381437193363378973375008166949754947099313442061209536260393789799970921991281034430553755314465727969346010387493294130748541656801766813291952489617821098066456138411201876189538307556373455554993354849841902868475511699808516344063219532542298390043063172546700363519794887788732924524348019972337058134525990054964977013785754603460754183270348051610441756706692436734878766370571489959350021816370438228319109709672354816709522367651625768456336824019298679335918343725668335594675155995866355773435963330489412285944131943764952077762263796145898761205646541014746881409834055021973941143696822767877946782159977461910897805129761149574794279796125172589636673980584611284097996858840222216542993739397564663406440736497056056146455659558209192393)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3019851394127833162542616185113761860532449241056246975766096704047036,15965120094071067037117800755056607455703203580979376123828406201561273497653935977821545325047660513724760]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 1881 (Replay.Compact.unpack 512 1881 143129918624690466933707430411205932177502905458791993687668579703319416743368173704871584609369984406184909123009551775429440258251779848700312578427702604869351097731567740250752257145753807149646825515212549959596182500312183460497272711308790267231840855900352953061257541362364853539343609970621953307836244360782179598086206414186539978033122963333091006327290477970997275935026907642660954510713708590118287863566526651467165905663515532991071930737410180558011486175116883535410987777397980192602779214294393754866051270365781591925340510944327370813439315803730573034694434142214765414949863863634291129891288704960953386134575520353195645864002507906903266839826646605005826473238072935805483789351659669181170177576427540150624837878529196110200910415199722943122725774883036308591290076069987635903829404319925881053658691961190558572701218853923650812328183276471492663830188517206785925451648952409927428617291073513330541782572672821198158984509586325255289242247618017683550030643422549787267837341665156550700620840565686931526807642199455263809951480745661869638391232724986562071234009526722079004315403804416108999693049471098565644716247968601116012464369787728518148718139499764995461989946074709381016462172556941940400070869219915274749941758258316224761714351281220389609902338176391849572753066994174906944958986514347507147309500871354636973228501030326962887840695787312455153646807390798070770963804854142197143234420522064444971989996248846506190533319376849381749385527802415358723628087201419893204739708733696998418825069799589399968053314351383358600871643009512312503075798908441213387009633502142473036506696610869060292595553335151688037018493821916207727380368074293563123516515958036647272980349695976847092675515769751247461813713348068236852838311490205176687163538204450908438105500307371849086400026203647782323068680631536502824409951871157899133666643610141851933015277657698733685727350991505405905110733992686034637619192493915909655640550089005865261194809744528325489633795733351244479425451026674845000255765485166426179306196525659458374396509407224969755113793168261178292858288071586358635615659881073525255677613026865406567065328526267023363572865451882032183801625639377548361702614426546150767601089258666221729352973028505608288106442245195137751915206875875273165163125119273299286315369528361849710781464310375248678759416850462301418368018131723895336437010923363051897668039196481035113446365517500557357801404765415227059543393304409346560095839940109116728556979160848551222497631143478027661872188579912270497286963844185911306867490505639263170093491027363207184980132259909293944073934802131853965708492836)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [368634203090419310823068652229691713782316181179012351236128246125]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 21 s4 2393 (Replay.Compact.unpack 21 2393 942939662117560049948580746604051026785975482458767852723033647753540590790749154949210077872083346522125)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
set_option maxHeartbeats 2000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 26959998089174186064530758568272063729384980530789149215925035664976 := by
  have h := step4 (step3 (step2 (step1 (step0 (init c))))) 2413
  rw [show get s5 2413 = 26959998089174186064530758568272063729384980530789149215925035664976 by decide +kernel] at h
  exact h
end Reuse27ChildC
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27ChildC {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27ChildC (f : Nat → Bool) (h : Replay.Sat f 26959998089174186064530758568272063729384980530789149215925035664976)
    (b2 : f 2 = false)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b5 : f 5 = false)
    (b8 : f 8 = false)
    (b9 : f 9 = true)
    (b12 : f 12 = false)
    (b15 : f 15 = false)
    (b27 : f 27 = true)
    (b29 : f 29 = false)
    (b51 : f 51 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = true)
    (b91 : f 91 = false)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 26959998089174186064530758568272063729384980530789149215925035664976 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (26959998089174186064530758568272063729384980530789149215925035664976 : Nat).testBit z.val → z.val=4 ∨ z.val=6 ∨ z.val=9 ∨ z.val=10 ∨ z.val=16 ∨ z.val=19 ∨ z.val=24 ∨ z.val=30 ∨ z.val=55 ∨ z.val=58 ∨ z.val=103 ∨ z.val=145 ∨ z.val=153 ∨ z.val=182 ∨ z.val=205 ∨ z.val=224 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b5,b8,b9,b12,b15,b27,b29,b51,b72,b76,b91,b102,b112] at ok
set_option maxHeartbeats 2000000 in
theorem U60WholeTop.caseChildC : U60WholeChild2.H3 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  have incl : [0,60,12,48,21] ⊆ d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> decide
  have hp : Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      (incl ((show CertV.ports ⊆ [0,60,12,48,21] by decide) hx))⟩
  have fit : Fit [0,60,12,48,21] [(22,25),(25,37)] d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨(22,25),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(25,37),by decide,fun _ => Iff.rfl⟩
  have result := Reuse27ChildC.last (plus l z d) (Reuse27ChildC.link hp orient incl fit)
  have b2 : plus l z d 2 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
  have b3 : plus l z d 3 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j2.mp (eq.mp a))
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b5 : plus l z d 5 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b8 : plus l z d 8 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
  have b9 : plus l z d 9 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 8 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b12 : plus l z d 12 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j3.mp (eq.mp a))
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b27 : plus l z d 27 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 27 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 26 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b72 : plus l z d 72 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b91 : plus l z d 91 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 91 = true ↔ (∃ i,(z i).2.val=26 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 26 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j5.mpr trivial)
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  exact block27ChildC (plus l z d) result b2 b3 b4 b5 b8 b9 b12 b15 b27 b29 b51 b72 b76 b91 b102 b112


namespace Q7.VReach.Reuse27ChildD
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem b {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (leaf 38655893521) (leaf 577)) :=
  ⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩
def s0 : Store := (.fork (leaf 38655893521) (leaf 577))
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  b h ori sub fit
def a0 : List Nat := [38923698178]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 1 s0 2 (Replay.Compact.unpack 1 2 1)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
set_option maxHeartbeats 2000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 44601490397061246283071436545296723012091904 := by
  have h := step0 (init c) 2
  rw [show get s1 2 = 44601490397061246283071436545296723012091904 by decide +kernel] at h
  exact h
end Reuse27ChildD
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27ChildD {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27ChildD (f : Nat → Bool) (h : Replay.Sat f 44601490397061246283071436545296723012091904)
    (b8 : f 8 = true)
    (b72 : f 72 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 44601490397061246283071436545296723012091904 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (44601490397061246283071436545296723012091904 : Nat).testBit z.val → z.val=17 ∨ z.val=145 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl <;> simp [b8,b72] at ok
set_option maxHeartbeats 2000000 in
theorem U60WholeTop.caseChildD : U60WholeChild2.H4 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  have incl : [0,60,12,48,21] ⊆ d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> decide
  have hp : Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      (incl ((show CertV.ports ⊆ [0,60,12,48,21] by decide) hx))⟩
  have fit : Fit [0,60,12,48,21] [(22,25),(25,37)] d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨(22,25),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(25,37),by decide,fun _ => Iff.rfl⟩
  have result := Reuse27ChildD.last (plus l z d) (Reuse27ChildD.link hp orient incl fit)
  have b8 : plus l z d 8 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
  have b72 : plus l z d 72 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
  exact block27ChildD (plus l z d) result b8 b72


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := U60WholeTop.main U60WholeTop.caseTopA (U60WholeChild2.main U60WholeTop.caseChildA U60WholeTop.caseChildB U60WholeTop.caseChildC U60WholeTop.caseChildD) U60WholeTop.caseTopC U60WholeTop.caseTopD
