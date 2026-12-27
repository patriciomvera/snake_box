import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=0 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=12 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=12 ∧ (z i).1=(z 0).1) ↔ False) →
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
((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=0 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=12 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=12 ∧ (z i).1=(z 0).1) ↔ True) →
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
((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=0 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=12 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=12 ∧ (z i).1=(z 0).1) ↔ False) →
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
((∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) ↔ False) →
((∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=0 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=0 ∧ (z i).1=(z 0).1) ↔ True) →
((∃ i,(z i).2.val=12 ∧ (z i).1≠(z 0).1) ↔ True) →
((∃ i,(z i).2.val=12 ∧ (z i).1=(z 0).1) ↔ True) →
False
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro A B C D d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21
  by_cases e0 : (∃ i,(z i).2.val=12 ∧ (z i).1≠(z 0).1)
  · by_cases e1 : (∃ i,(z i).2.val=12 ∧ (z i).1=(z 0).1)
    · exact D d mem z inj adj ends l holes seen dbl orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 (by simp only [e0, iff_true, iff_false]) (by simp only [e1, iff_true, iff_false])
    · exact C d mem z inj adj ends l holes seen dbl orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 (by simp only [e0, iff_true, iff_false]) (by simp only [e1, iff_true, iff_false])
  · by_cases e1 : (∃ i,(z i).2.val=12 ∧ (z i).1=(z 0).1)
    · exact B d mem z inj adj ends l holes seen dbl orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 (by simp only [e0, iff_true, iff_false]) (by simp only [e1, iff_true, iff_false])
    · exact A d mem z inj adj ends l holes seen dbl orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 (by simp only [e0, iff_true, iff_false]) (by simp only [e1, iff_true, iff_false])
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
