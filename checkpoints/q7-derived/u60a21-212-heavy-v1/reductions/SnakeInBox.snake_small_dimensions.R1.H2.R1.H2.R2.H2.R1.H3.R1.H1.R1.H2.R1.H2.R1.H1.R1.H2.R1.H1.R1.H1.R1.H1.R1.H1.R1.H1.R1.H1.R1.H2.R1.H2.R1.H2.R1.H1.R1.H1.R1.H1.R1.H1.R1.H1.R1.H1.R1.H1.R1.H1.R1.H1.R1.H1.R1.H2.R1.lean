import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) ↔ True) →
(seen 28 0 ↔ False) →
(seen 16 0 ↔ False) →
(seen 22 1 ↔ False) →
(seen 16 1 ↔ False) →
(seen 28 1 ↔ False) →
(seen 52 0 ↔ False) →
(seen 37 1 ↔ True) →
(seen 37 0 ↔ True) →
(seen 11 1 ↔ True) →
(seen 32 0 ↔ False) →
(seen 52 1 ↔ False) →
(seen 55 1 ↔ False) →
(seen 15 1 ↔ False) →
(seen 3 1 ↔ False) →
(seen 56 1 ↔ False) →
(seen 44 0 ↔ False) →
(seen 23 0 ↔ False) →
(seen 35 0 ↔ False) →
(seen 56 0 ↔ False) →
(seen 35 1 ↔ True) →
(seen 63 0 ↔ False) →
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
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → ((∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) ↔ False) →
((∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) ↔ True) →
(seen 28 0 ↔ False) →
(seen 16 0 ↔ False) →
(seen 22 1 ↔ False) →
(seen 16 1 ↔ False) →
(seen 28 1 ↔ False) →
(seen 52 0 ↔ False) →
(seen 37 1 ↔ True) →
(seen 37 0 ↔ True) →
(seen 11 1 ↔ True) →
(seen 32 0 ↔ False) →
(seen 52 1 ↔ False) →
(seen 55 1 ↔ False) →
(seen 15 1 ↔ False) →
(seen 3 1 ↔ False) →
(seen 56 1 ↔ False) →
(seen 44 0 ↔ False) →
(seen 23 0 ↔ False) →
(seen 35 0 ↔ False) →
(seen 56 0 ↔ False) →
(seen 35 1 ↔ True) →
(seen 63 0 ↔ True) →
False
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B d mem z inj adj ends l holes seen dbl _s _n orient f51 f4 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19
  by_cases e : _s 63 0
  · exact B d mem z inj adj ends l holes seen dbl orient f51 f4 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 (Iff.intro (fun _ => True.intro) (fun _ => e))
  · exact A d mem z inj adj ends l holes seen dbl orient f51 f4 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 (Iff.intro e (fun h => False.elim h))
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
