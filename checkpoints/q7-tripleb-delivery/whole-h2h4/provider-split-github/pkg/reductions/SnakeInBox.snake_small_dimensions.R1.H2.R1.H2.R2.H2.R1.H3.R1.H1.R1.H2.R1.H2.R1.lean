import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → False
def H2 : Prop :=
¬ ∃ p : Fin 52 → Fin 7 → Bool, ((Function.Injective p ∧
      ∀ i j, (∃ a, p i a ≠ p j a ∧ ∀ b, b ≠ a → p i b = p j b) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    (∀ a, p 0 a = false) ∧
    (∀ a, (List.ofFn fun i : Fin 51 => (p i.castSucc, p i.succ)).countP
      (fun t => t.1 a != t.2 a) = if a = 1 then 9 else 7) ∧
    (∀ a, p (Fin.last 51) a = true) ∧
    (∀ a : Fin 7,
      let sw := fun i : Fin 7 => if i = 0 then a else if i = a then 0 else i
      let q := fun (i : Fin 52) (j : Fin 6) => p i (sw j.succ)
      let port := fun u : Fin 6 → Bool => ∃ i j, p i a ≠ p j a ∧ q i = u ∧ q j = u
      let edge := fun u v : Fin 6 → Bool =>
        ∃ i, u i ≠ v i ∧ ∀ j, j ≠ i → u j = v j
      let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ z, edge u z ∧ edge v z
      ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ v ≠ w)) ∧
  ∀ (a : Fin 7) (g : (Fin 6 → Bool) → Fin 64) (r : Bool), Function.Injective g →
  (∀ x y,[1,2,4,8,16,32].contains ((g x).val ^^^ (g y).val) ↔ ∃ i,x i ≠ y i ∧ ∀ j,j≠i → x j=y j) →
  let z := fun i : Fin 52 =>
    let x := p (if r then ⟨51-i.val,by omega⟩ else i)
    (x a,g (fun j => x (if j.succ=a then 0 else j.succ)))
  ∀ ls ∈ ([[0,36,40,48,33,31,34],[0,60,12,48,21,22,25],[0,60,12,48,21,25,37]] : List (List Nat)), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x,x ∈ (ls:List Nat) ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 let seen := fun x (b : Nat) => ∃ i,(z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
 let N := [1,2,4,8,16,32]
 (∀ x ∈ N, seen x 1 → ∃ y ∈ N, y<x ∧ seen y 0) → False
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  rintro ban rest ⟨p,h,prior⟩
  apply rest
  refine ⟨p,h,?_⟩
  intro a g r inj adj v ls mem
  rcases List.mem_cons.mp mem with e|e
  · subst ls;exact prior a g r inj adj
  exact ban ls e v
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
