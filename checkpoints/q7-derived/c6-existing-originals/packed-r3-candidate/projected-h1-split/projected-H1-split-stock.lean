import Lean
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 let g := f
 ∀ m ∈ ([102090218006732679851279382669469133731510428610747356825124872,2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304,15548854365574325763698851885310453185865078665601888367882480391004207051523351431176,1803057496749367575745481244338017829200383256967360479001190537814863824904,24244236490998733803790410208548933523811846388342456328,5803157023750564986029780100651979873248407093325,662247732249915130834586356385012797448] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H1_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 let g := f
 ∀ m ∈ ([102090218006732679851279382669469133731510428610747356825124872,2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304,15548854365574325763698851885310453185865078665601888367882480391004207051523351431176,1803057496749367575745481244338017829200383256967360479001190537814863824904,24244236490998733803790410208548933523811846388342456328,5803157023750564986029780100651979873248407093325 ] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 let g := f
 ∀ m ∈ ([662247732249915130834586356385012797448 ] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3.H1 := by
  intro a b z w d h
  dsimp only
  intro m hm
  have split : ∀ q ∈ ([102090218006732679851279382669469133731510428610747356825124872,2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304,15548854365574325763698851885310453185865078665601888367882480391004207051523351431176,1803057496749367575745481244338017829200383256967360479001190537814863824904,24244236490998733803790410208548933523811846388342456328,5803157023750564986029780100651979873248407093325,662247732249915130834586356385012797448] : List Nat), q ∈ ([102090218006732679851279382669469133731510428610747356825124872,2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304,15548854365574325763698851885310453185865078665601888367882480391004207051523351431176,1803057496749367575745481244338017829200383256967360479001190537814863824904,24244236490998733803790410208548933523811846388342456328,5803157023750564986029780100651979873248407093325] : List Nat) ∨ q ∈ ([662247732249915130834586356385012797448] : List Nat) := by decide +kernel
  rcases split m hm with ha|hb
  · exact a z w d h m ha
  · exact b z w d h m hb
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H1_R1

#print axioms OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H1_R1.main
