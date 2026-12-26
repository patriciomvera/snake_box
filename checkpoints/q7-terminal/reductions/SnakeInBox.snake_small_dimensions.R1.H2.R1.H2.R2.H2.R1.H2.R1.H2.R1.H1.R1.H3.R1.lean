import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
 ([0,12,48,21] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 (f 2 → ¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 39 → ¬f 44 → f 48 → f 63 → ¬f 66 → f 67 → ¬f 68 → f 72 → f 100 → f 103 → ¬f 127 → False) ∧ (f 2 → f 12 → f 20 → ¬f 28 → f 52 → ¬f 56 → f 60 → f 67 → ¬f 69 → f 72 → ¬f 73 → ¬f 81 → ¬f 84 → f 106 → f 112 → ¬f 116 → f 126 → False) ∧ (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 39 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → False) ∧ (¬f 12 → f 39 → ¬f 48 → ¬f 52 → f 56 → f 60 → ¬f 68 → ¬f 69 → f 72 → ¬f 73 → ¬f 81 → f 100 → f 112 → ¬f 124 → f 126 → False) ∧ (¬f 18 → f 20 → ¬f 32 → ¬f 36 → f 38 → f 39 → f 48 → ¬f 56 → f 67 → f 72 → ¬f 90 → f 96 → f 100 → ¬f 103 → f 106 → False) ∧ (f 12 → ¬f 28 → ¬f 38 → ¬f 39 → ¬f 48 → ¬f 52 → f 56 → f 60 → f 72 → ¬f 84 → f 103 → ¬f 112 → ¬f 124 → f 126 → False) ∧ (¬f 16 → ¬f 20 → ¬f 32 → ¬f 36 → ¬f 44 → f 48 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → ¬f 73 → f 96 → f 100 → False) ∧ (f 2 → ¬f 10 → f 12 → ¬f 18 → f 20 → ¬f 28 → f 42 → f 52 → ¬f 56 → f 60 → f 72 → ¬f 84 → f 112 → f 140 → False) ∧ (¬f 28 → ¬f 38 → ¬f 39 → ¬f 48 → ¬f 52 → f 60 → f 72 → ¬f 84 → f 103 → f 112 → ¬f 124 → f 126 → False)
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
 ([0,12,48,21] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 (f 12 → ¬f 28 → ¬f 36 → f 52 → f 56 → f 60 → ¬f 81 → ¬f 84 → ¬f 106 → f 112 → ¬f 116 → ¬f 124 → f 126 → False) ∧ (¬f 5 → ¬f 16 → ¬f 20 → ¬f 36 → ¬f 39 → ¬f 44 → f 48 → f 56 → ¬f 68 → f 72 → f 100 → f 103 → f 127 → False) ∧ (f 12 → ¬f 28 → f 52 → ¬f 56 → f 60 → f 67 → ¬f 68 → ¬f 69 → f 72 → ¬f 73 → f 84 → ¬f 116 → f 126 → False) ∧ (¬f 28 → ¬f 36 → f 52 → f 56 → f 60 → ¬f 81 → ¬f 84 → f 106 → f 112 → ¬f 116 → ¬f 124 → f 126 → False) ∧ (¬f 12 → f 36 → f 39 → ¬f 48 → ¬f 52 → f 56 → f 60 → f 72 → f 112 → ¬f 124 → f 126 → False) ∧ (¬f 20 → ¬f 36 → f 48 → f 56 → f 63 → ¬f 64 → f 66 → ¬f 68 → f 72 → f 100 → f 103 → False) ∧ (f 2 → ¬f 4 → f 20 → ¬f 28 → f 32 → ¬f 36 → f 48 → ¬f 56 → ¬f 64 → f 67 → f 72 → False) ∧ (f 2 → ¬f 16 → f 39 → ¬f 56 → f 60 → f 90 → ¬f 99 → f 100 → ¬f 102 → ¬f 112 → False) ∧ (¬f 2 → f 12 → f 39 → ¬f 52 → f 56 → f 60 → ¬f 64 → f 66 → f 112 → f 126 → False) ∧ (f 2 → f 20 → ¬f 36 → f 48 → ¬f 56 → f 60 → ¬f 84 → f 90 → f 99 → f 126 → False) ∧ (¬f 28 → ¬f 38 → ¬f 39 → ¬f 52 → f 60 → ¬f 72 → ¬f 84 → ¬f 124 → f 126 → False) ∧ (f 2 → f 12 → f 39 → ¬f 48 → ¬f 52 → f 60 → f 112 → f 126 → False)
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,21] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 (f 12 → f 39 → ¬f 48 → ¬f 52 → f 56 → f 60 → ¬f 112 → ¬f 124 → f 126 → False) ∧ (¬f 36 → f 52 → f 56 → f 60 → f 84 → ¬f 116 → ¬f 124 → f 126 → False) ∧ (¬f 36 → f 67 → f 72 → f 100 → f 103 → f 106 → ¬f 116 → False) ∧ (f 2 → ¬f 4 → f 12 → ¬f 18 → f 38 → ¬f 56 → ¬f 106 → False) ∧ (f 68 → ¬f 69 → f 72 → ¬f 73 → ¬f 81 → f 84 → False) ∧ (f 16 → f 48 → ¬f 56 → f 60 → f 90 → f 126 → False) ∧ (¬f 38 → f 52 → f 60 → ¬f 84 → ¬f 102 → False) ∧ (¬f 36 → ¬f 56 → f 72 → f 96 → f 102 → False) ∧ (¬f 12 → f 52 → f 56 → f 60 → ¬f 84 → False) ∧ (f 52 → f 56 → f 60 → f 72 → f 81 → False) ∧ (¬f 20 → ¬f 66 → ¬f 67 → ¬f 84 → False) ∧ (f 32 → f 64 → ¬f 112 → ¬f 124 → False) ∧ (¬f 12 → f 68 → ¬f 73 → f 100 → False) ∧ (f 16 → ¬f 20 → f 48 → ¬f 84 → False) ∧ (¬f 20 → ¬f 36 → f 68 → f 72 → False) ∧ (f 18 → f 20 → f 52 → f 60 → False) ∧ (f 10 → f 12 → f 42 → f 67 → False) ∧ (¬f 56 → ¬f 106 → ¬f 140 → False) ∧ (¬f 42 → ¬f 56 → ¬f 106 → False) ∧ (¬f 48 → ¬f 56 → ¬f 112 → False) ∧ (¬f 12 → ¬f 48 → ¬f 112 → False) ∧ (¬f 20 → ¬f 63 → ¬f 127 → False) ∧ (¬f 20 → ¬f 72 → ¬f 84 → False) ∧ (¬f 32 → ¬f 56 → ¬f 96 → False) ∧ (f 124 → False)
def H4 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,21] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 (¬f 20 → ¬f 56 → ¬f 84 → False) ∧ (¬f 20 → ¬f 48 → ¬f 84 → False) ∧ (¬f 20 → ¬f 32 → ¬f 96 → False) ∧ (f 28 → ¬f 84 → f 112 → False) ∧ (f 38 → ¬f 39 → ¬f 52 → False) ∧ (f 28 → ¬f 39 → ¬f 52 → False) ∧ (¬f 39 → ¬f 52 → f 84 → False) ∧ (f 52 → f 60 → f 116 → False) ∧ (f 28 → ¬f 56 → f 72 → False) ∧ (f 36 → f 52 → f 56 → False) ∧ (f 20 → f 56 → f 60 → False) ∧ (f 51 → f 56 → f 60 → False) ∧ (f 50 → f 52 → f 56 → False) ∧ (f 52 → f 56 → f 64 → False) ∧ (f 20 → f 36 → f 52 → False) ∧ (f 28 → f 32 → f 60 → False) ∧ (f 12 → f 44 → f 48 → False) ∧ (f 4 → f 12 → f 20 → False) ∧ (¬f 36 → ¬f 100 → False) ∧ (¬f 39 → ¬f 103 → False) ∧ (¬f 56 → ¬f 67 → False) ∧ (¬f 56 → ¬f 72 → False) ∧ (¬f 12 → ¬f 56 → False) ∧ (¬f 12 → ¬f 72 → False) ∧ (¬f 72 → f 81 → False) ∧ (¬f 2 → ¬f 66 → False) ∧ (¬f 2 → ¬f 56 → False) ∧ (¬f 56 → f 81 → False) ∧ (¬f 56 → f 69 → False) ∧ (¬f 56 → f 73 → False) ∧ (¬f 12 → f 81 → False) ∧ (¬f 12 → f 69 → False) ∧ (¬f 12 → f 73 → False) ∧ (f 48 → ¬f 52 → False) ∧ (¬f 20 → f 69 → False) ∧ (¬f 20 → f 73 → False) ∧ (¬f 2 → f 64 → False) ∧ (f 5 → ¬f 20 → False) ∧ (¬f 126 → False) ∧ (¬f 60 → False)
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro g0 g1 g2 g3 ex
  obtain ⟨z,w,d,h⟩ := ex
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
  obtain ⟨p5987677,p5985377,p5988201,p5966424,p5986476,p5951523,p5987412,p5985773,p5950979⟩ := g0 z w d h
  obtain ⟨p5985754,p5987554,p5985347,p5985425,p5967153,p5987635,p5988246,p5894006,p5966046,p5893973,p5949652,p5963958⟩ := g1 z w d h
  obtain ⟨p5957423,p5984087,p2885784,p5897449,p2158268,p5893970,p5893403,p5986208,p5968361,p5968355,p1429094,p5893335,p5707381,p1927780,p5747690,p5968350,p5968474,p5894025,p5893109,p5893118,p5893120,p5985828,p4961986,p5893100,p5915570⟩ := g2 z w d h
  obtain ⟨p5893101,p5985794,p5985818,p5947517,p5947522,p5947635,p5949396,p2886443,p5941343,p5968386,p5985798,p5985800,p5985802,p5985804,p5985806,p5985810,p5985814,p2233023,p5445493,p5819733,p5820656,p5893102,p5893116,p5893135,p4962000,p5760893,p5782395,p5893099,p5893103,p5893107,p5893130,p5893133,p5893236,p5942653,p5985821,p5985824,p5775640,p5985822,p5917716,p5915572⟩ := g3 z w d h
  have p5947503 : (f 28 → ¬f 56 → False) := fun u0 u1 => p5893102 u1 (fun t => p5941343 u0 u1 t)
  have p5949653 : (¬f 28 → ¬f 39 → ¬f 52 → f 60 → ¬f 72 → ¬f 84 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5949652 u0 (fun t => p5947522 t u1 u2) u1 u2 u3 u4 u5 u6 u7
  have p5949654 : (¬f 39 → ¬f 52 → f 60 → ¬f 72 → ¬f 84 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5949653 (fun t => p5947635 t u0 u1) u0 u1 u2 u3 u4 u5 u6
  have p5949655 : (¬f 39 → ¬f 52 → f 60 → ¬f 72 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p5949654 u0 u1 u2 u3 (fun t => p5949396 u0 u1 t) u4 u5
  have p5949656 : (¬f 39 → ¬f 52 → f 60 → ¬f 72 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p5917716 (fun t => p5949655 u0 u1 u2 u3 u4 t)
  have p5949657 : (¬f 39 → ¬f 52 → f 60 → ¬f 72 → False) := fun u0 u1 u2 u3 => p5949656 u0 u1 u2 u3 (fun t => p5915570 t)
  have p5949658 : (¬f 39 → ¬f 52 → ¬f 72 → False) := fun u0 u1 u2 => p5915572 (fun t => p5949657 u0 u1 t u2)
  have p5950980 : (¬f 28 → ¬f 38 → ¬f 39 → ¬f 52 → f 60 → f 72 → ¬f 84 → f 103 → f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5950979 u0 u1 u2 (fun t => p5942653 t u3) u3 u4 u5 u6 u7 u8 u9 u10
  have p5950981 : (¬f 28 → ¬f 38 → ¬f 39 → ¬f 52 → f 60 → f 72 → ¬f 84 → f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5819733 u2 (fun t => p5950980 u0 u1 u2 u3 u4 u5 u6 t u7 u8 u9)
  have p5950982 : (¬f 28 → ¬f 39 → ¬f 52 → f 60 → f 72 → ¬f 84 → f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5950981 u0 (fun t => p5947522 t u1 u2) u1 u2 u3 u4 u5 u6 u7 u8
  have p5950983 : (¬f 39 → ¬f 52 → f 60 → f 72 → ¬f 84 → f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5950982 (fun t => p5947635 t u0 u1) u0 u1 u2 u3 u4 u5 u6 u7
  have p5950984 : (¬f 39 → ¬f 52 → f 60 → f 72 → f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5950983 u0 u1 u2 u3 (fun t => p5949396 u0 u1 t) u4 u5 u6
  have p5950985 : (¬f 39 → ¬f 52 → f 60 → f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p5949658 u0 u1 (fun t => p5950984 u0 u1 u2 t u3 u4 u5)
  have p5950986 : (¬f 39 → ¬f 52 → f 60 → f 112 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p5917716 (fun t => p5950985 u0 u1 u2 u3 u4 t)
  have p5950987 : (¬f 39 → ¬f 52 → f 112 → ¬f 124 → False) := fun u0 u1 u2 u3 => p5915572 (fun t => p5950986 u0 u1 t u2 u3)
  have p5950988 : (¬f 39 → ¬f 52 → f 112 → False) := fun u0 u1 u2 => p5950987 u0 u1 u2 (fun t => p5915570 t)
  have p5951524 : (¬f 28 → ¬f 38 → ¬f 39 → ¬f 48 → ¬f 52 → f 56 → f 60 → f 72 → ¬f 84 → f 103 → ¬f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p5893120 (fun t => p5951523 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u3 u10
  have p5951525 : (¬f 28 → ¬f 38 → ¬f 39 → ¬f 48 → ¬f 52 → f 60 → f 72 → ¬f 84 → f 103 → ¬f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p5893118 u3 (fun t => p5951524 u0 u1 u2 u3 u4 t u5 u6 u7 u8 u9 u10 u11) u9
  have p5951526 : (¬f 28 → ¬f 38 → ¬f 39 → ¬f 48 → ¬f 52 → f 60 → f 72 → ¬f 84 → f 103 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5951525 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p5950988 u2 u4 t) u9 u10
  have p5951527 : (¬f 28 → ¬f 38 → ¬f 39 → ¬f 48 → ¬f 52 → f 60 → ¬f 84 → f 103 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5949658 u2 u4 (fun t => p5951526 u0 u1 u2 u3 u4 u5 t u6 u7 u8 u9)
  have p5951528 : (¬f 28 → ¬f 38 → ¬f 39 → ¬f 48 → ¬f 52 → f 60 → f 103 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5951527 u0 u1 u2 u3 u4 u5 (fun t => p5949396 u2 u4 t) u6 u7 u8
  have p5951529 : (¬f 38 → ¬f 39 → ¬f 48 → ¬f 52 → f 60 → f 103 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5951528 (fun t => p5947635 t u1 u3) u0 u1 u2 u3 u4 u5 u6 u7
  have p5951530 : (¬f 39 → ¬f 48 → ¬f 52 → f 60 → f 103 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5951529 (fun t => p5947522 t u0 u2) u0 u1 u2 u3 u4 u5 u6
  have p5951531 : (¬f 39 → ¬f 48 → ¬f 52 → f 60 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p5819733 u0 (fun t => p5951530 u0 u1 u2 u3 t u4 u5)
  have p5951532 : (¬f 39 → ¬f 52 → f 60 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 => p5951531 u0 (fun t => p5942653 t u1) u1 u2 u3 u4
  have p5951533 : (¬f 39 → ¬f 52 → f 60 → ¬f 124 → False) := fun u0 u1 u2 u3 => p5917716 (fun t => p5951532 u0 u1 u2 u3 t)
  have p5951534 : (¬f 39 → ¬f 52 → ¬f 124 → False) := fun u0 u1 u2 => p5915572 (fun t => p5951533 u0 u1 t u2)
  have p5951535 : (¬f 39 → ¬f 52 → False) := fun u0 u1 => p5951534 u0 u1 (fun t => p5915570 t)
  have p5957424 : (f 39 → ¬f 48 → ¬f 52 → f 56 → f 60 → ¬f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5893120 (fun t => p5957423 t u0 u1 u2 u3 u4 u5 u6 u7) u1 u5
  have p5957425 : (f 39 → ¬f 48 → ¬f 52 → f 60 → ¬f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5893118 u1 (fun t => p5957424 u0 u1 u2 t u3 u4 u5 u6) u4
  have p5957426 : (f 39 → ¬f 52 → f 60 → ¬f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p5957425 u0 (fun t => p5942653 t u1) u1 u2 u3 u4 u5
  have p5957427 : (¬f 52 → f 60 → ¬f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 => p5951535 (fun t => p5957426 t u0 u1 u2 u3 u4) u0
  have p5957428 : (¬f 52 → f 60 → ¬f 112 → ¬f 124 → False) := fun u0 u1 u2 u3 => p5917716 (fun t => p5957427 u0 u1 u2 u3 t)
  have p5957429 : (¬f 52 → ¬f 112 → ¬f 124 → False) := fun u0 u1 u2 => p5915572 (fun t => p5957428 u0 t u1 u2)
  have p5957430 : (¬f 52 → ¬f 112 → False) := fun u0 u1 => p5957429 u0 u1 (fun t => p5915570 t)
  have p5963959 : (f 2 → f 12 → f 39 → ¬f 52 → f 60 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5963958 u0 u1 u2 (fun t => p5942653 t u3) u3 u4 u5 u6
  have p5963960 : (f 2 → f 12 → ¬f 52 → f 60 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p5951535 (fun t => p5963959 u0 u1 t u2 u3 u4 u5) u2
  have p5963961 : (f 2 → f 12 → ¬f 52 → f 60 → f 126 → False) := fun u0 u1 u2 u3 u4 => p5957430 u2 (fun t => p5963960 u0 u1 u2 u3 t u4)
  have p5963962 : (f 2 → f 12 → ¬f 52 → f 126 → False) := fun u0 u1 u2 u3 => p5915572 (fun t => p5963961 u0 u1 u2 t u3)
  have p5963963 : (f 2 → f 12 → ¬f 52 → False) := fun u0 u1 u2 => p5917716 (fun t => p5963962 u0 u1 u2 t)
  have p5966047 : (¬f 2 → f 12 → f 39 → ¬f 52 → f 60 → ¬f 64 → f 66 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5782395 u0 (fun t => p5966046 u0 u1 u2 u3 t u4 u5 u6 u7 u8)
  have p5966048 : (¬f 2 → f 12 → f 39 → ¬f 52 → f 60 → f 66 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5966047 u0 u1 u2 u3 u4 (fun t => p5775640 u0 t) u5 u6 u7
  have p5966049 : (¬f 2 → f 12 → f 39 → ¬f 52 → f 60 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5760893 u0 (fun t => p5966048 u0 u1 u2 u3 u4 t u5 u6)
  have p5966050 : (f 12 → f 39 → ¬f 52 → f 60 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p5966049 (fun t => p5963963 t u0 u2) u0 u1 u2 u3 u4 u5
  have p5966051 : (f 12 → ¬f 52 → f 60 → f 112 → f 126 → False) := fun u0 u1 u2 u3 u4 => p5951535 (fun t => p5966050 u0 t u1 u2 u3 u4) u1
  have p5966052 : (f 12 → ¬f 52 → f 60 → f 126 → False) := fun u0 u1 u2 u3 => p5957430 u1 (fun t => p5966051 u0 u1 u2 t u3)
  have p5966053 : (f 12 → ¬f 52 → f 60 → False) := fun u0 u1 u2 => p5917716 (fun t => p5966052 u0 u1 u2 t)
  have p5966054 : (f 12 → ¬f 52 → False) := fun u0 u1 => p5915572 (fun t => p5966053 u0 u1 t)
  have p5966425 : (¬f 12 → f 39 → ¬f 48 → ¬f 52 → f 56 → f 60 → ¬f 69 → f 72 → ¬f 73 → ¬f 81 → f 100 → f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p5966424 u0 u1 u2 u3 u4 u5 (fun t => p5707381 u0 t u8 u10) u6 u7 u8 u9 u10 u11 u12 u13
  have p5966426 : (¬f 12 → f 39 → ¬f 52 → f 56 → f 60 → ¬f 69 → f 72 → ¬f 73 → ¬f 81 → f 100 → f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p5966425 u0 u1 (fun t => p5942653 t u2) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p5966427 : (¬f 12 → ¬f 52 → f 56 → f 60 → ¬f 69 → f 72 → ¬f 73 → ¬f 81 → f 100 → f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p5951535 (fun t => p5966426 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11) u1
  have p5966428 : (¬f 12 → ¬f 52 → f 56 → f 60 → ¬f 69 → f 72 → ¬f 73 → ¬f 81 → f 100 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5957430 u1 (fun t => p5966427 u0 u1 u2 u3 u4 u5 u6 u7 u8 t u9 u10)
  have p5966429 : (¬f 12 → ¬f 52 → f 56 → f 60 → ¬f 69 → f 72 → ¬f 73 → f 100 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5966428 u0 u1 u2 u3 u4 u5 u6 (fun t => p5893130 u0 t) u7 u8 u9
  have p5966430 : (¬f 12 → ¬f 52 → f 56 → f 60 → f 72 → ¬f 73 → f 100 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5966429 u0 u1 u2 u3 (fun t => p5893133 u0 t) u4 u5 u6 u7 u8
  have p5966431 : (¬f 12 → ¬f 52 → f 56 → f 60 → ¬f 73 → f 100 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5893135 u0 (fun t => p5966430 u0 u1 u2 u3 t u4 u5 u6 u7)
  have p5966432 : (¬f 12 → ¬f 52 → f 56 → f 60 → f 100 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5966431 u0 u1 u2 u3 (fun t => p5893236 u0 t) u4 u5 u6
  have p5966433 : (¬f 12 → ¬f 52 → f 60 → f 100 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p5893116 u0 (fun t => p5966432 u0 u1 t u2 u3 u4 u5)
  have p5966434 : (¬f 52 → f 60 → f 100 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 => p5966433 (fun t => p5966054 t u0) u0 u1 u2 u3 u4
  have p5966435 : (¬f 52 → f 60 → f 100 → ¬f 124 → False) := fun u0 u1 u2 u3 => p5917716 (fun t => p5966434 u0 u1 u2 u3 t)
  have p5966436 : (¬f 52 → f 100 → ¬f 124 → False) := fun u0 u1 u2 => p5915572 (fun t => p5966435 u0 t u1 u2)
  have p5966437 : (¬f 52 → f 100 → False) := fun u0 u1 => p5966436 u0 u1 (fun t => p5915570 t)
  have p5967154 : (¬f 12 → f 39 → ¬f 48 → ¬f 52 → f 56 → f 60 → f 72 → ¬f 100 → f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5445493 (fun t => p5967153 u0 t u1 u2 u3 u4 u5 u6 u8 u9 u10) u7
  have p5967155 : (¬f 12 → f 39 → ¬f 48 → ¬f 52 → f 56 → f 60 → f 72 → f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5967154 u0 u1 u2 u3 u4 u5 u6 (fun t => p5966437 u3 t) u7 u8 u9
  have p5967156 : (¬f 12 → f 39 → ¬f 48 → ¬f 52 → f 60 → f 72 → f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5893116 u0 (fun t => p5967155 u0 u1 u2 u3 t u4 u5 u6 u7 u8)
  have p5967157 : (¬f 12 → f 39 → ¬f 48 → ¬f 52 → f 60 → f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5893135 u0 (fun t => p5967156 u0 u1 u2 u3 u4 t u5 u6 u7)
  have p5967158 : (f 39 → ¬f 48 → ¬f 52 → f 60 → f 112 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5967157 (fun t => p5966054 t u2) u0 u1 u2 u3 u4 u5 u6
  have p5967159 : (f 39 → ¬f 48 → ¬f 52 → f 60 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p5957430 u2 (fun t => p5967158 u0 u1 u2 u3 t u4 u5)
  have p5967160 : (¬f 48 → ¬f 52 → f 60 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 => p5951535 (fun t => p5967159 t u0 u1 u2 u3 u4) u1
  have p5967161 : (¬f 52 → f 60 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 => p5967160 (fun t => p5942653 t u0) u0 u1 u2 u3
  have p5967162 : (¬f 52 → f 60 → ¬f 124 → False) := fun u0 u1 u2 => p5917716 (fun t => p5967161 u0 u1 u2 t)
  have p5967163 : (¬f 52 → ¬f 124 → False) := fun u0 u1 => p5915572 (fun t => p5967162 u0 t u1)
  have p5967164 : (¬f 52 → False) := fun u0 => p5967163 u0 (fun t => p5915570 t)
  have p5967165 : (f 52 → f 116 → False) := fun u0 u1 => p5915572 (fun t => p2886443 u0 t u1)
  have p5967166 : (f 116 → False) := fun u0 => p5967164 (fun t => p5967165 t u0)
  have p5968351 : (f 18 → f 20 → f 60 → False) := fun u0 u1 u2 => p5967164 (fun t => p5968350 u0 u1 t u2)
  have p5968352 : (f 18 → f 20 → False) := fun u0 u1 => p5915572 (fun t => p5968351 u0 u1 t)
  have p5968356 : (f 52 → f 60 → f 72 → f 81 → False) := fun u0 u1 u2 u3 => p5893099 (fun t => p5968355 u0 t u1 u2 u3) u3
  have p5968357 : (f 60 → f 72 → f 81 → False) := fun u0 u1 u2 => p5967164 (fun t => p5968356 t u0 u1 u2)
  have p5968358 : (f 72 → f 81 → False) := fun u0 u1 => p5915572 (fun t => p5968357 t u0 u1)
  have p5968359 : (f 81 → False) := fun u0 => p4962000 (fun t => p5968358 t u0) u0
  have p5968362 : (¬f 12 → f 52 → f 60 → ¬f 84 → False) := fun u0 u1 u2 u3 => p5893116 u0 (fun t => p5968361 u0 u1 t u2 u3)
  have p5968363 : (¬f 12 → f 60 → ¬f 84 → False) := fun u0 u1 u2 => p5967164 (fun t => p5968362 u0 t u1 u2)
  have p5968364 : (¬f 12 → ¬f 84 → False) := fun u0 u1 => p5915572 (fun t => p5968363 u0 t u1)
  have p5968387 : (f 36 → f 56 → False) := fun u0 u1 => p5967164 (fun t => p5968386 u0 t u1)
  have p5968608 : (¬f 4 → f 12 → ¬f 18 → f 38 → ¬f 56 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 => p5782395 (fun t => p5897449 t u0 u1 u2 u3 u4 u5) u4
  have p5984088 : (f 52 → f 56 → f 60 → f 84 → ¬f 116 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5984087 (fun t => p5968387 t u1) u0 u1 u2 u3 u4 u5 u6
  have p5984089 : (f 52 → f 56 → f 84 → ¬f 116 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p5915572 (fun t => p5984088 u0 u1 t u2 u3 u4 u5)
  have p5984090 : (f 52 → f 56 → f 84 → ¬f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p5917716 (fun t => p5984089 u0 u1 u2 u3 u4 t)
  have p5984091 : (f 52 → f 56 → f 84 → ¬f 116 → False) := fun u0 u1 u2 u3 => p5984090 u0 u1 u2 u3 (fun t => p5915570 t)
  have p5984092 : (f 52 → f 56 → f 84 → False) := fun u0 u1 u2 => p5984091 u0 u1 u2 (fun t => p5967166 t)
  have p5984093 : (f 56 → f 84 → False) := fun u0 u1 => p5967164 (fun t => p5984092 t u0 u1)
  have p5985348 : (f 12 → ¬f 28 → f 52 → ¬f 56 → f 60 → f 67 → ¬f 69 → f 72 → ¬f 73 → ¬f 81 → f 84 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p5985347 u0 u1 u2 u3 u4 u5 (fun t => p2158268 t u6 u7 u8 u9 u10) u6 u7 u8 u10 u11 u12
  have p5985349 : (f 12 → f 52 → ¬f 56 → f 60 → f 67 → ¬f 69 → f 72 → ¬f 73 → ¬f 81 → f 84 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p5985348 u0 (fun t => p5947503 t u2) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p5985350 : (f 12 → f 52 → ¬f 56 → f 60 → ¬f 69 → f 72 → ¬f 73 → ¬f 81 → f 84 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5820656 u2 (fun t => p5985349 u0 u1 u2 u3 t u4 u5 u6 u7 u8 u9 u10)
  have p5985351 : (f 52 → ¬f 56 → f 60 → ¬f 69 → f 72 → ¬f 73 → ¬f 81 → f 84 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5893116 (fun t => p5985350 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9) u1
  have p5985352 : (f 52 → ¬f 56 → f 60 → ¬f 69 → f 72 → ¬f 81 → f 84 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5985351 u0 u1 u2 u3 u4 (fun t => p5893107 u1 t) u5 u6 u7 u8
  have p5985353 : (f 52 → ¬f 56 → f 60 → f 72 → ¬f 81 → f 84 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5985352 u0 u1 u2 (fun t => p5893103 u1 t) u3 u4 u5 u6 u7
  have p5985354 : (f 52 → ¬f 56 → f 60 → ¬f 81 → f 84 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5893102 u1 (fun t => p5985353 u0 u1 u2 t u3 u4 u5 u6)
  have p5985355 : (f 52 → f 60 → ¬f 81 → f 84 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p5985354 u0 (fun t => p5984093 t u3) u1 u2 u3 u4 u5
  have p5985356 : (f 52 → ¬f 81 → f 84 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 => p5915572 (fun t => p5985355 u0 t u1 u2 u3 u4)
  have p5985357 : (f 52 → ¬f 81 → f 84 → ¬f 116 → False) := fun u0 u1 u2 u3 => p5917716 (fun t => p5985356 u0 u1 u2 u3 t)
  have p5985358 : (f 52 → ¬f 81 → f 84 → False) := fun u0 u1 u2 => p5985357 u0 u1 u2 (fun t => p5967166 t)
  have p5985359 : (¬f 81 → f 84 → False) := fun u0 u1 => p5967164 (fun t => p5985358 t u0 u1)
  have p5985360 : (f 84 → False) := fun u0 => p5985359 (fun t => p5968359 t) u0
  have p5985362 : (¬f 12 → False) := fun u0 => p5968364 u0 (fun t => p5985360 t)
  have p5985378 : (f 2 → f 12 → ¬f 28 → f 52 → ¬f 56 → f 60 → f 67 → ¬f 69 → f 72 → ¬f 73 → ¬f 81 → ¬f 84 → f 106 → f 112 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p5893101 (fun t => p5985377 u0 u1 t u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15) u4 u11
  have p5985379 : (f 12 → ¬f 28 → f 52 → ¬f 56 → f 60 → f 67 → ¬f 69 → f 72 → ¬f 73 → ¬f 81 → ¬f 84 → f 106 → f 112 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p5782395 (fun t => p5985378 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14) u3
  have p5985380 : (f 12 → ¬f 28 → f 52 → ¬f 56 → f 60 → ¬f 69 → f 72 → ¬f 73 → ¬f 81 → ¬f 84 → f 106 → f 112 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p5820656 u3 (fun t => p5985379 u0 u1 u2 u3 u4 t u5 u6 u7 u8 u9 u10 u11 u12 u13)
  have p5985381 : (f 12 → ¬f 28 → f 52 → ¬f 56 → f 60 → ¬f 69 → f 72 → ¬f 81 → ¬f 84 → f 106 → f 112 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p5985380 u0 u1 u2 u3 u4 u5 u6 (fun t => p5893107 u3 t) u7 u8 u9 u10 u11 u12
  have p5985382 : (f 12 → ¬f 28 → f 52 → ¬f 56 → f 60 → f 72 → ¬f 81 → ¬f 84 → f 106 → f 112 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p5985381 u0 u1 u2 u3 u4 (fun t => p5893103 u3 t) u5 u6 u7 u8 u9 u10 u11
  have p5985383 : (f 12 → ¬f 28 → f 52 → ¬f 56 → f 60 → ¬f 81 → ¬f 84 → f 106 → f 112 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5893102 u3 (fun t => p5985382 u0 u1 u2 u3 u4 t u5 u6 u7 u8 u9 u10)
  have p5985384 : (f 12 → f 52 → ¬f 56 → f 60 → ¬f 81 → ¬f 84 → f 106 → f 112 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5985383 u0 (fun t => p5947517 t u5 u7) u1 u2 u3 u4 u5 u6 u7 u8 u9
  have p5985385 : (f 52 → ¬f 56 → f 60 → ¬f 81 → ¬f 84 → f 106 → f 112 → ¬f 116 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5985362 (fun t => p5985384 t u0 u1 u2 u3 u4 u5 u6 u7 u8)
  have p5985386 : (f 52 → ¬f 56 → f 60 → ¬f 81 → ¬f 84 → f 106 → f 112 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5917716 (fun t => p5985385 u0 u1 u2 u3 u4 u5 u6 u7 t)
  have p5985387 : (f 52 → ¬f 56 → ¬f 81 → ¬f 84 → f 106 → f 112 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5915572 (fun t => p5985386 u0 u1 t u2 u3 u4 u5 u6)
  have p5985388 : (f 52 → ¬f 56 → ¬f 81 → f 106 → f 112 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p5985387 u0 u1 u2 (fun t => p5985360 t) u3 u4 u5
  have p5985389 : (¬f 56 → ¬f 81 → f 106 → f 112 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 => p5967164 (fun t => p5985388 t u0 u1 u2 u3 u4)
  have p5985390 : (¬f 56 → ¬f 81 → f 106 → f 112 → False) := fun u0 u1 u2 u3 => p5985389 u0 u1 u2 u3 (fun t => p5967166 t)
  have p5985391 : (¬f 56 → f 106 → f 112 → False) := fun u0 u1 u2 => p5985390 u0 (fun t => p5968359 t) u1 u2
  have p5985426 : (¬f 28 → f 52 → f 56 → f 60 → ¬f 81 → ¬f 84 → f 106 → f 112 → ¬f 116 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5985425 u0 (fun t => p5968387 t u2) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have p5985427 : (¬f 28 → f 52 → f 60 → ¬f 81 → ¬f 84 → f 106 → f 112 → ¬f 116 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5985391 (fun t => p5985426 u0 u1 t u2 u3 u4 u5 u6 u7 u8 u9) u5 u6
  have p5985428 : (f 52 → f 60 → ¬f 81 → ¬f 84 → f 106 → f 112 → ¬f 116 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5985427 (fun t => p5947517 t u3 u5) u0 u1 u2 u3 u4 u5 u6 u7 u8
  have p5985429 : (f 52 → f 60 → ¬f 84 → f 106 → f 112 → ¬f 116 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5985428 u0 u1 (fun t => p5968359 t) u2 u3 u4 u5 u6 u7
  have p5985430 : (f 52 → f 60 → ¬f 84 → f 106 → f 112 → ¬f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5917716 (fun t => p5985429 u0 u1 u2 u3 u4 u5 u6 t)
  have p5985431 : (f 52 → f 60 → ¬f 84 → f 106 → f 112 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p5985430 u0 u1 u2 u3 u4 u5 (fun t => p5915570 t)
  have p5985432 : (f 52 → ¬f 84 → f 106 → f 112 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 => p5915572 (fun t => p5985431 u0 t u1 u2 u3 u4)
  have p5985433 : (¬f 84 → f 106 → f 112 → ¬f 116 → False) := fun u0 u1 u2 u3 => p5967164 (fun t => p5985432 t u0 u1 u2 u3)
  have p5985434 : (f 106 → f 112 → ¬f 116 → False) := fun u0 u1 u2 => p5985433 (fun t => p5985360 t) u0 u1 u2
  have p5985435 : (f 106 → f 112 → False) := fun u0 u1 => p5985434 u0 u1 (fun t => p5967166 t)
  have p5985755 : (f 12 → ¬f 28 → f 52 → f 56 → f 60 → ¬f 81 → ¬f 84 → ¬f 106 → f 112 → ¬f 116 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p5985754 u0 u1 (fun t => p5968387 t u3) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p5985756 : (f 12 → f 52 → f 56 → f 60 → ¬f 81 → ¬f 84 → ¬f 106 → f 112 → ¬f 116 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5985755 u0 (fun t => p5947517 t u5 u7) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have p5985757 : (f 12 → f 52 → f 56 → f 60 → ¬f 81 → ¬f 84 → f 112 → ¬f 116 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5985756 u0 u1 u2 u3 u4 u5 (fun t => p5985435 t u6) u6 u7 u8 u9
  have p5985758 : (f 12 → f 52 → f 56 → f 60 → ¬f 81 → ¬f 84 → f 112 → ¬f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5917716 (fun t => p5985757 u0 u1 u2 u3 u4 u5 u6 u7 u8 t)
  have p5985759 : (f 12 → f 52 → f 56 → f 60 → ¬f 81 → ¬f 84 → f 112 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5985758 u0 u1 u2 u3 u4 u5 u6 (fun t => p5967166 t) u7
  have p5985760 : (f 12 → f 52 → f 56 → f 60 → ¬f 84 → f 112 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5985759 u0 u1 u2 u3 (fun t => p5968359 t) u4 u5 u6
  have p5985761 : (f 52 → f 56 → f 60 → ¬f 84 → f 112 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p5985362 (fun t => p5985760 t u0 u1 u2 u3 u4 u5)
  have p5985762 : (f 52 → f 56 → ¬f 84 → f 112 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p5915572 (fun t => p5985761 u0 u1 t u2 u3 u4)
  have p5985763 : (f 52 → f 56 → f 112 → ¬f 124 → False) := fun u0 u1 u2 u3 => p5985762 u0 u1 (fun t => p5985360 t) u2 u3
  have p5985764 : (f 56 → f 112 → ¬f 124 → False) := fun u0 u1 u2 => p5967164 (fun t => p5985763 t u0 u1 u2)
  have p5985765 : (f 56 → f 112 → False) := fun u0 u1 => p5985764 u0 u1 (fun t => p5915570 t)
  have p5985774 : (f 2 → ¬f 10 → f 12 → f 20 → ¬f 28 → f 42 → f 52 → ¬f 56 → f 60 → f 72 → ¬f 84 → f 112 → f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p5985773 u0 u1 u2 (fun t => p5968352 t u3) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p5985775 : (f 2 → f 12 → f 20 → ¬f 28 → f 42 → f 52 → ¬f 56 → f 60 → f 67 → f 72 → ¬f 84 → f 112 → f 140 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p5985774 u0 (fun t => p5968474 t u1 u4 u8) u1 u2 u3 u4 u5 u6 u7 u9 u10 u11 u12
  have p5985776 : (f 2 → f 12 → f 20 → ¬f 28 → f 42 → f 52 → ¬f 56 → f 60 → f 67 → f 72 → ¬f 84 → ¬f 106 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p5894025 u6 u11 (fun t => p5985775 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u12 t)
  have p5985777 : (f 2 → f 12 → f 20 → ¬f 28 → f 52 → ¬f 56 → f 60 → f 67 → f 72 → ¬f 84 → ¬f 106 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p5893109 (fun t => p5985776 u0 u1 u2 u3 t u4 u5 u6 u7 u8 u9 u10 u11) u5 u10
  have p5985778 : (f 2 → f 12 → ¬f 28 → f 52 → ¬f 56 → f 60 → f 67 → f 72 → ¬f 84 → ¬f 106 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5893101 (fun t => p5985777 u0 u1 t u2 u3 u4 u5 u6 u7 u8 u9 u10) u4 u8
  have p5985779 : (f 12 → ¬f 28 → f 52 → ¬f 56 → f 60 → f 67 → f 72 → ¬f 84 → ¬f 106 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5782395 (fun t => p5985778 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9) u3
  have p5985780 : (f 12 → ¬f 28 → f 52 → ¬f 56 → f 60 → f 72 → ¬f 84 → ¬f 106 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5820656 u3 (fun t => p5985779 u0 u1 u2 u3 u4 t u5 u6 u7 u8)
  have p5985781 : (f 12 → ¬f 28 → f 52 → ¬f 56 → f 60 → ¬f 84 → ¬f 106 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5893102 u3 (fun t => p5985780 u0 u1 u2 u3 u4 t u5 u6 u7)
  have p5985782 : (f 12 → ¬f 28 → f 52 → f 60 → ¬f 84 → ¬f 106 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5985781 u0 u1 u2 (fun t => p5985765 t u6) u3 u4 u5 u6
  have p5985783 : (f 12 → ¬f 28 → f 52 → f 60 → ¬f 84 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 => p5985782 u0 u1 u2 u3 u4 (fun t => p5985435 t u5) u5
  have p5985784 : (f 12 → f 52 → f 60 → ¬f 84 → f 112 → False) := fun u0 u1 u2 u3 u4 => p5985783 u0 (fun t => p5947517 t u3 u4) u1 u2 u3 u4
  have p5985785 : (f 12 → f 52 → ¬f 84 → f 112 → False) := fun u0 u1 u2 u3 => p5915572 (fun t => p5985784 u0 u1 t u2 u3)
  have p5985786 : (f 12 → f 52 → f 112 → False) := fun u0 u1 u2 => p5985785 u0 u1 (fun t => p5985360 t) u2
  have p5985787 : (f 12 → f 112 → False) := fun u0 u1 => p5967164 (fun t => p5985786 u0 t u1)
  have p5985788 : (f 112 → False) := fun u0 => p5985362 (fun t => p5985787 t u0)
  have p5985790 : (¬f 20 → ¬f 56 → False) := fun u0 u1 => p5893101 u0 u1 (fun t => p5985360 t)
  have p5985793 : (¬f 48 → ¬f 56 → False) := fun u0 u1 => p5893118 u0 u1 (fun t => p5985788 t)
  have p5985795 : (¬f 20 → ¬f 48 → False) := fun u0 u1 => p5985794 u0 u1 (fun t => p5985360 t)
  have p5985799 : (f 20 → f 56 → False) := fun u0 u1 => p5915572 (fun t => p5985798 u0 u1 t)
  have p5985801 : (f 51 → f 56 → False) := fun u0 u1 => p5915572 (fun t => p5985800 u0 u1 t)
  have p5985803 : (f 50 → f 56 → False) := fun u0 u1 => p5967164 (fun t => p5985802 u0 t u1)
  have p5985805 : (f 56 → f 64 → False) := fun u0 u1 => p5967164 (fun t => p5985804 t u0 u1)
  have p5985807 : (f 20 → f 36 → False) := fun u0 u1 => p5967164 (fun t => p5985806 u0 u1 t)
  have p5985811 : (f 28 → f 32 → False) := fun u0 u1 => p5915572 (fun t => p5985810 u0 u1 t)
  have p5985815 : (f 44 → f 48 → False) := fun u0 u1 => p5985362 (fun t => p5985814 t u0 u1)
  have p5985819 : (¬f 20 → ¬f 72 → False) := fun u0 u1 => p4961986 u0 u1 (fun t => p5985360 t)
  have p5985872 : (f 4 → f 20 → False) := fun u0 u1 => p5985362 (fun t => p2233023 u0 t u1)
  have p5985918 : (f 32 → f 64 → ¬f 112 → False) := fun u0 u1 u2 => p5893335 u0 u1 u2 (fun t => p5915570 t)
  have p5985919 : (f 32 → f 64 → False) := fun u0 u1 => p5985918 u0 u1 (fun t => p5985788 t)
  have p5985955 : (¬f 38 → f 60 → ¬f 84 → ¬f 102 → False) := fun u0 u1 u2 u3 => p5967164 (fun t => p5893403 u0 t u1 u2 u3)
  have p5985956 : (¬f 38 → f 60 → ¬f 102 → False) := fun u0 u1 u2 => p5985955 u0 u1 (fun t => p5985360 t) u2
  have p5985957 : (¬f 38 → ¬f 102 → False) := fun u0 u1 => p5915572 (fun t => p5985956 u0 t u1)
  have p5985962 : (¬f 36 → f 67 → f 72 → f 100 → f 103 → f 106 → False) := fun u0 u1 u2 u3 u4 u5 => p2885784 u0 u1 u2 u3 u4 u5 (fun t => p5967166 t)
  have p5985963 : (¬f 20 → ¬f 66 → ¬f 67 → False) := fun u0 u1 u2 => p1429094 u0 u1 u2 (fun t => p5985360 t)
  have p5985985 : (f 16 → ¬f 20 → f 48 → False) := fun u0 u1 u2 => p1927780 u0 u1 u2 (fun t => p5985360 t)
  have p5986143 : (f 16 → f 48 → ¬f 56 → f 90 → f 126 → False) := fun u0 u1 u2 u3 u4 => p5915572 (fun t => p5893970 u0 u1 u2 t u3 u4)
  have p5986144 : (f 16 → f 48 → ¬f 56 → f 90 → False) := fun u0 u1 u2 u3 => p5917716 (fun t => p5986143 u0 u1 u2 u3 t)
  have p5986145 : (f 2 → ¬f 16 → f 39 → ¬f 56 → f 90 → ¬f 99 → f 100 → ¬f 102 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5915572 (fun t => p5894006 u0 u1 u2 u3 t u4 u5 u6 u7 u8)
  have p5986146 : (f 2 → ¬f 16 → f 39 → ¬f 56 → f 90 → ¬f 99 → f 100 → ¬f 102 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5986145 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p5985788 t)
  have p5986155 : (f 2 → f 20 → ¬f 36 → f 48 → ¬f 56 → f 60 → f 90 → f 99 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5893973 u0 u1 u2 u3 u4 u5 (fun t => p5985360 t) u6 u7 u8
  have p5986156 : (f 2 → f 20 → ¬f 36 → f 48 → ¬f 56 → f 90 → f 99 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5915572 (fun t => p5986155 u0 u1 u2 u3 u4 t u5 u6 u7)
  have p5986157 : (f 2 → f 20 → ¬f 36 → f 48 → ¬f 56 → f 90 → f 99 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5917716 (fun t => p5986156 u0 u1 u2 u3 u4 u5 u6 t)
  have p5986163 : (¬f 4 → ¬f 18 → f 38 → ¬f 56 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 => p5985362 (fun t => p5968608 u0 t u1 u2 u3 u4)
  have p5986477 : (¬f 18 → f 20 → ¬f 32 → ¬f 36 → f 38 → f 48 → ¬f 56 → f 67 → f 72 → ¬f 90 → f 96 → f 100 → ¬f 103 → f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p5819733 (fun t => p5986476 u0 u1 u2 u3 u4 t u5 u6 u7 u8 u9 u10 u11 u12 u13) u12
  have p5986478 : (¬f 18 → f 20 → ¬f 32 → ¬f 36 → f 38 → f 48 → ¬f 56 → f 67 → f 72 → ¬f 90 → f 96 → f 100 → f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p5986477 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p5985962 u3 u7 u8 u11 t u12) u12
  have p5986479 : (¬f 18 → f 20 → ¬f 32 → ¬f 36 → f 38 → f 48 → ¬f 56 → f 72 → ¬f 90 → f 96 → f 100 → f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p5820656 u6 (fun t => p5986478 u0 u1 u2 u3 u4 u5 u6 t u7 u8 u9 u10 u11)
  have p5986480 : (¬f 18 → f 20 → ¬f 32 → ¬f 36 → f 38 → f 48 → ¬f 56 → f 72 → ¬f 90 → f 96 → f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5445493 u3 (fun t => p5986479 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 t u10)
  have p5986481 : (¬f 18 → f 20 → ¬f 32 → ¬f 36 → f 38 → ¬f 56 → f 72 → ¬f 90 → f 96 → f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5985793 (fun t => p5986480 u0 u1 u2 u3 u4 t u5 u6 u7 u8 u9) u5
  have p5986482 : (¬f 4 → ¬f 18 → f 20 → ¬f 32 → ¬f 36 → f 38 → ¬f 56 → f 72 → ¬f 90 → f 96 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5986163 u0 u1 u5 u6 (fun t => p5986481 u1 u2 u3 u4 u5 u6 u7 u8 u9 t)
  have p5986483 : (¬f 4 → ¬f 18 → f 20 → ¬f 32 → ¬f 36 → ¬f 56 → f 72 → ¬f 90 → f 96 → ¬f 102 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5985957 (fun t => p5986482 u0 u1 u2 u3 u4 t u5 u6 u7 u8) u9
  have p5986484 : (¬f 4 → ¬f 18 → f 20 → ¬f 32 → ¬f 36 → ¬f 56 → f 72 → ¬f 90 → f 96 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5986483 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p5986208 u4 u5 u6 u8 t)
  have p5986485 : (¬f 4 → ¬f 18 → f 20 → ¬f 32 → ¬f 36 → ¬f 56 → f 72 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5893100 u3 u5 (fun t => p5986484 u0 u1 u2 u3 u4 u5 u6 u7 t)
  have p5986486 : (¬f 4 → f 20 → ¬f 32 → ¬f 36 → ¬f 56 → f 72 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5986485 u0 (fun t => p5968352 t u1) u1 u2 u3 u4 u5 u6
  have p5986487 : (f 20 → ¬f 32 → ¬f 36 → ¬f 56 → f 72 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 u5 => p5986486 (fun t => p5985872 t u0) u0 u1 u2 u3 u4 u5
  have p5986488 : (¬f 32 → ¬f 36 → ¬f 56 → f 72 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 => p5985790 (fun t => p5986487 t u0 u1 u2 u3 u4) u2
  have p5986489 : (f 2 → f 39 → f 48 → ¬f 56 → f 90 → ¬f 99 → f 100 → ¬f 102 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5986146 u0 (fun t => p5986144 t u2 u3 u4) u1 u3 u4 u5 u6 u7
  have p5986490 : (f 2 → f 20 → ¬f 36 → f 39 → f 48 → ¬f 56 → f 90 → f 100 → ¬f 102 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5986489 u0 u3 u4 u5 u6 (fun t => p5986157 u0 u1 u2 u4 u5 u6 t) u7 u8
  have p5986491 : (f 2 → f 20 → ¬f 32 → ¬f 36 → f 39 → f 48 → ¬f 56 → f 72 → f 100 → ¬f 102 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5986488 u2 u3 u6 u7 (fun t => p5986490 u0 u1 u3 u4 u5 u6 t u8 u9)
  have p5986492 : (f 2 → f 20 → ¬f 32 → ¬f 36 → f 48 → ¬f 56 → f 72 → f 100 → ¬f 102 → ¬f 103 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5819733 (fun t => p5986491 u0 u1 u2 u3 t u4 u5 u6 u7 u8) u9
  have p5986493 : (f 2 → f 20 → ¬f 32 → ¬f 36 → f 48 → ¬f 56 → f 67 → f 72 → f 100 → ¬f 102 → f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5986492 u0 u1 u2 u3 u4 u5 u7 u8 u9 (fun t => p5985962 u3 u6 u7 u8 t u10)
  have p5986494 : (f 2 → ¬f 4 → ¬f 18 → f 20 → ¬f 32 → ¬f 36 → f 38 → f 48 → ¬f 56 → f 67 → f 72 → f 100 → ¬f 102 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p5986163 u1 u2 u6 u8 (fun t => p5986493 u0 u3 u4 u5 u7 u8 u9 u10 u11 u12 t)
  have p5986495 : (f 2 → ¬f 4 → ¬f 18 → f 20 → ¬f 32 → ¬f 36 → f 48 → ¬f 56 → f 67 → f 72 → f 100 → ¬f 102 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p5985957 (fun t => p5986494 u0 u1 u2 u3 u4 u5 t u6 u7 u8 u9 u10 u11) u11
  have p5986496 : (f 2 → ¬f 4 → ¬f 18 → f 20 → ¬f 32 → ¬f 36 → f 48 → ¬f 56 → f 67 → f 72 → f 96 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p5986495 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u11 (fun t => p5986208 u5 u7 u9 u10 t)
  have p5986497 : (f 2 → ¬f 18 → f 20 → ¬f 32 → ¬f 36 → f 48 → ¬f 56 → f 67 → f 72 → f 96 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5986496 u0 (fun t => p5985872 t u2) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have p5986498 : (f 2 → f 20 → ¬f 32 → ¬f 36 → f 48 → ¬f 56 → f 67 → f 72 → f 96 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5986497 u0 (fun t => p5968352 t u1) u1 u2 u3 u4 u5 u6 u7 u8 u9
  have p5986499 : (f 2 → f 20 → ¬f 32 → ¬f 36 → f 48 → ¬f 56 → f 67 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5893100 u2 u5 (fun t => p5986498 u0 u1 u2 u3 u4 u5 u6 u7 t u8)
  have p5986500 : (f 2 → f 20 → ¬f 32 → ¬f 36 → ¬f 56 → f 67 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5985793 (fun t => p5986499 u0 u1 u2 u3 t u4 u5 u6 u7) u4
  have p5986501 : (f 2 → ¬f 32 → ¬f 36 → ¬f 56 → f 67 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5985790 (fun t => p5986500 u0 t u1 u2 u3 u4 u5 u6) u3
  have p5986502 : (¬f 32 → ¬f 36 → ¬f 56 → f 67 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 => p5782395 (fun t => p5986501 t u0 u1 u2 u3 u4 u5) u2
  have p5986503 : (¬f 32 → ¬f 36 → ¬f 56 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 => p5820656 u2 (fun t => p5986502 u0 u1 u2 t u3 u4)
  have p5986504 : (¬f 32 → ¬f 36 → ¬f 56 → f 72 → False) := fun u0 u1 u2 u3 => p5445493 u1 (fun t => p5986503 u0 u1 u2 u3 t)
  have p5987413 : (¬f 20 → ¬f 32 → ¬f 36 → ¬f 44 → f 48 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → ¬f 73 → f 96 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p5987412 (fun t => p5985985 t u0 u4) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p5987414 : (¬f 20 → ¬f 32 → ¬f 36 → f 48 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → ¬f 73 → f 96 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p5987413 u0 u1 u2 (fun t => p5985815 t u3) u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p5987415 : (¬f 20 → ¬f 32 → ¬f 36 → f 48 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → ¬f 73 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5985818 u0 u1 (fun t => p5987414 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 t u10)
  have p5987416 : (¬f 20 → ¬f 32 → ¬f 36 → f 48 → f 56 → ¬f 64 → ¬f 69 → f 72 → ¬f 73 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5987415 u0 u1 u2 u3 u4 u5 (fun t => p5747690 u0 u2 t u7) u6 u7 u8 u9
  have p5987417 : (¬f 20 → ¬f 32 → ¬f 36 → f 48 → f 56 → ¬f 64 → ¬f 69 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5987416 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p5985824 u0 t) u8
  have p5987418 : (¬f 20 → ¬f 32 → ¬f 36 → f 48 → f 56 → ¬f 64 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5987417 u0 u1 u2 u3 u4 u5 (fun t => p5985821 u0 t) u6 u7
  have p5987419 : (¬f 20 → ¬f 32 → ¬f 36 → f 56 → ¬f 64 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5985795 u0 (fun t => p5987418 u0 u1 u2 t u3 u4 u5 u6)
  have p5987420 : (¬f 20 → ¬f 32 → ¬f 36 → f 56 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 => p5987419 u0 u1 u2 u3 (fun t => p5985805 u3 t) u4 u5
  have p5987421 : (¬f 32 → ¬f 36 → f 56 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 => p5987420 (fun t => p5985799 t u2) u0 u1 u2 u3 u4
  have p5987422 : (¬f 32 → ¬f 36 → f 72 → f 100 → False) := fun u0 u1 u2 u3 => p5986504 u0 u1 (fun t => p5987421 u0 u1 t u2 u3) u2
  have p5987423 : (¬f 32 → ¬f 36 → f 72 → False) := fun u0 u1 u2 => p5445493 u1 (fun t => p5987422 u0 u1 u2 t)
  have p5987424 : (f 36 → ¬f 56 → False) := fun u0 u1 => p5985790 (fun t => p5985807 t u0) u1
  have p5987425 : (f 36 → False) := fun u0 => p5987424 u0 (fun t => p5968387 u0 t)
  have p5987427 : (¬f 100 → False) := fun u0 => p5445493 (fun t => p5987425 t) u0
  have p5987555 : (¬f 5 → ¬f 16 → ¬f 20 → ¬f 36 → ¬f 39 → ¬f 44 → f 48 → ¬f 68 → f 72 → f 100 → f 103 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p5985790 u2 (fun t => p5987554 u0 u1 u2 u3 u4 u5 u6 t u7 u8 u9 u10 u11)
  have p5987556 : (¬f 16 → ¬f 20 → ¬f 36 → ¬f 39 → ¬f 44 → f 48 → ¬f 68 → f 72 → f 100 → f 103 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5987555 (fun t => p5985822 t u1) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have p5987557 : (¬f 16 → ¬f 20 → ¬f 36 → ¬f 39 → ¬f 44 → f 48 → f 72 → f 100 → f 103 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5987556 u0 u1 u2 u3 u4 u5 (fun t => p5747690 u1 u2 t u6) u6 u7 u8 u9
  have p5987558 : (¬f 16 → ¬f 20 → ¬f 36 → ¬f 39 → f 48 → f 72 → f 100 → f 103 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5987557 u0 u1 u2 u3 (fun t => p5985815 t u4) u4 u5 u6 u7 u8
  have p5987559 : (¬f 20 → ¬f 36 → ¬f 39 → f 48 → f 72 → f 100 → f 103 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5987558 (fun t => p5985985 t u0 u3) u0 u1 u2 u3 u4 u5 u6 u7
  have p5987560 : (¬f 20 → ¬f 36 → ¬f 39 → f 72 → f 100 → f 103 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5985795 u0 (fun t => p5987559 u0 u1 u2 t u3 u4 u5 u6)
  have p5987561 : (¬f 20 → ¬f 36 → ¬f 39 → f 72 → f 100 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p5819733 u2 (fun t => p5987560 u0 u1 u2 u3 u4 t u5)
  have p5987562 : (¬f 20 → ¬f 36 → ¬f 39 → f 72 → f 127 → False) := fun u0 u1 u2 u3 u4 => p5987427 (fun t => p5987561 u0 u1 u2 u3 t u4)
  have p5987563 : (¬f 20 → ¬f 39 → f 72 → f 127 → False) := fun u0 u1 u2 u3 => p5987562 u0 (fun t => p5987425 t) u1 u2 u3
  have p5987636 : (¬f 20 → f 32 → ¬f 36 → f 48 → f 56 → f 63 → f 66 → ¬f 68 → f 72 → f 100 → f 103 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5987635 u0 u2 u3 u4 u5 (fun t => p5985919 u1 t) u6 u7 u8 u9 u10
  have p5987637 : (¬f 20 → ¬f 36 → f 48 → f 56 → f 63 → f 66 → ¬f 68 → f 72 → f 100 → f 103 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5987423 (fun t => p5987636 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u9) u1 u7
  have p5987638 : (¬f 20 → ¬f 36 → f 56 → f 63 → f 66 → ¬f 68 → f 72 → f 100 → f 103 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5985795 u0 (fun t => p5987637 u0 u1 t u2 u3 u4 u5 u6 u7 u8)
  have p5987639 : (¬f 20 → ¬f 36 → f 63 → f 66 → ¬f 68 → f 72 → f 100 → f 103 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5985790 u0 (fun t => p5987638 u0 u1 t u2 u3 u4 u5 u6 u7)
  have p5987640 : (¬f 20 → ¬f 36 → f 63 → f 66 → f 72 → f 100 → f 103 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5987639 u0 u1 u2 u3 (fun t => p5747690 u0 u1 t u4) u4 u5 u6
  have p5987641 : (¬f 20 → ¬f 36 → ¬f 39 → f 63 → f 66 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5819733 u2 (fun t => p5987640 u0 u1 u3 u4 u5 u6 t)
  have p5987642 : (¬f 20 → ¬f 36 → ¬f 39 → f 66 → f 72 → f 100 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5985828 u0 (fun t => p5987641 u0 u1 u2 t u3 u4 u5) u6
  have p5987643 : (¬f 20 → ¬f 36 → ¬f 39 → f 66 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 => p5987642 u0 u1 u2 u3 u4 u5 (fun t => p5987563 u0 u2 u4 t)
  have p5987644 : (¬f 20 → ¬f 36 → ¬f 39 → f 66 → f 72 → False) := fun u0 u1 u2 u3 u4 => p5987427 (fun t => p5987643 u0 u1 u2 u3 u4 t)
  have p5987645 : (¬f 20 → ¬f 39 → f 66 → f 72 → False) := fun u0 u1 u2 u3 => p5987644 u0 (fun t => p5987425 t) u1 u2 u3
  have p5987678 : (f 2 → ¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 39 → ¬f 44 → f 48 → f 63 → ¬f 66 → ¬f 68 → f 72 → f 100 → f 103 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p5985963 u2 u10 (fun t => p5987677 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 t u11 u12 u13 u14 u15)
  have p5987679 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 39 → ¬f 44 → f 48 → f 63 → ¬f 66 → ¬f 68 → f 72 → f 100 → f 103 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p5760893 (fun t => p5987678 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14) u9
  have p5987680 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 39 → ¬f 44 → f 48 → f 63 → ¬f 68 → f 72 → f 100 → f 103 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p5987679 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p5987645 u1 u5 t u10) u9 u10 u11 u12 u13
  have p5987681 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 39 → ¬f 44 → f 48 → ¬f 68 → f 72 → f 100 → f 103 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p5985828 u1 (fun t => p5987680 u0 u1 u2 u3 u4 u5 u6 u7 t u8 u9 u10 u11 u12) u12
  have p5987682 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 39 → ¬f 44 → f 48 → ¬f 68 → f 72 → f 100 → f 103 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p5987681 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p5987563 u1 u5 u9 t)
  have p5987683 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 39 → ¬f 44 → f 48 → ¬f 68 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5819733 u5 (fun t => p5987682 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 t)
  have p5987684 : (¬f 16 → ¬f 20 → f 32 → ¬f 36 → ¬f 39 → ¬f 44 → f 48 → ¬f 68 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5987683 u0 u1 (fun t => p5985811 t u2) u2 u3 u4 u5 u6 u7 u8 u9
  have p5987685 : (¬f 16 → ¬f 20 → ¬f 36 → ¬f 39 → ¬f 44 → f 48 → ¬f 68 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5987423 (fun t => p5987684 u0 u1 t u2 u3 u4 u5 u6 u7 u8) u2 u7
  have p5987686 : (¬f 16 → ¬f 20 → ¬f 36 → ¬f 39 → ¬f 44 → f 48 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5987685 u0 u1 u2 u3 u4 u5 (fun t => p5747690 u1 u2 t u6) u6 u7
  have p5987687 : (¬f 16 → ¬f 20 → ¬f 36 → ¬f 39 → f 48 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5987686 u0 u1 u2 u3 (fun t => p5985815 t u4) u4 u5 u6
  have p5987688 : (¬f 20 → ¬f 36 → ¬f 39 → f 48 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 => p5987687 (fun t => p5985985 t u0 u3) u0 u1 u2 u3 u4 u5
  have p5987689 : (¬f 20 → ¬f 36 → ¬f 39 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 => p5985795 u0 (fun t => p5987688 u0 u1 u2 t u3 u4)
  have p5987690 : (¬f 20 → ¬f 36 → ¬f 39 → f 72 → False) := fun u0 u1 u2 u3 => p5987427 (fun t => p5987689 u0 u1 u2 u3 t)
  have p5987691 : (¬f 20 → ¬f 39 → f 72 → False) := fun u0 u1 u2 => p5987690 u0 (fun t => p5987425 t) u1 u2
  have p5988202 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 44 → f 48 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p5987691 u1 (fun t => p5988201 u0 u1 u2 u3 u4 t u5 u6 u7 u8 u9 u10 u11 u12 u13 u14) u13
  have p5988203 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 44 → f 48 → ¬f 51 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p5988202 u0 u1 u2 u3 u4 u5 u6 (fun t => p5985803 t u8) u7 u8 u9 u10 u11 u12 u13
  have p5988204 : (¬f 16 → ¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 44 → f 48 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p5988203 u0 u1 u2 u3 u4 u5 u6 (fun t => p5985801 t u7) u7 u8 u9 u10 u11 u12
  have p5988205 : (¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 44 → f 48 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p5988204 (fun t => p5985985 t u0 u5) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p5988206 : (¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 48 → f 56 → ¬f 64 → ¬f 68 → ¬f 69 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p5988205 u0 u1 u2 u3 (fun t => p5985815 t u4) u4 u5 u6 u7 u8 u9 u10
  have p5988207 : (¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 48 → f 56 → ¬f 64 → ¬f 69 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5988206 u0 u1 u2 u3 u4 u5 u6 (fun t => p5747690 u0 u3 t u8) u7 u8 u9
  have p5988208 : (¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 48 → ¬f 64 → ¬f 69 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5985790 u0 (fun t => p5988207 u0 u1 u2 u3 u4 t u5 u6 u7 u8)
  have p5988209 : (¬f 20 → ¬f 28 → f 32 → ¬f 36 → f 48 → ¬f 64 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5988208 u0 u1 u2 u3 u4 u5 (fun t => p5985821 u0 t) u6 u7
  have p5988210 : (¬f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 64 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5985795 u0 (fun t => p5988209 u0 u1 u2 u3 t u4 u5 u6)
  have p5988211 : (¬f 20 → f 32 → ¬f 36 → ¬f 64 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 u5 => p5988210 u0 (fun t => p5985811 t u1) u1 u2 u3 u4 u5
  have p5988212 : (¬f 20 → f 32 → ¬f 36 → f 72 → f 100 → False) := fun u0 u1 u2 u3 u4 => p5988211 u0 u1 u2 (fun t => p5985919 u1 t) u3 u4
  have p5988213 : (¬f 20 → ¬f 36 → f 72 → f 100 → False) := fun u0 u1 u2 u3 => p5987423 (fun t => p5988212 u0 t u1 u2 u3) u1 u2
  have p5988214 : (¬f 20 → f 72 → f 100 → False) := fun u0 u1 u2 => p5988213 u0 (fun t => p5987425 t) u1 u2
  have p5988215 : (¬f 20 → f 72 → False) := fun u0 u1 => p5987427 (fun t => p5988214 u0 u1 t)
  have p5988247 : (f 2 → ¬f 4 → f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 56 → ¬f 64 → f 67 → f 72 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p5985793 (fun t => p5988246 u0 u1 u2 u3 u4 u5 t u6 u7 u8 u9) u6
  have p5988248 : (¬f 4 → f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 56 → ¬f 64 → f 67 → f 72 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p5782395 (fun t => p5988247 t u0 u1 u2 u3 u4 u5 u6 u7 u8) u5
  have p5988249 : (¬f 4 → f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 56 → ¬f 64 → f 72 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p5820656 u5 (fun t => p5988248 u0 u1 u2 u3 u4 u5 u6 t u7)
  have p5988250 : (f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 56 → ¬f 64 → f 72 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p5988249 (fun t => p5985872 t u0) u0 u1 u2 u3 u4 u5 u6
  have p5988251 : (f 20 → ¬f 28 → f 32 → ¬f 36 → ¬f 64 → f 72 → False) := fun u0 u1 u2 u3 u4 u5 => p5988250 u0 u1 u2 u3 (fun t => p5985799 u0 t) u4 u5
  have p5988252 : (¬f 28 → f 32 → ¬f 36 → ¬f 64 → f 72 → False) := fun u0 u1 u2 u3 u4 => p5988215 (fun t => p5988251 t u0 u1 u2 u3 u4) u4
  have p5988253 : (¬f 28 → f 32 → ¬f 36 → f 72 → False) := fun u0 u1 u2 u3 => p5988252 u0 u1 u2 (fun t => p5985919 u1 t) u3
  have p5988254 : (f 32 → ¬f 36 → f 72 → False) := fun u0 u1 u2 => p5988253 (fun t => p5985811 t u0) u0 u1 u2
  have p5988255 : (¬f 36 → f 72 → False) := fun u0 u1 => p5987423 (fun t => p5988254 t u0 u1) u0 u1
  have p5988256 : (f 72 → False) := fun u0 => p5988255 (fun t => p5987425 t) u0
  have p5988257 : (¬f 56 → False) := fun u0 => p5893102 u0 (fun t => p5988256 t)
  have p5988258 : (¬f 20 → False) := fun u0 => p5985819 u0 (fun t => p5988256 t)
  have p5988259 : (f 20 → False) := fun u0 => p5988257 (fun t => p5985799 u0 t)
  have p5988260 : (False) := p5988258 (fun t => p5988259 t)
  exact p5988260
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
