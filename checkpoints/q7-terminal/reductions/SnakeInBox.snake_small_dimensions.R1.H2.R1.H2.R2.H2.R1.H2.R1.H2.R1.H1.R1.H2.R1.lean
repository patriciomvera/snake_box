import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
 (f 23 → f 27 → f 32 → ¬f 36 → f 42 → f 43 → ¬f 44 → f 48 → ¬f 52 → f 56 → f 76 → ¬f 90 → ¬f 92 → ¬f 100 → ¬f 106 → ¬f 116 → ¬f 120 → False) ∧ (f 20 → ¬f 28 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 78 → ¬f 79 → ¬f 94 → f 106 → ¬f 120 → f 126 → False) ∧ (f 43 → ¬f 47 → ¬f 52 → f 62 → f 63 → ¬f 64 → ¬f 79 → ¬f 107 → ¬f 126 → ¬f 127 → f 176 → False) ∧ (f 20 → f 23 → f 27 → ¬f 36 → f 62 → ¬f 100 → ¬f 126 → ¬f 127 → ¬f 188 → False) ∧ (¬f 10 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → ¬f 58 → ¬f 59 → ¬f 64 → ¬f 106 → False) ∧ (¬f 11 → ¬f 14 → ¬f 15 → f 26 → ¬f 28 → ¬f 59 → f 63 → f 109 → f 188 → False) ∧ (f 20 → f 23 → ¬f 50 → f 55 → f 62 → ¬f 99 → f 103 → f 120 → ¬f 127 → False) ∧ (¬f 24 → ¬f 52 → f 56 → ¬f 64 → ¬f 104 → f 107 → ¬f 120 → f 127 → False) ∧ (f 27 → f 43 → ¬f 47 → f 56 → f 63 → ¬f 64 → ¬f 127 → f 176 → False) ∧ (¬f 31 → ¬f 55 → ¬f 59 → ¬f 61 → ¬f 64 → ¬f 127 → f 188 → False) ∧ (f 20 → ¬f 36 → ¬f 52 → f 62 → ¬f 64 → ¬f 100 → ¬f 120 → False) ∧ (¬f 10 → ¬f 16 → ¬f 34 → ¬f 41 → f 42 → ¬f 64 → ¬f 106 → False) ∧ (f 20 → f 27 → ¬f 36 → ¬f 52 → f 62 → ¬f 100 → ¬f 188 → False) ∧ (¬f 103 → False)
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
 (f 22 → ¬f 34 → ¬f 46 → ¬f 52 → f 56 → ¬f 64 → ¬f 120 → False) ∧ (f 32 → f 86 → f 90 → ¬f 94 → f 104 → ¬f 116 → ¬f 118 → False) ∧ (¬f 24 → ¬f 52 → f 56 → ¬f 64 → f 118 → ¬f 120 → False) ∧ (¬f 10 → ¬f 34 → f 42 → ¬f 47 → f 62 → ¬f 106 → False) ∧ (f 43 → f 63 → ¬f 94 → ¬f 95 → f 126 → ¬f 176 → False) ∧ (f 48 → ¬f 52 → f 56 → f 63 → ¬f 120 → f 176 → False) ∧ (f 42 → f 43 → ¬f 46 → f 63 → ¬f 64 → ¬f 176 → False) ∧ (f 43 → ¬f 46 → f 62 → ¬f 64 → f 120 → f 188 → False) ∧ (¬f 16 → f 22 → ¬f 34 → f 42 → f 56 → ¬f 64 → False) ∧ (f 42 → f 43 → ¬f 46 → f 63 → ¬f 64 → f 188 → False) ∧ (f 41 → f 42 → f 43 → ¬f 50 → ¬f 51 → ¬f 53 → False) ∧ (¬f 16 → f 43 → ¬f 64 → ¬f 120 → ¬f 127 → False) ∧ (f 26 → ¬f 52 → ¬f 59 → ¬f 64 → ¬f 188 → False) ∧ (f 22 → ¬f 52 → f 56 → ¬f 64 → ¬f 120 → False) ∧ (f 20 → f 43 → ¬f 52 → ¬f 64 → ¬f 188 → False) ∧ (¬f 10 → f 42 → f 62 → ¬f 106 → f 188 → False) ∧ (f 43 → ¬f 46 → f 62 → f 63 → ¬f 176 → False) ∧ (f 23 → ¬f 54 → f 56 → f 63 → ¬f 120 → False) ∧ (f 23 → f 53 → f 56 → ¬f 64 → ¬f 120 → False) ∧ (¬f 50 → ¬f 51 → f 61 → f 62 → f 63 → False) ∧ (¬f 52 → ¬f 87 → ¬f 120 → ¬f 127 → False)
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
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 (¬f 56 → ¬f 116 → f 120 → f 127 → False) ∧ (¬f 36 → ¬f 43 → ¬f 90 → f 127 → False) ∧ (¬f 78 → f 87 → f 95 → ¬f 109 → False) ∧ (¬f 78 → f 82 → f 90 → ¬f 104 → False) ∧ (¬f 83 → f 86 → f 90 → ¬f 116 → False) ∧ (f 74 → f 94 → ¬f 106 → f 126 → False) ∧ (f 42 → ¬f 52 → f 62 → ¬f 188 → False) ∧ (¬f 20 → ¬f 83 → f 86 → f 90 → False) ∧ (f 78 → f 86 → f 106 → f 126 → False) ∧ (f 24 → f 56 → f 126 → f 127 → False) ∧ (f 20 → ¬f 23 → f 52 → f 63 → False) ∧ (¬f 20 → ¬f 83 → ¬f 116 → False) ∧ (¬f 20 → ¬f 82 → ¬f 116 → False) ∧ (f 107 → f 120 → f 127 → False) ∧ (¬f 32 → ¬f 94 → f 127 → False) ∧ (f 26 → ¬f 43 → ¬f 120 → False) ∧ (¬f 20 → f 87 → ¬f 116 → False) ∧ (¬f 20 → f 94 → ¬f 116 → False) ∧ (¬f 64 → f 120 → f 127 → False) ∧ (f 32 → ¬f 43 → ¬f 52 → False) ∧ (f 20 → f 52 → ¬f 120 → False) ∧ (f 70 → ¬f 75 → ¬f 90 → False) ∧ (f 78 → f 83 → ¬f 104 → False) ∧ (f 86 → f 94 → f 126 → False) ∧ (f 82 → f 86 → f 90 → False) ∧ (f 20 → f 51 → f 52 → False) ∧ (f 20 → f 50 → f 52 → False) ∧ (f 23 → f 31 → f 63 → False) ∧ (f 26 → f 42 → f 58 → False) ∧ (f 43 → f 47 → f 63 → False) ∧ (f 50 → f 52 → f 56 → False) ∧ (f 44 → False)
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
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 (f 51 → f 52 → f 56 → False) ∧ (f 22 → f 54 → f 56 → False) ∧ (¬f 56 → ¬f 120 → False) ∧ (¬f 42 → ¬f 106 → False) ∧ (¬f 63 → ¬f 127 → False) ∧ (¬f 62 → ¬f 126 → False) ∧ (¬f 74 → ¬f 106 → False) ∧ (¬f 75 → ¬f 107 → False) ∧ (¬f 43 → ¬f 107 → False) ∧ (¬f 74 → ¬f 75 → False) ∧ (¬f 22 → ¬f 86 → False) ∧ (¬f 23 → ¬f 87 → False) ∧ (¬f 26 → ¬f 90 → False) ∧ (f 104 → f 120 → False) ∧ (¬f 75 → f 106 → False) ∧ (¬f 70 → f 120 → False) ∧ (f 116 → f 127 → False) ∧ (f 120 → f 126 → False) ∧ (f 52 → f 116 → False) ∧ (f 75 → f 107 → False) ∧ (¬f 75 → f 87 → False) ∧ (f 64 → ¬f 94 → False) ∧ (f 20 → f 28 → False) ∧ (f 26 → f 28 → False) ∧ (f 59 → f 63 → False) ∧ (f 46 → f 62 → False) ∧ (f 34 → f 42 → False) ∧ (f 63 → f 64 → False) ∧ (f 62 → f 64 → False) ∧ (f 75 → f 83 → False) ∧ (f 75 → f 79 → False) ∧ (f 11 → f 75 → False) ∧ (f 56 → f 64 → False) ∧ (f 42 → f 46 → False) ∧ (f 16 → f 32 → False) ∧ (f 43 → f 59 → False) ∧ (f 14 → f 16 → False) ∧ (f 15 → f 16 → False) ∧ (f 10 → f 74 → False) ∧ (¬f 76 → False) ∧ (¬f 48 → False) ∧ (f 100 → False) ∧ (¬f 27 → False) ∧ (f 92 → False) ∧ (f 36 → False) ∧ (f 99 → False)
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro g0 g1 g2 g3 ex
  obtain ⟨z,w,d,h⟩ := ex
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
  obtain ⟨p6003399,p6092836,p6092868,p6081694,p6092502,p6092783,p6092714,p6092566,p5374102,p6092958,p6085181,p6092607,p6079106,p6090853⟩ := g0 z w d h
  obtain ⟨p6092547,p6092733,p6092621,p6092539,p6092667,p5396943,p6092560,p6092855,p6092628,p6092758,p6092898,p6092650,p6092558,p6092524,p6092534,p6092726,p6092511,p6092514,p6092531,p6092608,p6092613⟩ := g1 z w d h
  obtain ⟨p6092506,p6084010,p6092504,p6092575,p6092585,p6092589,p6092616,p6092512,p6092525,p6092623,p6081009,p6092490,p6092536,p6092569,p6092583,p6092639,p6092653,p6092660,p6092685,p5981604,p6092618,p6092637,p6092644,p6092498,p6092440,p6092452,p6092453,p6092466,p6092474,p6092486,p6092493,p6062171⟩ := g2 z w d h
  obtain ⟨p6092495,p6092500,p6092448,p6092450,p6092451,p6092463,p6092556,p6092598,p6092638,p6092438,p6092442,p6092444,p6092446,p6092469,p6092522,p6092580,p6092671,p6092687,p2934194,p6092479,p6092528,p6092633,p6092455,p6092457,p6092459,p6092461,p6092468,p6092471,p6092473,p6092475,p6092477,p6092481,p6092483,p6092485,p6092487,p6092492,p6092496,p6092497,p6092603,p6062169,p6074236,p6092415,p6092425,p6085414,p6092369,p6092427⟩ := g3 z w d h
  have p6092688 : (f 43 → ¬f 47 → f 56 → f 63 → ¬f 64 → ¬f 127 → f 176 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092425 (fun t => p5374102 t u0 u1 u2 u3 u4 u5 u6)
  have p6092699 : (¬f 52 → f 56 → f 63 → ¬f 120 → f 176 → False) := fun u0 u1 u2 u3 u4 => p6074236 (fun t => p5396943 t u0 u1 u2 u3 u4)
  have p6092703 : (f 23 → f 27 → f 32 → ¬f 36 → f 42 → f 43 → ¬f 44 → f 48 → ¬f 52 → f 56 → f 76 → ¬f 90 → ¬f 100 → ¬f 106 → ¬f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p6003399 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p6085414 t) u12 u13 u14 u15
  have p6092704 : (f 23 → f 27 → f 32 → ¬f 36 → f 42 → f 43 → ¬f 44 → f 48 → ¬f 52 → f 56 → f 76 → ¬f 90 → ¬f 106 → ¬f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p6092703 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p6092415 t) u12 u13 u14
  have p6092705 : (f 23 → f 32 → ¬f 36 → f 42 → f 43 → ¬f 44 → f 48 → ¬f 52 → f 56 → f 76 → ¬f 90 → ¬f 106 → ¬f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p6092425 (fun t => p6092704 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13)
  have p6092706 : (f 23 → f 32 → f 42 → f 43 → ¬f 44 → f 48 → ¬f 52 → f 56 → f 76 → ¬f 90 → ¬f 106 → ¬f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092705 u0 u1 (fun t => p6092369 t) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p6092707 : (f 23 → f 32 → f 42 → f 43 → ¬f 44 → ¬f 52 → f 56 → f 76 → ¬f 90 → ¬f 106 → ¬f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6074236 (fun t => p6092706 u0 u1 u2 u3 u4 t u5 u6 u7 u8 u9 u10 u11)
  have p6092708 : (f 23 → f 32 → f 42 → f 43 → ¬f 52 → f 56 → f 76 → ¬f 90 → ¬f 106 → ¬f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092707 u0 u1 u2 u3 (fun t => p6062171 t) u4 u5 u6 u7 u8 u9 u10
  have p6092709 : (f 23 → f 32 → f 42 → f 43 → ¬f 52 → f 56 → ¬f 90 → ¬f 106 → ¬f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6062169 (fun t => p6092708 u0 u1 u2 u3 u4 u5 t u6 u7 u8 u9)
  have p6092710 : (f 20 → f 27 → ¬f 52 → f 62 → ¬f 100 → ¬f 188 → False) := fun u0 u1 u2 u3 u4 u5 => p6079106 u0 u1 (fun t => p6092369 t) u2 u3 u4 u5
  have p6092711 : (f 20 → f 27 → ¬f 52 → f 62 → ¬f 188 → False) := fun u0 u1 u2 u3 u4 => p6092710 u0 u1 u2 u3 (fun t => p6092415 t) u4
  have p6092712 : (f 20 → ¬f 52 → f 62 → ¬f 188 → False) := fun u0 u1 u2 u3 => p6092425 (fun t => p6092711 u0 t u1 u2 u3)
  have p6092715 : (f 20 → f 23 → ¬f 50 → f 55 → f 62 → f 103 → f 120 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092714 u0 u1 u2 u3 u4 (fun t => p6092427 t) u5 u6 u7
  have p6092716 : (f 20 → f 23 → ¬f 50 → f 55 → f 62 → f 120 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6090853 (fun t => p6092715 u0 u1 u2 u3 u4 t u5 u6)
  have p6092717 : (f 20 → f 23 → ¬f 36 → f 62 → ¬f 100 → ¬f 126 → ¬f 127 → ¬f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092425 (fun t => p6081694 u0 u1 t u2 u3 u4 u5 u6 u7)
  have p6092718 : (f 20 → f 23 → f 62 → ¬f 100 → ¬f 126 → ¬f 127 → ¬f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092717 u0 u1 (fun t => p6092369 t) u2 u3 u4 u5 u6
  have p6092719 : (f 20 → f 23 → f 62 → ¬f 126 → ¬f 127 → ¬f 188 → False) := fun u0 u1 u2 u3 u4 u5 => p6092718 u0 u1 u2 (fun t => p6092415 t) u3 u4 u5
  have p6092720 : (¬f 43 → ¬f 90 → f 127 → False) := fun u0 u1 u2 => p6084010 (fun t => p6092369 t) u0 u1 u2
  have p6092721 : (f 20 → ¬f 52 → f 62 → ¬f 64 → ¬f 100 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p6085181 u0 (fun t => p6092369 t) u1 u2 u3 u4 u5
  have p6092722 : (f 20 → ¬f 52 → f 62 → ¬f 64 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 => p6092721 u0 u1 u2 u3 (fun t => p6092415 t) u4
  have p6092727 : (¬f 10 → f 42 → ¬f 52 → f 62 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 => p6092616 u1 u2 u3 (fun t => p6092726 u0 u1 u3 u4 t)
  have p6092728 : (¬f 10 → ¬f 52 → f 62 → ¬f 106 → False) := fun u0 u1 u2 u3 => p6092450 (fun t => p6092727 u0 t u1 u2 u3) u3
  have p6092729 : (¬f 10 → ¬f 52 → f 62 → ¬f 75 → False) := fun u0 u1 u2 u3 => p6092728 u0 u1 u2 (fun t => p6092522 u3 t)
  have p6092730 : (¬f 52 → f 62 → f 74 → ¬f 75 → False) := fun u0 u1 u2 u3 => p6092729 (fun t => p6092603 t u2) u0 u1 u3
  have p6092731 : (¬f 52 → f 62 → ¬f 75 → False) := fun u0 u1 u2 => p6092438 (fun t => p6092730 u0 u1 t u2) u2
  have p6092734 : (f 23 → f 32 → f 42 → f 43 → ¬f 52 → f 56 → f 86 → ¬f 94 → f 104 → ¬f 106 → ¬f 116 → ¬f 118 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092709 u0 u1 u2 u3 u4 u5 (fun t => p6092733 u1 u6 t u7 u8 u10 u11) u9 u10 u12
  have p6092735 : (f 23 → f 32 → f 42 → ¬f 52 → f 56 → f 86 → ¬f 94 → f 104 → ¬f 106 → ¬f 116 → ¬f 118 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p5981604 u1 (fun t => p6092734 u0 u1 u2 t u3 u4 u5 u6 u7 u8 u9 u10 u11) u3
  have p6092736 : (¬f 22 → f 23 → f 32 → f 42 → ¬f 52 → f 56 → ¬f 94 → f 104 → ¬f 106 → ¬f 116 → ¬f 118 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092442 u0 (fun t => p6092735 u1 u2 u3 u4 u5 t u6 u7 u8 u9 u10 u11)
  have p6092737 : (¬f 22 → f 23 → ¬f 24 → f 32 → f 42 → ¬f 52 → f 56 → ¬f 64 → ¬f 94 → ¬f 106 → f 107 → ¬f 116 → ¬f 118 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p6092566 u2 u5 u6 u7 (fun t => p6092736 u0 u1 u3 u4 u5 u6 u8 t u9 u11 u12 u13) u10 u13 u14
  have p6092738 : (¬f 22 → f 23 → ¬f 24 → f 42 → ¬f 52 → f 56 → ¬f 64 → ¬f 94 → ¬f 106 → f 107 → ¬f 116 → ¬f 118 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p6092583 (fun t => p6092737 u0 u1 u2 t u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13) u7 u13
  have p6092739 : (¬f 22 → f 23 → ¬f 24 → f 42 → ¬f 52 → f 56 → ¬f 64 → ¬f 94 → ¬f 106 → f 107 → ¬f 118 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092738 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p6092671 t u12) u10 u11 u12
  have p6092740 : (¬f 22 → f 23 → ¬f 24 → f 42 → ¬f 52 → f 56 → ¬f 64 → ¬f 94 → ¬f 106 → f 107 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092739 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p6092621 u2 u4 u5 u6 t u10) u10 u11
  have p6092741 : (f 23 → ¬f 24 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → f 56 → ¬f 64 → ¬f 94 → ¬f 106 → f 107 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092740 (fun t => p6092547 t u2 u4 u5 u6 u7 u11) u0 u1 u3 u5 u6 u7 u8 u9 u10 u11 u12
  have p6092742 : (f 23 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → f 56 → ¬f 64 → ¬f 94 → ¬f 106 → f 107 → ¬f 120 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092741 u0 (fun t => p6092623 t u5 u11 u12) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u12
  have p6092743 : (f 23 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → f 56 → ¬f 94 → ¬f 106 → f 107 → ¬f 120 → f 126 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092742 u0 u1 u2 u3 u4 u5 (fun t => p6092633 t u6) u6 u7 u8 u9 u10 u11
  have p6092744 : (f 23 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → f 56 → ¬f 87 → ¬f 94 → ¬f 106 → f 107 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092613 u4 u6 u10 (fun t => p6092743 u0 u1 u2 u3 u4 u5 u7 u8 u9 u10 u11 t)
  have p6092745 : (f 23 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → ¬f 87 → ¬f 94 → ¬f 106 → f 107 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092448 (fun t => p6092744 u0 u1 u2 u3 u4 t u5 u6 u7 u8 u9 u10) u9
  have p6092746 : (f 23 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → f 74 → ¬f 87 → ¬f 106 → f 107 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092745 u0 u1 u2 u3 u4 u6 (fun t => p6092589 u5 t u7 u10) u7 u8 u9 u10
  have p6092747 : (f 23 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → f 74 → ¬f 87 → ¬f 106 → f 107 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092746 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p6092687 t u9) u9
  have p6092748 : (f 23 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → ¬f 62 → f 74 → ¬f 87 → ¬f 106 → f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092463 u5 (fun t => p6092747 u0 u1 u2 u3 u4 u6 u7 u8 u9 t)
  have p6092749 : (f 23 → ¬f 34 → f 42 → ¬f 46 → ¬f 52 → f 74 → ¬f 75 → ¬f 87 → ¬f 106 → f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092748 u0 u1 u2 u3 u4 (fun t => p6092731 u4 t u6) u5 u7 u8 u9
  have p6092750 : (f 23 → ¬f 34 → f 42 → ¬f 52 → f 74 → ¬f 75 → ¬f 87 → ¬f 106 → f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092749 u0 u1 u2 (fun t => p6092485 u2 t) u3 u4 u5 u6 u7 u8
  have p6092751 : (f 23 → f 42 → ¬f 52 → f 74 → ¬f 75 → ¬f 87 → ¬f 106 → f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092750 u0 (fun t => p6092468 t u1) u1 u2 u3 u4 u5 u6 u7
  have p6092752 : (f 42 → ¬f 52 → f 74 → ¬f 75 → ¬f 87 → ¬f 106 → f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092444 (fun t => p6092751 t u0 u1 u2 u3 u4 u5 u6) u4
  have p6092753 : (¬f 52 → f 74 → ¬f 75 → ¬f 87 → ¬f 106 → f 107 → False) := fun u0 u1 u2 u3 u4 u5 => p6092450 (fun t => p6092752 t u0 u1 u2 u3 u4 u5) u4
  have p6092754 : (¬f 52 → f 74 → ¬f 75 → ¬f 106 → f 107 → False) := fun u0 u1 u2 u3 u4 => p6092753 u0 u1 u2 (fun t => p6092528 u2 t) u3 u4
  have p6092755 : (¬f 52 → f 74 → ¬f 75 → ¬f 106 → False) := fun u0 u1 u2 u3 => p6092598 u2 (fun t => p6092754 u0 u1 u2 u3 t)
  have p6092756 : (¬f 52 → ¬f 75 → ¬f 106 → False) := fun u0 u1 u2 => p6092438 (fun t => p6092755 u0 t u1 u2) u1
  have p6092757 : (¬f 52 → ¬f 75 → False) := fun u0 u1 => p6092756 u0 u1 (fun t => p6092522 u1 t)
  have p6092759 : (f 42 → f 43 → ¬f 46 → ¬f 64 → ¬f 127 → f 188 → False) := fun u0 u1 u2 u3 u4 u5 => p6092451 (fun t => p6092758 u0 u1 u2 t u3 u5) u4
  have p6092760 : (f 20 → f 42 → f 43 → ¬f 46 → ¬f 52 → ¬f 64 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092534 u0 u2 u4 u5 (fun t => p6092759 u1 u2 u3 u5 u6 t)
  have p6092761 : (f 20 → f 42 → f 43 → ¬f 46 → ¬f 52 → ¬f 64 → f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092760 u0 u1 u2 u3 u4 u5 (fun t => p6092671 u6 t)
  have p6092762 : (f 42 → f 43 → ¬f 46 → ¬f 52 → ¬f 64 → ¬f 83 → f 86 → f 90 → f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092512 (fun t => p6092761 t u0 u1 u2 u3 u4 u8) u5 u6 u7
  have p6092763 : (f 42 → f 43 → ¬f 46 → ¬f 52 → ¬f 64 → ¬f 83 → f 86 → f 90 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092585 u5 u6 u7 (fun t => p6092762 u0 u1 u2 u3 u4 u5 u6 u7 t)
  have p6092764 : (¬f 26 → f 42 → f 43 → ¬f 46 → ¬f 52 → ¬f 64 → ¬f 83 → f 86 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092446 u0 (fun t => p6092763 u1 u2 u3 u4 u5 u6 u7 t)
  have p6092765 : (f 42 → f 43 → ¬f 46 → ¬f 52 → f 58 → ¬f 64 → ¬f 83 → f 86 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092764 (fun t => p6092474 t u0 u4) u0 u1 u2 u3 u5 u6 u7
  have p6092766 : (¬f 10 → ¬f 34 → f 42 → f 43 → ¬f 46 → ¬f 52 → ¬f 59 → ¬f 64 → ¬f 83 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092502 u0 u1 u2 u4 u5 (fun t => p6092765 u2 u3 u4 u5 t u7 u8 u9) u6 u7 u10
  have p6092767 : (¬f 10 → ¬f 34 → f 42 → f 43 → ¬f 52 → ¬f 59 → ¬f 64 → ¬f 83 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092766 u0 u1 u2 u3 (fun t => p6092485 u2 t) u4 u5 u6 u7 u8 u9
  have p6092768 : (¬f 10 → f 42 → f 43 → ¬f 52 → ¬f 59 → ¬f 64 → ¬f 83 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092767 u0 (fun t => p6092468 t u1) u1 u2 u3 u4 u5 u6 u7 u8
  have p6092769 : (f 42 → f 43 → ¬f 52 → ¬f 59 → ¬f 64 → f 74 → ¬f 83 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092768 (fun t => p6092603 t u5) u0 u1 u2 u3 u4 u6 u7 u8
  have p6092770 : (f 43 → ¬f 52 → ¬f 59 → ¬f 64 → f 74 → ¬f 83 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092450 (fun t => p6092769 t u0 u1 u2 u3 u4 u5 u6 u7) u7
  have p6092771 : (f 43 → ¬f 52 → ¬f 59 → ¬f 64 → ¬f 83 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092556 (fun t => p6092770 u0 u1 u2 u3 t u4 u5 u6) u6
  have p6092772 : (f 43 → ¬f 52 → ¬f 59 → ¬f 64 → f 75 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092771 u0 u1 u2 u3 (fun t => p6092475 u4 t) u5 u6
  have p6092773 : (f 43 → ¬f 52 → ¬f 64 → f 75 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 => p6092772 u0 u1 (fun t => p6092492 u0 t) u2 u3 u4 u5
  have p6092774 : (¬f 52 → ¬f 64 → f 75 → f 86 → ¬f 106 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 => p6092638 (fun t => p6092773 t u0 u1 u2 u3 u4) u5
  have p6092775 : (¬f 52 → ¬f 64 → f 75 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 => p6092774 u0 u1 u2 u3 u4 (fun t => p6092479 u2 t)
  have p6092776 : (¬f 52 → ¬f 64 → f 86 → ¬f 106 → False) := fun u0 u1 u2 u3 => p6092757 u0 (fun t => p6092775 u0 u1 t u2 u3)
  have p6092777 : (¬f 22 → ¬f 52 → ¬f 64 → ¬f 106 → False) := fun u0 u1 u2 u3 => p6092442 u0 (fun t => p6092776 u1 u2 t u3)
  have p6092778 : (¬f 52 → f 56 → ¬f 64 → ¬f 106 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 => p6092777 (fun t => p6092524 t u0 u1 u2 u4) u0 u2 u3
  have p6092779 : (¬f 52 → f 56 → ¬f 106 → ¬f 120 → False) := fun u0 u1 u2 u3 => p6092778 u0 u1 (fun t => p6092483 u1 t) u2 u3
  have p6092780 : (¬f 52 → ¬f 106 → ¬f 120 → False) := fun u0 u1 u2 => p6092448 (fun t => p6092779 u0 t u1 u2) u2
  have p6092784 : (¬f 11 → ¬f 14 → f 16 → f 26 → ¬f 28 → ¬f 59 → f 63 → f 109 → f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092783 u0 u1 (fun t => p6092497 t u2) u3 u4 u5 u6 u7 u8
  have p6092785 : (¬f 11 → f 16 → f 26 → ¬f 28 → ¬f 59 → f 63 → f 109 → f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092784 u0 (fun t => p6092496 t u1) u1 u2 u3 u4 u5 u6 u7
  have p6092786 : (¬f 11 → f 16 → f 26 → ¬f 28 → ¬f 59 → f 63 → ¬f 78 → f 87 → f 95 → f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092504 u6 u7 u8 (fun t => p6092785 u0 u1 u2 u3 u4 u5 t u9)
  have p6092787 : (¬f 11 → f 16 → f 26 → ¬f 28 → f 43 → ¬f 59 → f 63 → ¬f 78 → f 87 → ¬f 94 → f 126 → ¬f 176 → f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092667 u4 u6 u9 (fun t => p6092786 u0 u1 u2 u3 u5 u6 u7 u8 t u12) u10 u11
  have p6092788 : (¬f 11 → f 16 → f 26 → ¬f 28 → f 43 → ¬f 52 → f 56 → ¬f 59 → f 63 → ¬f 78 → f 87 → ¬f 94 → ¬f 120 → f 126 → f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p6092787 u0 u1 u2 u3 u4 u7 u8 u9 u10 u11 u13 (fun t => p6092699 u5 u6 u8 u12 t) u14
  have p6092789 : (¬f 11 → f 16 → f 26 → ¬f 28 → f 43 → ¬f 52 → f 56 → ¬f 59 → f 63 → ¬f 64 → ¬f 78 → f 87 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p6092558 u2 u5 u7 u9 (fun t => p6092788 u0 u1 u2 u3 u4 u5 u6 u7 u8 u10 u11 u12 u13 u14 t)
  have p6092790 : (¬f 11 → f 16 → f 26 → f 43 → ¬f 52 → f 56 → ¬f 59 → f 63 → ¬f 64 → ¬f 78 → f 87 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p6092789 u0 u1 u2 (fun t => p6092457 u2 t) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p6092791 : (¬f 11 → f 26 → f 43 → ¬f 52 → f 56 → ¬f 59 → f 63 → ¬f 64 → ¬f 78 → f 87 → ¬f 94 → ¬f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p6092650 (fun t => p6092790 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u2 u7 u11 u13
  have p6092792 : (¬f 11 → f 26 → f 43 → ¬f 52 → f 56 → ¬f 59 → f 63 → ¬f 64 → ¬f 78 → ¬f 94 → ¬f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092613 u3 (fun t => p6092791 u0 u1 u2 u3 u4 u5 u6 u7 u8 t u9 u10 u11 u12) u10 u12
  have p6092793 : (¬f 11 → f 26 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 64 → ¬f 78 → ¬f 94 → ¬f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092451 (fun t => p6092792 u0 u1 u2 u3 u4 u5 t u6 u7 u8 u9 u10 u11) u11
  have p6092794 : (¬f 11 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 64 → ¬f 78 → ¬f 90 → ¬f 94 → ¬f 120 → f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092446 (fun t => p6092793 u0 t u1 u2 u3 u4 u5 u6 u8 u9 u10 u11) u7
  have p6092795 : (¬f 11 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 64 → ¬f 78 → ¬f 90 → ¬f 94 → f 116 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092794 u0 u1 u2 u3 u4 u5 u6 u7 u8 u10 u11 (fun t => p6092671 u9 t)
  have p6092796 : (¬f 11 → ¬f 20 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 64 → ¬f 78 → ¬f 83 → f 86 → ¬f 94 → f 116 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p6092795 u0 u2 u3 u4 u5 u6 u7 (fun t => p6092512 u1 u8 u9 t) u10 u11 u12 u13
  have p6092797 : (¬f 11 → ¬f 20 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 64 → ¬f 78 → ¬f 83 → f 86 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092490 u1 u8 (fun t => p6092796 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 t u11 u12)
  have p6092798 : (¬f 20 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 64 → f 75 → ¬f 78 → ¬f 83 → f 86 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092797 (fun t => p6092481 t u6) u0 u1 u2 u3 u4 u5 u7 u8 u9 u10 u11 u12
  have p6092799 : (¬f 20 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 64 → f 75 → ¬f 78 → f 86 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092798 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p6092475 u6 t) u8 u9 u10 u11
  have p6092800 : (¬f 20 → f 43 → ¬f 52 → f 56 → ¬f 64 → f 75 → ¬f 78 → f 86 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092799 u0 u1 u2 u3 (fun t => p6092492 u1 t) u4 u5 u6 u7 u8 u9 u10
  have p6092801 : (¬f 20 → ¬f 52 → f 56 → ¬f 64 → f 75 → ¬f 78 → f 86 → ¬f 94 → ¬f 107 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092638 (fun t => p6092800 u0 t u1 u2 u3 u4 u5 u6 u7 u9 u10) u8
  have p6092802 : (¬f 20 → ¬f 52 → f 56 → ¬f 64 → f 75 → ¬f 78 → f 86 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092801 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p6092479 u4 t) u8 u9
  have p6092803 : (¬f 20 → ¬f 52 → f 56 → ¬f 64 → ¬f 78 → f 86 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092757 u1 (fun t => p6092802 u0 u1 u2 u3 t u4 u5 u6 u7 u8)
  have p6092804 : (¬f 20 → ¬f 52 → f 56 → ¬f 64 → ¬f 78 → f 86 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092803 u0 u1 u2 u3 u4 u5 (fun t => p6092498 u5 t u7) u6 u7
  have p6092805 : (¬f 20 → ¬f 52 → f 56 → ¬f 64 → f 86 → f 106 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092804 u0 u1 u2 u3 (fun t => p6092525 t u4 u5 u7) u4 u6 u7
  have p6092806 : (¬f 20 → ¬f 52 → f 56 → ¬f 64 → f 86 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092780 u1 (fun t => p6092805 u0 u1 u2 u3 u4 t u5 u6) u5
  have p6092807 : (¬f 20 → ¬f 22 → ¬f 52 → f 56 → ¬f 64 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092442 u1 (fun t => p6092806 u0 u2 u3 u4 t u5 u6)
  have p6092808 : (¬f 20 → ¬f 52 → f 56 → ¬f 64 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p6092807 u0 (fun t => p6092524 t u1 u2 u3 u4) u1 u2 u3 u4 u5
  have p6092809 : (¬f 20 → ¬f 52 → f 56 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 => p6092808 u0 u1 u2 (fun t => p6092483 u2 t) u3 u4
  have p6092810 : (¬f 20 → ¬f 52 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 => p6092448 (fun t => p6092809 u0 u1 t u2 u3) u2
  have p6092811 : (¬f 20 → ¬f 52 → f 126 → False) := fun u0 u1 u2 => p6092810 u0 u1 (fun t => p6092687 t u2) u2
  have p6092837 : (f 20 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 78 → ¬f 79 → ¬f 94 → f 106 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p6092836 u0 (fun t => p6092455 u0 t) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p6092838 : (f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 78 → ¬f 79 → ¬f 94 → f 106 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092811 (fun t => p6092837 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u1 u12
  have p6092839 : (f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 79 → f 86 → ¬f 94 → f 106 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p6092838 u0 u1 u2 u3 u4 u5 u6 (fun t => p6092525 t u8 u10 u12) u7 u9 u10 u11 u12
  have p6092840 : (f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 79 → f 86 → ¬f 94 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092780 u1 (fun t => p6092839 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 t u10 u11) u10
  have p6092841 : (f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 79 → f 86 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092840 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p6092498 u8 t u10) u9 u10
  have p6092842 : (¬f 22 → f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 79 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092442 u0 (fun t => p6092841 u1 u2 u3 u4 u5 u6 u7 u8 t u9 u10)
  have p6092843 : (f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → ¬f 64 → f 75 → ¬f 79 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092842 (fun t => p6092524 t u1 u2 u5 u8) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have p6092844 : (f 43 → ¬f 52 → f 56 → ¬f 59 → ¬f 62 → f 75 → ¬f 79 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092843 u0 u1 u2 u3 u4 (fun t => p6092483 u2 t) u5 u6 u7 u8
  have p6092845 : (f 43 → ¬f 52 → ¬f 59 → ¬f 62 → f 75 → ¬f 79 → ¬f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092448 (fun t => p6092844 u0 u1 t u2 u3 u4 u5 u6 u7) u6
  have p6092846 : (f 43 → ¬f 52 → ¬f 59 → ¬f 62 → f 75 → ¬f 79 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092845 u0 u1 u2 u3 u4 u5 (fun t => p6092687 t u6) u6
  have p6092847 : (f 43 → ¬f 52 → ¬f 59 → ¬f 62 → f 75 → ¬f 79 → False) := fun u0 u1 u2 u3 u4 u5 => p6092463 u3 (fun t => p6092846 u0 u1 u2 u3 u4 u5 t)
  have p6092848 : (f 43 → ¬f 52 → ¬f 59 → ¬f 62 → f 75 → False) := fun u0 u1 u2 u3 u4 => p6092847 u0 u1 u2 u3 u4 (fun t => p6092477 u4 t)
  have p6092849 : (f 43 → ¬f 52 → ¬f 62 → f 75 → False) := fun u0 u1 u2 u3 => p6092848 u0 u1 (fun t => p6092492 u0 t) u2 u3
  have p6092850 : (¬f 52 → ¬f 62 → f 75 → ¬f 107 → False) := fun u0 u1 u2 u3 => p6092638 (fun t => p6092849 t u0 u1 u2) u3
  have p6092851 : (¬f 52 → ¬f 62 → f 75 → False) := fun u0 u1 u2 => p6092850 u0 u1 u2 (fun t => p6092479 u2 t)
  have p6092852 : (¬f 52 → ¬f 62 → False) := fun u0 u1 => p6092757 u0 (fun t => p6092851 u0 u1 t)
  have p6092856 : (f 20 → f 43 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092722 u0 u3 u4 u5 (fun t => p6092855 u1 u2 u4 u5 t u6)
  have p6092857 : (f 20 → f 43 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → False) := fun u0 u1 u2 u3 u4 u5 => p6092712 u0 u3 u4 (fun t => p6092856 u0 u1 u2 u3 u4 u5 t)
  have p6092858 : (f 20 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 => p6092638 (fun t => p6092857 u0 t u1 u2 u3 u4) u5
  have p6092859 : (f 20 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → f 75 → False) := fun u0 u1 u2 u3 u4 u5 => p6092858 u0 u1 u2 u3 u4 (fun t => p6092479 u5 t)
  have p6092860 : (f 20 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → False) := fun u0 u1 u2 u3 u4 => p6092757 u2 (fun t => p6092859 u0 u1 u2 u3 u4 t)
  have p6092861 : (f 20 → ¬f 46 → ¬f 52 → f 62 → False) := fun u0 u1 u2 u3 => p6092860 u0 u1 u2 u3 (fun t => p6092473 u3 t)
  have p6092862 : (f 20 → ¬f 52 → f 62 → False) := fun u0 u1 u2 => p6092861 u0 (fun t => p6092461 t u2) u1 u2
  have p6092863 : (f 20 → ¬f 52 → False) := fun u0 u1 => p6092852 u1 (fun t => p6092862 u0 u1 t)
  have p6092869 : (f 43 → ¬f 46 → ¬f 47 → ¬f 52 → f 62 → f 63 → ¬f 64 → ¬f 79 → ¬f 107 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092511 u0 u1 u4 u5 (fun t => p6092868 u0 u2 u3 u4 u5 u6 u7 u8 u9 u10 t)
  have p6092870 : (f 43 → ¬f 46 → ¬f 52 → f 62 → f 63 → ¬f 64 → ¬f 79 → ¬f 107 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092869 u0 u1 (fun t => p6092486 u0 t u4) u2 u3 u4 u5 u6 u7 u8 u9
  have p6092871 : (f 43 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → ¬f 79 → ¬f 107 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092451 (fun t => p6092870 u0 u1 u2 u3 t u4 u5 u6 u7 u8) u8
  have p6092872 : (f 43 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → ¬f 79 → ¬f 107 → f 116 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092871 u0 u1 u2 u3 u4 u5 u6 u8 (fun t => p6092671 u7 t)
  have p6092873 : (¬f 20 → f 43 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → ¬f 79 → ¬f 107 → f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092872 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p6092811 u0 u3 t)
  have p6092874 : (¬f 20 → f 43 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → ¬f 79 → ¬f 83 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092490 u0 u7 (fun t => p6092873 u0 u1 u2 u3 u4 u5 u6 u8 t)
  have p6092875 : (f 43 → ¬f 46 → ¬f 52 → f 62 → ¬f 64 → ¬f 79 → ¬f 83 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092874 (fun t => p6092863 t u2) u0 u1 u2 u3 u4 u5 u6 u7
  have p6092876 : (f 43 → ¬f 52 → f 62 → ¬f 64 → ¬f 79 → ¬f 83 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092875 u0 (fun t => p6092461 t u2) u1 u2 u3 u4 u5 u6
  have p6092877 : (f 43 → ¬f 52 → f 62 → ¬f 79 → ¬f 83 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 => p6092876 u0 u1 u2 (fun t => p6092473 u2 t) u3 u4 u5
  have p6092878 : (f 43 → ¬f 52 → ¬f 79 → ¬f 83 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 => p6092852 u1 (fun t => p6092877 u0 u1 t u2 u3 u4)
  have p6092879 : (¬f 52 → ¬f 79 → ¬f 83 → ¬f 107 → False) := fun u0 u1 u2 u3 => p6092638 (fun t => p6092878 t u0 u1 u2 u3) u3
  have p6092880 : (¬f 52 → f 75 → ¬f 79 → ¬f 107 → False) := fun u0 u1 u2 u3 => p6092879 u0 u2 (fun t => p6092475 u1 t) u3
  have p6092881 : (¬f 52 → f 75 → ¬f 79 → False) := fun u0 u1 u2 => p6092880 u0 u1 u2 (fun t => p6092479 u1 t)
  have p6092882 : (¬f 52 → f 75 → False) := fun u0 u1 => p6092881 u0 u1 (fun t => p6092477 u1 t)
  have p6092883 : (¬f 52 → False) := fun u0 => p6092757 u0 (fun t => p6092882 u0 t)
  have p6092884 : (f 116 → False) := fun u0 => p6092883 (fun t => p2934194 t u0)
  have p6092885 : (¬f 56 → f 126 → False) := fun u0 u1 => p6092448 u0 (fun t => p6092687 t u1)
  have p6092886 : (¬f 56 → ¬f 62 → False) := fun u0 u1 => p6092463 u1 (fun t => p6092885 u0 t)
  have p6092887 : (f 43 → ¬f 47 → ¬f 62 → f 63 → ¬f 64 → ¬f 127 → f 176 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092886 (fun t => p6092688 u0 u1 t u3 u4 u5 u6) u2
  have p6092888 : (¬f 10 → ¬f 34 → f 42 → f 43 → ¬f 47 → f 63 → ¬f 64 → ¬f 106 → ¬f 127 → f 176 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092887 u3 u4 (fun t => p6092539 u0 u1 u2 u4 t u7) u5 u6 u8 u9
  have p6092889 : (¬f 10 → ¬f 34 → f 42 → f 43 → ¬f 46 → ¬f 47 → f 63 → ¬f 64 → ¬f 106 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092560 u2 u3 u4 u6 u7 (fun t => p6092888 u0 u1 u2 u3 u5 u6 u7 u8 u9 t)
  have p6092890 : (¬f 10 → ¬f 34 → f 42 → f 43 → ¬f 46 → f 63 → ¬f 64 → ¬f 106 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092889 u0 u1 u2 u3 u4 (fun t => p6092486 u3 t u5) u5 u6 u7 u8
  have p6092891 : (¬f 10 → ¬f 34 → f 42 → f 43 → ¬f 46 → ¬f 64 → ¬f 106 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092451 (fun t => p6092890 u0 u1 u2 u3 u4 t u5 u6 u7) u7
  have p6092892 : (¬f 34 → f 42 → f 43 → ¬f 46 → ¬f 64 → f 74 → ¬f 106 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092891 (fun t => p6092603 t u5) u0 u1 u2 u3 u4 u6 u7
  have p6092893 : (¬f 34 → f 42 → f 43 → ¬f 46 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092438 (fun t => p6092892 u0 u1 u2 u3 u4 t u6 u7) u5
  have p6092894 : (f 42 → f 43 → ¬f 46 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092893 (fun t => p6092468 t u0) u0 u1 u2 u3 u4 u5 u6
  have p6092895 : (f 42 → f 43 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p6092894 u0 u1 (fun t => p6092485 u0 t) u2 u3 u4 u5
  have p6092896 : (f 43 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 => p6092450 (fun t => p6092895 t u0 u1 u2 u3 u4) u3
  have p6092897 : (f 43 → ¬f 64 → ¬f 75 → ¬f 127 → False) := fun u0 u1 u2 u3 => p6092896 u0 u1 u2 (fun t => p6092522 u2 t) u3
  have p6092899 : (¬f 10 → ¬f 16 → ¬f 34 → f 42 → f 43 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 64 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092607 u0 u1 u2 (fun t => p6092898 t u3 u4 u5 u6 u7) u3 u8 u9
  have p6092900 : (¬f 10 → ¬f 16 → f 23 → ¬f 34 → f 42 → f 43 → ¬f 50 → ¬f 51 → f 56 → ¬f 64 → ¬f 106 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092899 u0 u1 u3 u4 u5 u6 u7 (fun t => p6092531 u2 t u8 u9 u11) u9 u10
  have p6092901 : (¬f 10 → ¬f 16 → f 23 → ¬f 34 → f 42 → f 43 → ¬f 50 → f 52 → f 56 → ¬f 64 → ¬f 106 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092900 u0 u1 u2 u3 u4 u5 u6 (fun t => p6092495 t u7 u8) u8 u9 u10 u11
  have p6092902 : (¬f 10 → ¬f 16 → f 23 → ¬f 34 → f 42 → f 43 → f 52 → f 56 → ¬f 64 → ¬f 106 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092901 u0 u1 u2 u3 u4 u5 (fun t => p6092493 t u6 u7) u6 u7 u8 u9 u10
  have p6092903 : (¬f 10 → f 23 → f 32 → ¬f 34 → f 42 → f 43 → f 52 → f 56 → ¬f 64 → ¬f 106 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092902 u0 (fun t => p6092487 t u2) u1 u3 u4 u5 u6 u7 u8 u9 u10
  have p6092904 : (¬f 10 → f 23 → f 32 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 106 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092448 (fun t => p6092903 u0 u1 u2 u3 u4 u5 u6 t u7 u8 u9) u9
  have p6092905 : (¬f 10 → f 23 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 94 → ¬f 106 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092583 (fun t => p6092904 u0 u1 t u2 u3 u4 u5 u6 u8 u9) u7 u10
  have p6092906 : (¬f 10 → f 23 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 94 → ¬f 106 → f 107 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092905 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p6092569 u9 t u10) u10
  have p6092907 : (¬f 10 → f 23 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 94 → ¬f 106 → f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092897 u4 u6 u7 (fun t => p6092906 u0 u1 u2 u3 u4 u5 u6 u8 u9 u10 t)
  have p6092908 : (¬f 10 → ¬f 20 → f 23 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → f 107 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092907 u0 u2 u3 u4 u5 u6 u7 u8 (fun t => p6092660 u1 t u11) u9 u10
  have p6092909 : (¬f 10 → ¬f 20 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 87 → ¬f 106 → f 107 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p6092444 (fun t => p6092908 u0 u1 t u2 u3 u4 u5 u6 u7 u9 u10 u11) u8
  have p6092910 : (¬f 10 → ¬f 20 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → f 107 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092909 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p6092653 u1 t u10) u8 u9 u10
  have p6092911 : (¬f 10 → ¬f 20 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092598 u7 (fun t => p6092910 u0 u1 u2 u3 u4 u5 u6 u7 u8 t u9)
  have p6092912 : (¬f 20 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → f 74 → ¬f 75 → ¬f 106 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092911 (fun t => p6092603 t u6) u0 u1 u2 u3 u4 u5 u7 u8 u9
  have p6092913 : (¬f 20 → ¬f 34 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092438 (fun t => p6092912 u0 u1 u2 u3 u4 u5 t u6 u7 u8) u6
  have p6092914 : (¬f 20 → f 42 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092913 u0 (fun t => p6092468 t u1) u1 u2 u3 u4 u5 u6 u7
  have p6092915 : (¬f 20 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092450 (fun t => p6092914 u0 t u1 u2 u3 u4 u5 u6) u5
  have p6092916 : (¬f 20 → f 43 → f 52 → ¬f 64 → ¬f 75 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p6092915 u0 u1 u2 u3 u4 (fun t => p6092522 u4 t) u5
  have p6092917 : (¬f 20 → f 43 → f 52 → ¬f 64 → f 83 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p6092916 u0 u1 u2 u3 (fun t => p6092475 t u4) u5
  have p6092918 : (¬f 20 → f 43 → f 52 → ¬f 64 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 => p6092490 u0 (fun t => p6092917 u0 u1 u2 u3 t u4) u4
  have p6092919 : (¬f 20 → f 43 → ¬f 64 → ¬f 116 → False) := fun u0 u1 u2 u3 => p6092883 (fun t => p6092918 u0 u1 t u2 u3)
  have p6092920 : (¬f 20 → f 43 → ¬f 64 → False) := fun u0 u1 u2 => p6092919 u0 u1 u2 (fun t => p6092884 t)
  have p6092921 : (¬f 16 → ¬f 34 → f 42 → f 56 → ¬f 64 → ¬f 86 → False) := fun u0 u1 u2 u3 u4 u5 => p6092442 (fun t => p6092628 u0 t u1 u2 u3 u4) u5
  have p6092922 : (¬f 16 → ¬f 34 → f 42 → f 56 → ¬f 64 → f 82 → f 90 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092921 u0 u1 u2 u3 u4 (fun t => p6092440 u5 t u6)
  have p6092923 : (f 32 → ¬f 34 → f 42 → f 56 → ¬f 64 → f 82 → f 90 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092922 (fun t => p6092487 t u0) u1 u2 u3 u4 u5 u6
  have p6092924 : (f 32 → ¬f 34 → f 42 → ¬f 64 → f 82 → f 90 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092448 (fun t => p6092923 u0 u1 u2 t u3 u4 u5) u6
  have p6092925 : (f 32 → ¬f 34 → f 42 → ¬f 43 → ¬f 64 → f 82 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092720 u3 (fun t => p6092924 u0 u1 u2 u4 u5 t u6) u7
  have p6092926 : (¬f 34 → f 42 → ¬f 43 → ¬f 64 → f 82 → ¬f 94 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092583 (fun t => p6092925 t u0 u1 u2 u3 u4 u6 u7) u5 u7
  have p6092927 : (¬f 34 → f 42 → ¬f 43 → ¬f 64 → f 82 → ¬f 94 → f 107 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092926 u0 u1 u2 u3 u4 u5 (fun t => p6092569 u6 t u7) u7
  have p6092928 : (¬f 20 → ¬f 34 → f 42 → ¬f 43 → ¬f 64 → ¬f 94 → f 107 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092536 u0 (fun t => p6092927 u1 u2 u3 u4 t u5 u6 u8) u7
  have p6092929 : (¬f 20 → ¬f 34 → f 42 → ¬f 43 → ¬f 64 → f 107 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092928 u0 u1 u2 u3 u4 (fun t => p6092660 u0 t u6) u5 u6 u7
  have p6092930 : (¬f 20 → ¬f 34 → f 42 → ¬f 43 → ¬f 64 → ¬f 75 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092598 u5 (fun t => p6092929 u0 u1 u2 u3 u4 t u6 u7)
  have p6092931 : (¬f 20 → f 42 → ¬f 43 → ¬f 64 → ¬f 75 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092930 u0 (fun t => p6092468 t u1) u1 u2 u3 u4 u5 u6
  have p6092932 : (¬f 20 → ¬f 43 → ¬f 64 → ¬f 75 → ¬f 106 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092450 (fun t => p6092931 u0 t u1 u2 u3 u5 u6) u4
  have p6092933 : (¬f 20 → ¬f 43 → ¬f 64 → ¬f 75 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p6092932 u0 u1 u2 u3 (fun t => p6092522 u3 t) u4 u5
  have p6092934 : (¬f 20 → ¬f 43 → ¬f 64 → f 83 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p6092933 u0 u1 u2 (fun t => p6092475 t u3) u4 u5
  have p6092935 : (¬f 20 → ¬f 43 → ¬f 64 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 u4 => p6092490 u0 (fun t => p6092934 u0 u1 u2 t u3 u4) u3
  have p6092936 : (¬f 20 → ¬f 64 → ¬f 116 → f 127 → False) := fun u0 u1 u2 u3 => p6092935 u0 (fun t => p6092920 u0 t u1) u1 u2 u3
  have p6092937 : (¬f 20 → ¬f 64 → f 127 → False) := fun u0 u1 u2 => p6092936 u0 u1 (fun t => p6092884 t) u2
  have p6092938 : (¬f 22 → f 82 → f 90 → False) := fun u0 u1 u2 => p6092442 u0 (fun t => p6092440 u1 t u2)
  have p6092939 : (f 54 → f 56 → f 82 → f 90 → False) := fun u0 u1 u2 u3 => p6092938 (fun t => p6092500 t u0 u1) u2 u3
  have p6092940 : (¬f 26 → f 54 → f 56 → f 82 → False) := fun u0 u1 u2 u3 => p6092446 u0 (fun t => p6092939 u1 u2 u3 t)
  have p6092941 : (f 23 → ¬f 26 → f 56 → f 63 → f 82 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p6092514 u0 (fun t => p6092940 u1 t u2 u4) u2 u3 u5
  have p6092942 : (f 23 → ¬f 43 → f 56 → f 63 → f 82 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p6092941 u0 (fun t => p6092639 t u1 u5) u2 u3 u4 u5
  have p6092943 : (f 23 → ¬f 43 → f 63 → f 82 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 => p6092448 (fun t => p6092942 u0 u1 t u2 u3 u4) u4
  have p6092944 : (f 70 → ¬f 75 → ¬f 78 → f 82 → ¬f 104 → False) := fun u0 u1 u2 u3 u4 => p6092637 u0 u1 (fun t => p6092575 u2 u3 t u4)
  have p6092945 : (f 70 → ¬f 75 → f 82 → f 83 → ¬f 104 → False) := fun u0 u1 u2 u3 u4 => p6092944 u0 u1 (fun t => p6092644 t u3 u4) u2 u4
  have p6092946 : (¬f 75 → f 82 → f 83 → ¬f 104 → f 120 → False) := fun u0 u1 u2 u3 u4 => p6092580 (fun t => p6092945 t u0 u1 u2 u3) u4
  have p6092947 : (¬f 75 → f 82 → f 83 → f 120 → False) := fun u0 u1 u2 u3 => p6092946 u0 u1 u2 (fun t => p6092469 t u3) u3
  have p6092948 : (f 23 → ¬f 43 → f 63 → ¬f 75 → f 82 → f 83 → False) := fun u0 u1 u2 u3 u4 u5 => p6092943 u0 u1 u2 u4 (fun t => p6092947 u3 u4 u5 t)
  have p6092949 : (f 23 → ¬f 43 → ¬f 75 → f 82 → f 83 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p6092451 (fun t => p6092948 u0 u1 t u2 u3 u4) u5
  have p6092950 : (¬f 20 → f 23 → ¬f 43 → ¬f 64 → ¬f 75 → f 82 → f 83 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092949 u1 u2 u4 u5 u6 (fun t => p6092937 u0 u3 t)
  have p6092951 : (¬f 20 → f 23 → ¬f 64 → ¬f 75 → f 82 → f 83 → False) := fun u0 u1 u2 u3 u4 u5 => p6092950 u0 u1 (fun t => p6092920 u0 t u2) u2 u3 u4 u5
  have p6092952 : (¬f 20 → ¬f 64 → ¬f 75 → f 82 → f 83 → ¬f 87 → False) := fun u0 u1 u2 u3 u4 u5 => p6092444 (fun t => p6092951 u0 t u1 u2 u3 u4) u5
  have p6092953 : (¬f 20 → ¬f 64 → f 82 → f 83 → ¬f 87 → False) := fun u0 u1 u2 u3 u4 => p6092952 u0 u1 (fun t => p6092475 t u3) u2 u3 u4
  have p6092954 : (¬f 20 → ¬f 64 → f 83 → ¬f 87 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 => p6092536 u0 (fun t => p6092953 u0 u1 t u2 u3) u4
  have p6092955 : (¬f 20 → ¬f 64 → f 83 → ¬f 116 → False) := fun u0 u1 u2 u3 => p6092954 u0 u1 u2 (fun t => p6092653 u0 t u3) u3
  have p6092956 : (¬f 20 → ¬f 64 → ¬f 116 → False) := fun u0 u1 u2 => p6092490 u0 (fun t => p6092955 u0 u1 t u2) u2
  have p6092957 : (¬f 20 → ¬f 64 → False) := fun u0 u1 => p6092956 u0 u1 (fun t => p6092884 t)
  have p6092959 : (f 20 → f 23 → ¬f 31 → ¬f 50 → ¬f 59 → ¬f 61 → f 62 → ¬f 64 → f 120 → ¬f 127 → f 188 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092958 u2 (fun t => p6092716 u0 u1 u3 t u6 u8 u9) u4 u5 u7 u9 u10
  have p6092960 : (f 20 → f 23 → ¬f 31 → ¬f 50 → ¬f 59 → ¬f 61 → f 62 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092719 u0 u1 u6 u9 u10 (fun t => p6092959 u0 u1 u2 u3 u4 u5 u6 u7 u8 u10 t)
  have p6092961 : (f 20 → f 23 → ¬f 50 → ¬f 59 → ¬f 61 → f 62 → f 63 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6092960 u0 u1 (fun t => p6092466 u1 t u6) u2 u3 u4 u5 u7 u8 u9 u10
  have p6092962 : (f 20 → ¬f 50 → f 52 → ¬f 59 → ¬f 61 → f 62 → f 63 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p6081009 u0 (fun t => p6092961 u0 t u1 u3 u4 u5 u6 u7 u8 u9 u10) u2 u6
  have p6092963 : (f 20 → ¬f 50 → f 52 → ¬f 61 → f 62 → f 63 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092962 u0 u1 u2 (fun t => p6092459 t u5) u3 u4 u5 u6 u7 u8 u9
  have p6092964 : (f 20 → ¬f 50 → ¬f 51 → f 52 → f 62 → f 63 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p6092963 u0 u1 u3 (fun t => p6092608 u1 u2 t u4 u5) u4 u5 u6 u7 u8 u9
  have p6092965 : (f 20 → ¬f 50 → ¬f 51 → f 52 → f 62 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p6092451 (fun t => p6092964 u0 u1 u2 u3 u4 t u5 u6 u7 u8) u8
  have p6092966 : (f 20 → ¬f 50 → ¬f 51 → f 52 → ¬f 64 → f 120 → ¬f 126 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p6092463 (fun t => p6092965 u0 u1 u2 u3 t u4 u5 u6 u7) u6
  have p6092967 : (f 20 → ¬f 50 → ¬f 51 → f 52 → ¬f 64 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p6092966 u0 u1 u2 u3 u4 u5 u6 (fun t => p6092685 u4 u5 t)
  have p6092968 : (f 20 → ¬f 50 → ¬f 51 → f 52 → ¬f 64 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p6092967 u0 u1 u2 u3 u4 u5 (fun t => p6092687 u5 t)
  have p6092969 : (f 20 → ¬f 50 → f 52 → ¬f 64 → f 120 → False) := fun u0 u1 u2 u3 u4 => p6092968 u0 u1 (fun t => p6092452 u0 t u2) u2 u3 u4
  have p6092970 : (f 20 → f 52 → ¬f 64 → f 120 → False) := fun u0 u1 u2 u3 => p6092969 u0 (fun t => p6092453 u0 t u1) u1 u2 u3
  have p6092971 : (f 20 → f 52 → ¬f 64 → False) := fun u0 u1 u2 => p6092618 u0 u1 (fun t => p6092970 u0 u1 u2 t)
  have p6092972 : (f 52 → ¬f 64 → False) := fun u0 u1 => p6092957 (fun t => p6092971 t u0 u1) u1
  have p6092973 : (¬f 64 → False) := fun u0 => p6092883 (fun t => p6092972 t u0)
  have p6092974 : (f 56 → False) := fun u0 => p6092973 (fun t => p6092483 u0 t)
  have p6092975 : (f 63 → False) := fun u0 => p6092973 (fun t => p6092471 u0 t)
  have p6092976 : (¬f 120 → False) := fun u0 => p6092448 (fun t => p6092974 t) u0
  have p6092977 : (¬f 56 → ¬f 116 → f 127 → False) := fun u0 u1 u2 => p6092976 (fun t => p6092506 u0 u1 t u2)
  have p6092978 : (¬f 56 → f 127 → False) := fun u0 u1 => p6092977 u0 (fun t => p6092884 t) u1
  have p6092979 : (f 127 → False) := fun u0 => p6092978 (fun t => p6092974 t) u0
  have p6092980 : (¬f 127 → False) := fun u0 => p6092451 (fun t => p6092975 t) u0
  have p6092981 : (False) := p6092980 (fun t => p6092979 t)
  exact p6092981
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
