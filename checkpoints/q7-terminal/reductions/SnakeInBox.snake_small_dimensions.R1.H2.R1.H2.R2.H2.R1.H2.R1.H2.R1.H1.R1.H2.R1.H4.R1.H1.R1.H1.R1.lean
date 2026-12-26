import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
 let c := fun i j : Nat => j ≤ (([1,2,4,7,8,11] : List Nat).take i).countP (fun x => !w.contains x)
 (f 67 → ¬f 70 → f 76 → f 96 → f 103 → f 120 → False) ∧ (¬f 2 → ¬f 36 → ¬f 100 → False) ∧ (¬f 12 → ¬f 43 → ¬f 107 → False) ∧ (f 84 → f 96 → f 120 → f 126 → False) ∧ (f 48 → f 84 → f 96 → ¬f 100 → f 116 → f 127 → False) ∧ (¬f 12 → ¬f 63 → ¬f 127 → False) ∧ (f 12 → False) ∧ (¬f 67 → False) ∧ (f 112 → False) ∧ (f 124 → False) ∧ (¬f 60 → False) ∧ (¬f 76 → False) ∧ (f 44 → False) ∧ (f 68 → False) ∧ (¬f 96 → False) ∧ (f 80 → False) ∧ (¬f 48 → False) ∧ (¬f 84 → False) ∧ (f 92 → False) ∧ (¬f 103 → False) ∧ (f 36 → False) ∧ (f 100 → False) ∧ (¬f 38 → False) ∧ (¬f 27 → False) ∧ (f 99 → False) ∧ (¬f 42 → ¬f 106 → c 6 3 → False) ∧ (¬f 26 → ¬f 81 → ¬f 90 → c 6 3 → False)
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
 let c := fun i j : Nat => j ≤ (([1,2,4,7,8,11] : List Nat).take i).countP (fun x => !w.contains x)
 (f 3 → f 67 → False) ∧ (f 2 → f 10 → f 42 → f 74 → False) ∧ (f 67 → f 69 → False) ∧ (f 67 → f 73 → False) ∧ (f 10 → f 74 → f 76 → f 78 → False) ∧ (f 10 → f 66 → f 74 → f 76 → False) ∧ (f 10 → f 74 → f 76 → f 90 → False) ∧ (f 10 → f 74 → f 76 → f 106 → False) ∧ (f 90 → f 94 → f 96 → f 126 → False) ∧ (f 78 → f 94 → f 96 → f 126 → False) ∧ (¬f 26 → f 69 → ¬f 90 → False) ∧ (f 5 → ¬f 42 → ¬f 106 → False) ∧ (f 9 → ¬f 26 → ¬f 90 → False) ∧ (¬f 26 → f 81 → ¬f 90 → False) ∧ (¬f 26 → ¬f 42 → ¬f 90 → ¬f 106 → False) ∧ (¬f 42 → ¬f 66 → ¬f 67 → ¬f 106 → False) ∧ (¬f 10 → ¬f 66 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False) ∧ (f 26 → f 42 → ¬f 66 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False) ∧ (¬f 2 → ¬f 3 → ¬f 5 → ¬f 69 → ¬c 4 2 → False) ∧ (¬f 42 → ¬f 73 → ¬f 106 → c 4 2 → ¬c 6 3 → False) ∧ (f 2 → f 26 → ¬f 66 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False) ∧ (¬f 2 → ¬f 9 → ¬f 26 → ¬f 66 → ¬f 69 → ¬f 90 → ¬c 6 3 → False) ∧ (¬f 10 → ¬f 66 → f 74 → f 94 → f 96 → ¬f 106 → f 126 → False)
section
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro v1 v2 z w d h
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
  let c := fun i j : Nat => j ≤ (([1,2,4,7,8,11] : List Nat).take i).countP (fun x => !w.contains x)
  obtain ⟨p3926048,p4929196,p5186161,p5387149,p5423212,p5555292,p5846214,p5855348,p5959748,p6062164,p6062166,p6062169,p6062171,p6062173,p6074231,p6074233,p6074236,p6085411,p6085414,p6090853,p6092369,p6092415,p6092418,p6092425,p6092427,p359385,p1188313⟩ := v1 z w d h
  obtain ⟨p61,p553,p4139,p4142,p4593,p4596,p4598,p4599,p5514,p5519,p17068,p17083,p17132,p17189,p17273,p87579,p89873,p189207,p286446,p606922,p624163,p1193236,p1563868⟩ := v2 z w d h
  have p606923 : (¬f 42 → ¬f 73 → ¬f 106 → c 4 2 → False) := fun u0 u1 u2 u3 => p606922 u0 u1 u2 u3 (fun tmp => p359385 u0 u2 tmp)
  have p609878 : (¬f 2 → ¬f 3 → ¬f 5 → ¬f 42 → ¬f 69 → ¬f 73 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p286446 u0 u1 u2 u4 (fun tmp => p606923 u3 u5 u6 tmp)
  have p609879 : (¬f 2 → ¬f 3 → ¬f 42 → ¬f 69 → ¬f 73 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 => p609878 u0 u1 (fun tmp => p17083 tmp u2 u5) u2 u3 u4 u5
  have p609880 : (¬f 2 → ¬f 3 → ¬f 42 → f 67 → ¬f 73 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 => p609879 u0 u1 u2 (fun tmp => p4139 u3 tmp) u4 u5
  have p609881 : (¬f 2 → ¬f 3 → ¬f 42 → f 67 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 => p609880 u0 u1 u2 u3 (fun tmp => p4142 u3 tmp) u4
  have p609882 : (¬f 2 → ¬f 42 → f 67 → ¬f 106 → False) := fun u0 u1 u2 u3 => p609881 u0 (fun tmp => p61 tmp u2) u1 u2 u3
  have p680767 : (¬f 2 → ¬f 42 → ¬f 66 → ¬f 106 → False) := fun u0 u1 u2 u3 => p87579 u1 u2 (fun tmp => p609882 u0 u1 tmp u3) u3
  have p735087 : (¬f 2 → f 26 → ¬f 66 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p680767 u0 (fun tmp => p189207 u1 tmp u2 u3 u4 u5 u6) u2 u6
  have p752037 : (f 26 → ¬f 66 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 => p735087 (fun tmp => p624163 tmp u0 u1 u2 u3 u4 u5) u0 u1 u2 u3 u4 u5
  have p1193237 : (¬f 2 → ¬f 9 → ¬f 26 → ¬f 66 → ¬f 69 → ¬f 81 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p1193236 u0 u1 u2 u3 u4 u6 (fun tmp => p1188313 u2 u5 u6 tmp)
  have p1193238 : (¬f 2 → ¬f 9 → ¬f 26 → ¬f 66 → ¬f 81 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 u5 => p1193237 u0 u1 u2 u3 (fun tmp => p17068 u2 tmp u5) u4 u5
  have p1193239 : (¬f 2 → ¬f 9 → ¬f 26 → ¬f 66 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 => p1193238 u0 u1 u2 u3 (fun tmp => p17189 u2 tmp u4) u4
  have p1387148 : (¬f 2 → ¬f 26 → ¬f 66 → ¬f 90 → False) := fun u0 u1 u2 u3 => p1193239 u0 (fun tmp => p17132 tmp u1 u3) u1 u2 u3
  have p1567382 : (f 10 → ¬f 26 → f 42 → ¬f 66 → f 74 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 u5 => p1387148 (fun tmp => p553 tmp u0 u2 u4) u1 u3 u5
  have p1567383 : (f 10 → ¬f 26 → ¬f 66 → f 74 → ¬f 90 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 => p17273 u1 (fun tmp => p1567382 u0 u1 tmp u2 u3 u4) u4 u5
  have p1567384 : (f 10 → ¬f 66 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 => p1567383 u0 (fun tmp => p752037 tmp u1 u2 u3 u4 u5) u1 u2 u4 u5
  have p1569792 : (¬f 66 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 => p89873 (fun tmp => p1567384 tmp u0 u1 u2 u3 u4) u0 u1 u2 u3 u4
  have p2091886 : (f 10 → ¬f 66 → f 74 → f 76 → ¬f 90 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 => p1569792 u1 u2 (fun tmp => p4593 u0 u2 u3 tmp) u4 u5
  have p2091887 : (f 10 → ¬f 66 → f 74 → f 76 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 => p2091886 u0 u1 u2 u3 (fun tmp => p4598 u0 u2 u3 tmp) u4
  have p2614572 : (f 10 → ¬f 66 → f 74 → f 76 → False) := fun u0 u1 u2 u3 => p2091887 u0 u1 u2 u3 (fun tmp => p4599 u0 u2 u3 tmp)
  have p3926003 : (f 10 → f 74 → f 76 → False) := fun u0 u1 u2 => p2614572 u0 (fun tmp => p4596 u0 tmp u1 u2) u1 u2
  exact ⟨p3926003,p3926048,p4929196,p5186161,p5387149,p5423212,p5555292,p5846214,p5855348,p5959748,p6062164,p6062166,p6062169,p6062171,p6062173,p6074231,p6074233,p6074236,p6085411,p6085414,p6090853,p6092369,p6092415,p6092418,p6092425,p6092427⟩
end
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
