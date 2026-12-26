import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,20,36,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 12 → f 20 → ¬f 27 → ¬f 32 → f 36 → f 42 → ¬f 43 → ¬f 44 → ¬f 53 → ¬f 56 → ¬f 63 → ¬f 76 → ¬f 92 → f 96 → ¬f 106 → f 107 → ¬f 112 → ¬f 114 → ¬f 115 → ¬f 123 → f 124 → False) ∧ (f 20 → ¬f 27 → f 42 → ¬f 43 → f 56 → ¬f 60 → ¬f 76 → ¬f 92 → f 96 → ¬f 112 → ¬f 114 → ¬f 115 → ¬f 122 → ¬f 123 → f 124 → False) ∧ (f 20 → ¬f 27 → f 42 → f 43 → ¬f 44 → ¬f 58 → f 62 → ¬f 76 → ¬f 92 → f 96 → ¬f 112 → ¬f 115 → ¬f 123 → f 124 → f 127 → False) ∧ (f 12 → f 20 → ¬f 27 → ¬f 32 → f 42 → f 50 → ¬f 63 → ¬f 76 → f 96 → ¬f 106 → ¬f 114 → ¬f 124 → ¬f 127 → False) ∧ (¬f 27 → f 43 → ¬f 63 → ¬f 76 → f 96 → ¬f 100 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → ¬f 122 → f 124 → False) ∧ (f 12 → ¬f 27 → f 42 → ¬f 63 → ¬f 92 → f 96 → f 100 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → ¬f 127 → False) ∧ (f 12 → f 20 → ¬f 43 → ¬f 63 → ¬f 92 → ¬f 106 → ¬f 107 → f 112 → ¬f 114 → ¬f 122 → f 124 → False) ∧ (f 20 → ¬f 28 → f 32 → f 42 → f 62 → ¬f 63 → ¬f 96 → f 112 → ¬f 114 → ¬f 122 → f 124 → False) ∧ (¬f 32 → f 42 → ¬f 63 → ¬f 96 → ¬f 107 → f 112 → ¬f 114 → ¬f 115 → ¬f 122 → f 124 → False) ∧ (f 12 → ¬f 27 → f 43 → ¬f 63 → f 96 → f 112 → ¬f 114 → ¬f 115 → f 124 → ¬f 127 → False) ∧ (f 12 → f 20 → ¬f 27 → f 42 → ¬f 60 → ¬f 63 → f 96 → ¬f 106 → ¬f 124 → f 127 → False) ∧ (f 123 → f 124 → f 127 → False)
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,20,36,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 20 → f 42 → ¬f 60 → ¬f 63 → ¬f 96 → ¬f 106 → ¬f 114 → ¬f 124 → f 127 → False) ∧ (f 20 → f 42 → ¬f 63 → ¬f 96 → ¬f 106 → ¬f 114 → ¬f 124 → ¬f 127 → False) ∧ (f 20 → ¬f 76 → f 91 → ¬f 92 → f 96 → ¬f 123 → f 124 → f 127 → False) ∧ (f 20 → ¬f 96 → ¬f 106 → f 107 → ¬f 114 → ¬f 122 → f 124 → False) ∧ (f 42 → f 62 → ¬f 96 → ¬f 107 → ¬f 112 → ¬f 114 → f 124 → False) ∧ (f 20 → f 27 → ¬f 32 → f 42 → f 96 → ¬f 106 → ¬f 114 → False) ∧ (f 20 → ¬f 100 → ¬f 114 → ¬f 115 → f 116 → ¬f 120 → False) ∧ (¬f 92 → f 100 → f 112 → ¬f 122 → f 124 → f 127 → False) ∧ (f 20 → f 36 → ¬f 42 → ¬f 56 → ¬f 63 → ¬f 114 → False) ∧ (¬f 50 → ¬f 63 → ¬f 106 → ¬f 114 → ¬f 124 → False) ∧ (¬f 12 → ¬f 63 → ¬f 76 → ¬f 106 → ¬f 124 → False) ∧ (¬f 32 → ¬f 43 → ¬f 56 → ¬f 63 → ¬f 107 → False) ∧ (f 20 → ¬f 42 → f 56 → ¬f 63 → ¬f 114 → False) ∧ (¬f 12 → ¬f 32 → ¬f 63 → ¬f 127 → False) ∧ (¬f 43 → ¬f 63 → f 123 → f 124 → False) ∧ (f 58 → f 62 → ¬f 106 → ¬f 114 → False) ∧ (f 42 → ¬f 62 → ¬f 107 → f 124 → False) ∧ (f 96 → ¬f 116 → f 124 → f 127 → False) ∧ (¬f 12 → ¬f 27 → ¬f 32 → ¬f 91 → False) ∧ (¬f 36 → ¬f 56 → f 96 → f 124 → False) ∧ (f 96 → f 107 → f 112 → f 124 → False) ∧ (¬f 12 → ¬f 27 → f 92 → f 96 → False) ∧ (f 12 → f 42 → f 44 → ¬f 112 → False) ∧ (f 60 → ¬f 106 → f 127 → False)
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,20,36,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 36 → ¬f 42 → ¬f 56 → False) ∧ (¬f 27 → ¬f 43 → f 53 → False) ∧ (f 20 → f 28 → f 112 → False) ∧ (f 42 → f 43 → ¬f 62 → False) ∧ (f 92 → f 96 → f 124 → False) ∧ (f 115 → f 124 → False) ∧ (f 122 → f 124 → False) ∧ (f 76 → f 96 → False) ∧ (f 114 → False) ∧ (¬f 20 → False) ∧ (f 106 → False) ∧ (f 120 → False) ∧ (f 63 → False) ∧ (f 32 → False) ∧ (f 60 → False)
theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro g0 g1 g2 z inj adj a b c d e len hb hc hd sh he
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  obtain ⟨p2755818,p2755913,p2756078,p2755302,p2755932,p2755954,p2756150,p2753253,p2753337,p2756165,p2755653,p4502⟩ := g0 z inj adj a b c d e len hb hc hd sh he
  obtain ⟨p2749050,p2744251,p2755201,p2751150,p2752537,p2755179,p1868851,p309501,p2733714,p2753350,p2592824,p2379928,p2743185,p2732124,p15624,p1456286,p2566788,p2570120,p2570541,p1399936,p2570235,p2570154,p2599544,p2081034⟩ := g1 z inj adj a b c d e len hb hc hd sh he
  obtain ⟨p2728372,p1011687,p118095,p1652298,p2569906,p1562897,p2569932,p2570404,p2614025,p2722931,p2743190,p2756147,p2696166,p2753347,p2755664⟩ := g2 z inj adj a b c d e len hb hc hd sh he
  have p2732125 : (¬f 12 → ¬f 32 → ¬f 127 → False) := fun u0 u1 u2 => p2732124 u0 u1 (fun t => p2696166 t) u2
  have p2733715 : (f 20 → ¬f 42 → ¬f 56 → ¬f 63 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 => p2728372 (fun t => p2733714 u0 t u1 u2 u3 u4) u1 u2
  have p2733716 : (f 20 → ¬f 42 → ¬f 56 → ¬f 63 → False) := fun u0 u1 u2 u3 => p2733715 u0 u1 u2 u3 (fun t => p2614025 t)
  have p2733717 : (f 20 → ¬f 42 → ¬f 56 → False) := fun u0 u1 u2 => p2733716 u0 u1 u2 (fun t => p2696166 t)
  have p2733718 : (¬f 42 → ¬f 56 → False) := fun u0 u1 => p2722931 (fun t => p2733717 t u0 u1)
  have p2743186 : (f 20 → ¬f 42 → ¬f 63 → ¬f 114 → False) := fun u0 u1 u2 u3 => p2733718 u1 (fun t => p2743185 u0 u1 t u2 u3)
  have p2743187 : (¬f 42 → ¬f 63 → ¬f 114 → False) := fun u0 u1 u2 => p2722931 (fun t => p2743186 t u0 u1 u2)
  have p2743188 : (¬f 42 → ¬f 63 → False) := fun u0 u1 => p2743187 u0 u1 (fun t => p2614025 t)
  have p2743189 : (¬f 42 → False) := fun u0 => p2743188 u0 (fun t => p2696166 t)
  have p2744252 : (f 42 → ¬f 63 → ¬f 96 → ¬f 106 → ¬f 114 → ¬f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2722931 (fun t => p2744251 t u0 u1 u2 u3 u4 u5 u6)
  have p2744253 : (¬f 63 → ¬f 96 → ¬f 106 → ¬f 114 → ¬f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p2743189 (fun t => p2744252 t u0 u1 u2 u3 u4 u5)
  have p2744254 : (¬f 63 → ¬f 96 → ¬f 114 → ¬f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 => p2744253 u0 u1 (fun t => p2743190 t) u2 u3 u4
  have p2744255 : (¬f 96 → ¬f 114 → ¬f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 => p2744254 (fun t => p2696166 t) u0 u1 u2 u3
  have p2744256 : (¬f 96 → ¬f 124 → ¬f 127 → False) := fun u0 u1 u2 => p2744255 u0 (fun t => p2614025 t) u1 u2
  have p2749051 : (f 20 → f 42 → ¬f 63 → ¬f 96 → ¬f 106 → ¬f 114 → ¬f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2749050 u0 u1 (fun t => p2081034 t u4 u7) u2 u3 u4 u5 u6 u7
  have p2749052 : (f 20 → f 42 → ¬f 63 → ¬f 96 → ¬f 106 → ¬f 114 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2744256 u3 u6 (fun t => p2749051 u0 u1 u2 u3 u4 u5 u6 t)
  have p2749053 : (f 20 → f 42 → ¬f 63 → ¬f 96 → ¬f 106 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2749052 u0 u1 u2 u3 u4 (fun t => p2614025 t) u5
  have p2749054 : (f 20 → f 42 → ¬f 96 → ¬f 106 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p2749053 u0 u1 (fun t => p2696166 t) u2 u3 u4
  have p2749055 : (f 20 → f 42 → ¬f 96 → ¬f 124 → False) := fun u0 u1 u2 u3 => p2749054 u0 u1 u2 (fun t => p2743190 t) u3
  have p2749056 : (f 42 → ¬f 96 → ¬f 124 → False) := fun u0 u1 u2 => p2722931 (fun t => p2749055 t u0 u1 u2)
  have p2749057 : (¬f 96 → ¬f 124 → False) := fun u0 u1 => p2743189 (fun t => p2749056 t u0 u1)
  have p2751151 : (f 20 → ¬f 96 → ¬f 106 → f 107 → ¬f 114 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2751150 u0 u1 u2 u3 u4 (fun t => p2569932 t u5) u5
  have p2751152 : (f 20 → ¬f 96 → ¬f 106 → f 107 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 => p2749057 u1 (fun t => p2751151 u0 u1 u2 u3 u4 t)
  have p2751153 : (f 20 → ¬f 96 → f 107 → ¬f 114 → False) := fun u0 u1 u2 u3 => p2751152 u0 u1 (fun t => p2743190 t) u2 u3
  have p2751154 : (f 20 → ¬f 96 → f 107 → False) := fun u0 u1 u2 => p2751153 u0 u1 u2 (fun t => p2614025 t)
  have p2751155 : (¬f 96 → f 107 → False) := fun u0 u1 => p2722931 (fun t => p2751154 t u0 u1)
  have p2752538 : (f 42 → ¬f 96 → ¬f 107 → ¬f 112 → ¬f 114 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2566788 u0 (fun t => p2752537 u0 t u1 u2 u3 u4 u5) u2 u5
  have p2752539 : (f 42 → ¬f 96 → ¬f 112 → ¬f 114 → f 124 → False) := fun u0 u1 u2 u3 u4 => p2752538 u0 u1 (fun t => p2751155 u1 t) u2 u3 u4
  have p2752540 : (f 42 → ¬f 96 → ¬f 112 → ¬f 114 → False) := fun u0 u1 u2 u3 => p2749057 u1 (fun t => p2752539 u0 u1 u2 u3 t)
  have p2752541 : (¬f 96 → ¬f 112 → ¬f 114 → False) := fun u0 u1 u2 => p2743189 (fun t => p2752540 t u0 u1 u2)
  have p2752542 : (¬f 96 → ¬f 112 → False) := fun u0 u1 => p2752541 u0 u1 (fun t => p2614025 t)
  have p2753254 : (f 20 → ¬f 28 → f 32 → f 42 → f 62 → ¬f 63 → ¬f 96 → f 112 → ¬f 114 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2753253 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p2569932 t u9) u9
  have p2753255 : (f 20 → ¬f 28 → f 32 → f 42 → ¬f 63 → ¬f 96 → ¬f 107 → f 112 → ¬f 114 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2566788 u3 (fun t => p2753254 u0 u1 u2 u3 t u4 u5 u7 u8 u9) u6 u9
  have p2753256 : (f 20 → ¬f 28 → f 32 → f 42 → ¬f 63 → ¬f 96 → f 112 → ¬f 114 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2753255 u0 u1 u2 u3 u4 u5 (fun t => p2751155 u5 t) u6 u7 u8
  have p2753257 : (f 20 → ¬f 28 → f 32 → f 42 → ¬f 63 → ¬f 96 → f 112 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2749057 u5 (fun t => p2753256 u0 u1 u2 u3 u4 u5 u6 u7 t)
  have p2753258 : (f 20 → f 32 → f 42 → ¬f 63 → ¬f 96 → f 112 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2753257 u0 (fun t => p118095 u0 t u5) u1 u2 u3 u4 u5 u6
  have p2753259 : (f 20 → f 32 → f 42 → ¬f 63 → ¬f 96 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 u5 => p2752542 u4 (fun t => p2753258 u0 u1 u2 u3 u4 t u5)
  have p2753260 : (f 20 → f 32 → ¬f 63 → ¬f 96 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 => p2743189 (fun t => p2753259 u0 u1 t u2 u3 u4)
  have p2753261 : (f 32 → ¬f 63 → ¬f 96 → ¬f 114 → False) := fun u0 u1 u2 u3 => p2722931 (fun t => p2753260 t u0 u1 u2 u3)
  have p2753262 : (f 32 → ¬f 63 → ¬f 96 → False) := fun u0 u1 u2 => p2753261 u0 u1 u2 (fun t => p2614025 t)
  have p2753263 : (f 32 → ¬f 96 → False) := fun u0 u1 => p2753262 u0 (fun t => p2696166 t) u1
  have p2753338 : (f 42 → ¬f 63 → ¬f 96 → ¬f 107 → f 112 → ¬f 114 → ¬f 115 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2753337 (fun t => p2753263 t u2) u0 u1 u2 u3 u4 u5 u6 u7 u8
  have p2753339 : (f 42 → ¬f 63 → ¬f 96 → ¬f 107 → ¬f 114 → ¬f 115 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2752542 u2 (fun t => p2753338 u0 u1 u2 u3 t u4 u5 u6 u7)
  have p2753340 : (f 42 → ¬f 63 → ¬f 96 → ¬f 114 → ¬f 115 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2753339 u0 u1 u2 (fun t => p2751155 u2 t) u3 u4 u5 u6
  have p2753341 : (f 42 → ¬f 63 → ¬f 96 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2753340 u0 u1 u2 u3 u4 (fun t => p2569932 t u5) u5
  have p2753342 : (f 42 → ¬f 63 → ¬f 96 → ¬f 114 → f 124 → False) := fun u0 u1 u2 u3 u4 => p2753341 u0 u1 u2 u3 (fun t => p1562897 t u4) u4
  have p2753343 : (f 42 → ¬f 63 → ¬f 96 → ¬f 114 → False) := fun u0 u1 u2 u3 => p2749057 u2 (fun t => p2753342 u0 u1 u2 u3 t)
  have p2753344 : (¬f 63 → ¬f 96 → ¬f 114 → False) := fun u0 u1 u2 => p2743189 (fun t => p2753343 t u0 u1 u2)
  have p2753345 : (¬f 63 → ¬f 96 → False) := fun u0 u1 => p2753344 u0 u1 (fun t => p2614025 t)
  have p2753346 : (¬f 96 → False) := fun u0 => p2753345 (fun t => p2696166 t) u0
  have p2753348 : (f 76 → False) := fun u0 => p2753346 (fun t => p2570404 u0 t)
  have p2753351 : (¬f 50 → ¬f 63 → ¬f 114 → ¬f 124 → False) := fun u0 u1 u2 u3 => p2753350 u0 u1 (fun t => p2743190 t) u2 u3
  have p2753352 : (¬f 50 → ¬f 63 → ¬f 124 → False) := fun u0 u1 u2 => p2753351 u0 u1 (fun t => p2614025 t) u2
  have p2753353 : (¬f 50 → ¬f 124 → False) := fun u0 u1 => p2753352 u0 (fun t => p2696166 t) u1
  have p2755180 : (f 20 → f 27 → ¬f 32 → f 96 → ¬f 106 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 u5 => p2743189 (fun t => p2755179 u0 u1 u2 t u3 u4 u5)
  have p2755181 : (f 27 → ¬f 32 → f 96 → ¬f 106 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 => p2722931 (fun t => p2755180 t u0 u1 u2 u3 u4)
  have p2755182 : (f 27 → ¬f 32 → ¬f 106 → ¬f 114 → False) := fun u0 u1 u2 u3 => p2753346 (fun t => p2755181 u0 u1 t u2 u3)
  have p2755183 : (f 27 → ¬f 106 → ¬f 114 → False) := fun u0 u1 u2 => p2755182 u0 (fun t => p2753347 t) u1 u2
  have p2755184 : (f 27 → ¬f 106 → False) := fun u0 u1 => p2755183 u0 u1 (fun t => p2614025 t)
  have p2755185 : (f 27 → False) := fun u0 => p2755184 u0 (fun t => p2743190 t)
  have p2755202 : (f 20 → ¬f 76 → f 91 → ¬f 92 → f 96 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2755201 u0 u1 u2 u3 u4 (fun t => p4502 t u5 u6) u5 u6
  have p2755203 : (¬f 12 → f 20 → ¬f 27 → ¬f 32 → ¬f 76 → ¬f 92 → f 96 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2570541 u0 u2 u3 (fun t => p2755202 u1 u4 t u5 u6 u7 u8)
  have p2755204 : (¬f 12 → f 20 → ¬f 27 → ¬f 32 → ¬f 63 → ¬f 76 → ¬f 92 → f 96 → ¬f 106 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2592824 u0 u4 u5 u8 (fun t => p2755203 u0 u1 u2 u3 u5 u6 u7 t u9)
  have p2755205 : (¬f 12 → f 20 → ¬f 27 → ¬f 32 → ¬f 63 → ¬f 76 → f 96 → ¬f 106 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2755204 u0 u1 u2 u3 u4 u5 (fun t => p2570154 u0 u2 t u6) u6 u7 u8
  have p2755206 : (¬f 12 → f 20 → ¬f 27 → ¬f 32 → ¬f 63 → ¬f 76 → f 96 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2732125 u0 u3 (fun t => p2755205 u0 u1 u2 u3 u4 u5 u6 u7 t)
  have p2755207 : (¬f 12 → ¬f 27 → ¬f 32 → ¬f 63 → ¬f 76 → f 96 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2722931 (fun t => p2755206 u0 t u1 u2 u3 u4 u5 u6)
  have p2755208 : (¬f 12 → ¬f 27 → ¬f 32 → ¬f 63 → f 96 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 => p2755207 u0 u1 u2 u3 (fun t => p2753348 t) u4 u5
  have p2755209 : (¬f 12 → ¬f 27 → ¬f 32 → ¬f 63 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 => p2753346 (fun t => p2755208 u0 u1 u2 u3 t u4)
  have p2755210 : (¬f 12 → ¬f 32 → ¬f 63 → ¬f 106 → False) := fun u0 u1 u2 u3 => p2755209 u0 (fun t => p2755185 t) u1 u2 u3
  have p2755211 : (¬f 12 → ¬f 63 → ¬f 106 → False) := fun u0 u1 u2 => p2755210 u0 (fun t => p2753347 t) u1 u2
  have p2755212 : (¬f 12 → ¬f 106 → False) := fun u0 u1 => p2755211 u0 (fun t => p2696166 t) u1
  have p2755213 : (¬f 12 → False) := fun u0 => p2755212 u0 (fun t => p2743190 t)
  have p2755303 : (f 12 → f 20 → ¬f 27 → ¬f 32 → f 42 → ¬f 63 → ¬f 76 → f 96 → ¬f 106 → ¬f 114 → ¬f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2753353 (fun t => p2755302 u0 u1 u2 u3 u4 t u5 u6 u7 u8 u9 u10 u11) u10
  have p2755304 : (f 12 → f 20 → ¬f 27 → ¬f 32 → ¬f 63 → ¬f 76 → f 96 → ¬f 106 → ¬f 114 → ¬f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2743189 (fun t => p2755303 u0 u1 u2 u3 t u4 u5 u6 u7 u8 u9 u10)
  have p2755305 : (f 20 → ¬f 27 → ¬f 32 → ¬f 63 → ¬f 76 → f 96 → ¬f 106 → ¬f 114 → ¬f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2755213 (fun t => p2755304 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9)
  have p2755306 : (¬f 27 → ¬f 32 → ¬f 63 → ¬f 76 → f 96 → ¬f 106 → ¬f 114 → ¬f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2722931 (fun t => p2755305 t u0 u1 u2 u3 u4 u5 u6 u7 u8)
  have p2755307 : (¬f 27 → ¬f 32 → ¬f 76 → f 96 → ¬f 106 → ¬f 114 → ¬f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2755306 u0 u1 (fun t => p2696166 t) u2 u3 u4 u5 u6 u7
  have p2755308 : (¬f 27 → ¬f 32 → ¬f 76 → f 96 → ¬f 106 → ¬f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2755307 u0 u1 u2 u3 u4 (fun t => p2614025 t) u5 u6
  have p2755309 : (¬f 27 → ¬f 76 → f 96 → ¬f 106 → ¬f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p2755308 u0 (fun t => p2753347 t) u1 u2 u3 u4 u5
  have p2755310 : (¬f 27 → ¬f 76 → ¬f 106 → ¬f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 => p2753346 (fun t => p2755309 u0 u1 t u2 u3 u4)
  have p2755311 : (¬f 27 → ¬f 76 → ¬f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 => p2755310 u0 u1 (fun t => p2743190 t) u2 u3
  have p2755312 : (¬f 27 → ¬f 124 → ¬f 127 → False) := fun u0 u1 u2 => p2755311 u0 (fun t => p2753348 t) u1 u2
  have p2755313 : (¬f 124 → ¬f 127 → False) := fun u0 u1 => p2755312 (fun t => p2755185 t) u0 u1
  have p2755654 : (f 12 → f 20 → ¬f 27 → f 42 → ¬f 63 → f 96 → ¬f 106 → ¬f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2755653 u0 u1 u2 u3 (fun t => p2081034 t u6 u8) u4 u5 u6 u7 u8
  have p2755655 : (f 12 → f 20 → ¬f 27 → f 42 → ¬f 63 → f 96 → ¬f 106 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2755313 u7 (fun t => p2755654 u0 u1 u2 u3 u4 u5 u6 u7 t)
  have p2755656 : (f 20 → ¬f 27 → f 42 → ¬f 63 → f 96 → ¬f 106 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2755213 (fun t => p2755655 t u0 u1 u2 u3 u4 u5 u6)
  have p2755657 : (¬f 27 → f 42 → ¬f 63 → f 96 → ¬f 106 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2722931 (fun t => p2755656 t u0 u1 u2 u3 u4 u5)
  have p2755658 : (¬f 27 → f 42 → ¬f 63 → f 96 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p2755657 u0 u1 u2 u3 (fun t => p2743190 t) u4
  have p2755659 : (¬f 27 → f 42 → ¬f 63 → ¬f 124 → False) := fun u0 u1 u2 u3 => p2753346 (fun t => p2755658 u0 u1 u2 t u3)
  have p2755660 : (¬f 27 → ¬f 63 → ¬f 124 → False) := fun u0 u1 u2 => p2743189 (fun t => p2755659 u0 t u1 u2)
  have p2755661 : (¬f 27 → ¬f 124 → False) := fun u0 u1 => p2755660 u0 (fun t => p2696166 t) u1
  have p2755662 : (¬f 124 → False) := fun u0 => p2755661 (fun t => p2755185 t) u0
  have p2755663 : (f 115 → False) := fun u0 => p2755662 (fun t => p1562897 u0 t)
  have p2755665 : (f 122 → False) := fun u0 => p2755662 (fun t => p2569932 u0 t)
  have p2755666 : (f 92 → f 124 → False) := fun u0 u1 => p2753346 (fun t => p2569906 u0 t u1)
  have p2755667 : (f 92 → False) := fun u0 => p2755662 (fun t => p2755666 u0 t)
  have p2755819 : (f 12 → f 20 → ¬f 27 → ¬f 32 → f 36 → f 42 → ¬f 43 → ¬f 44 → ¬f 53 → ¬f 56 → ¬f 63 → ¬f 76 → ¬f 92 → f 96 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p2379928 u3 u6 u9 u10 (fun t => p2755818 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 t u15 u16 u17 u18 u19)
  have p2755820 : (f 12 → f 20 → ¬f 27 → ¬f 32 → f 42 → ¬f 43 → ¬f 44 → ¬f 53 → ¬f 56 → ¬f 63 → ¬f 76 → ¬f 92 → f 96 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p1399936 (fun t => p2755819 u0 u1 u2 u3 t u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18) u8 u12 u18
  have p2755821 : (f 12 → f 20 → ¬f 27 → ¬f 32 → f 42 → ¬f 43 → ¬f 53 → ¬f 56 → ¬f 63 → ¬f 76 → ¬f 92 → f 96 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p2755820 u0 u1 u2 u3 u4 u5 (fun t => p2599544 u0 u4 t u13) u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
  have p2755822 : (f 12 → f 20 → ¬f 27 → ¬f 32 → f 42 → ¬f 43 → ¬f 53 → ¬f 56 → ¬f 63 → ¬f 76 → ¬f 92 → f 96 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2755821 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 (fun t => p15624 u5 u8 t u16) u16
  have p2755823 : (f 12 → f 20 → ¬f 27 → ¬f 32 → f 42 → ¬f 43 → ¬f 56 → ¬f 63 → ¬f 76 → ¬f 92 → f 96 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2755822 u0 u1 u2 u3 u4 u5 (fun t => p1011687 u2 u5 t) u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p2755824 : (f 12 → f 20 → ¬f 27 → ¬f 32 → f 42 → ¬f 43 → ¬f 56 → ¬f 63 → ¬f 76 → ¬f 92 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2753346 (fun t => p2755823 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 t u10 u11 u12 u13 u14)
  have p2755825 : (f 12 → f 20 → ¬f 27 → ¬f 32 → f 42 → ¬f 43 → ¬f 56 → ¬f 63 → ¬f 76 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2755824 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p2755667 t) u9 u10 u11 u12 u13
  have p2755826 : (f 20 → ¬f 27 → ¬f 32 → f 42 → ¬f 43 → ¬f 56 → ¬f 63 → ¬f 76 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2755213 (fun t => p2755825 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12)
  have p2755827 : (¬f 27 → ¬f 32 → f 42 → ¬f 43 → ¬f 56 → ¬f 63 → ¬f 76 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2722931 (fun t => p2755826 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11)
  have p2755828 : (¬f 32 → f 42 → ¬f 43 → ¬f 56 → ¬f 63 → ¬f 76 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2755827 (fun t => p2755185 t) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have p2755829 : (¬f 32 → ¬f 43 → ¬f 56 → ¬f 63 → ¬f 76 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2743189 (fun t => p2755828 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u9)
  have p2755830 : (¬f 32 → ¬f 43 → ¬f 56 → ¬f 63 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2755829 u0 u1 u2 u3 (fun t => p2753348 t) u4 u5 u6 u7 u8
  have p2755831 : (¬f 32 → ¬f 43 → ¬f 56 → ¬f 63 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2755830 u0 u1 u2 u3 (fun t => p2743190 t) u4 u5 u6 u7
  have p2755832 : (¬f 32 → ¬f 43 → ¬f 56 → ¬f 63 → ¬f 112 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2755831 u0 u1 u2 u3 u4 (fun t => p2614025 t) u5 u6
  have p2755833 : (¬f 43 → ¬f 56 → ¬f 63 → ¬f 112 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2755832 (fun t => p2753347 t) u0 u1 u2 u3 u4 u5
  have p2755834 : (¬f 43 → ¬f 56 → ¬f 112 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 => p2755833 u0 u1 (fun t => p2696166 t) u2 u3 u4
  have p2755835 : (¬f 43 → ¬f 56 → ¬f 112 → f 124 → False) := fun u0 u1 u2 u3 => p2755834 u0 u1 u2 (fun t => p2755663 t) u3
  have p2755836 : (¬f 43 → ¬f 56 → ¬f 112 → False) := fun u0 u1 u2 => p2755662 (fun t => p2755835 u0 u1 u2 t)
  have p2755914 : (f 20 → ¬f 27 → f 42 → ¬f 43 → ¬f 60 → ¬f 76 → ¬f 92 → f 96 → ¬f 112 → ¬f 114 → ¬f 115 → ¬f 122 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2755836 u3 (fun t => p2755913 u0 u1 u2 u3 t u4 u5 u6 u7 u8 u9 u10 u11 u12 u13) u8
  have p2755915 : (f 20 → ¬f 27 → f 42 → ¬f 43 → ¬f 60 → ¬f 63 → ¬f 76 → ¬f 92 → f 96 → ¬f 112 → ¬f 114 → ¬f 115 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2755914 u0 u1 u2 u3 u4 u6 u7 u8 u9 u10 u11 u12 (fun t => p15624 u3 u5 t u13) u13
  have p2755916 : (f 20 → ¬f 27 → f 42 → ¬f 43 → ¬f 60 → ¬f 63 → ¬f 76 → f 96 → ¬f 112 → ¬f 114 → ¬f 115 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2755915 u0 u1 u2 u3 u4 u5 u6 (fun t => p2755667 t) u7 u8 u9 u10 u11 u12
  have p2755917 : (f 20 → ¬f 27 → f 42 → ¬f 43 → ¬f 60 → ¬f 63 → ¬f 76 → ¬f 112 → ¬f 114 → ¬f 115 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2753346 (fun t => p2755916 u0 u1 u2 u3 u4 u5 u6 t u7 u8 u9 u10 u11)
  have p2755918 : (f 20 → ¬f 27 → f 42 → ¬f 43 → ¬f 60 → ¬f 63 → ¬f 76 → ¬f 112 → ¬f 114 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2755917 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p2755663 t) u9 u10
  have p2755919 : (¬f 27 → f 42 → ¬f 43 → ¬f 60 → ¬f 63 → ¬f 76 → ¬f 112 → ¬f 114 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2722931 (fun t => p2755918 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9)
  have p2755920 : (¬f 27 → f 42 → ¬f 43 → ¬f 60 → ¬f 63 → ¬f 112 → ¬f 114 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2755919 u0 u1 u2 u3 u4 (fun t => p2753348 t) u5 u6 u7 u8
  have p2755921 : (¬f 27 → f 42 → ¬f 43 → ¬f 60 → ¬f 63 → ¬f 112 → ¬f 114 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2755920 u0 u1 u2 u3 u4 u5 u6 (fun t => p2755665 t) u7
  have p2755922 : (¬f 27 → ¬f 43 → ¬f 60 → ¬f 63 → ¬f 112 → ¬f 114 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2743189 (fun t => p2755921 u0 t u1 u2 u3 u4 u5 u6)
  have p2755923 : (¬f 43 → ¬f 60 → ¬f 63 → ¬f 112 → ¬f 114 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2755922 (fun t => p2755185 t) u0 u1 u2 u3 u4 u5
  have p2755924 : (¬f 43 → ¬f 63 → ¬f 112 → ¬f 114 → f 124 → False) := fun u0 u1 u2 u3 u4 => p2755923 u0 (fun t => p2755664 t) u1 u2 u3 u4
  have p2755925 : (¬f 43 → ¬f 63 → ¬f 112 → f 124 → False) := fun u0 u1 u2 u3 => p2755924 u0 u1 u2 (fun t => p2614025 t) u3
  have p2755926 : (¬f 43 → ¬f 63 → ¬f 112 → False) := fun u0 u1 u2 => p2755662 (fun t => p2755925 u0 u1 u2 t)
  have p2755927 : (¬f 43 → ¬f 112 → False) := fun u0 u1 => p2755926 u0 (fun t => p2696166 t) u1
  have p2755933 : (¬f 27 → ¬f 63 → ¬f 76 → f 96 → ¬f 100 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2755927 (fun t => p2755932 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u9 u10) u6
  have p2755934 : (¬f 27 → ¬f 63 → f 96 → ¬f 100 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2755933 u0 u1 (fun t => p2753348 t) u2 u3 u4 u5 u6 u7 u8 u9
  have p2755935 : (¬f 63 → f 96 → ¬f 100 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2755934 (fun t => p2755185 t) u0 u1 u2 u3 u4 u5 u6 u7 u8
  have p2755936 : (¬f 63 → f 96 → ¬f 100 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2755662 (fun t => p2755935 u0 u1 u2 u3 u4 u5 u6 u7 t)
  have p2755937 : (¬f 63 → f 96 → ¬f 100 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2755936 u0 u1 u2 u3 u4 u5 (fun t => p2755663 t) u6
  have p2755938 : (f 96 → ¬f 100 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 => p2755937 (fun t => p2696166 t) u0 u1 u2 u3 u4 u5
  have p2755939 : (f 96 → ¬f 100 → ¬f 106 → ¬f 112 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 => p2755938 u0 u1 u2 u3 (fun t => p2614025 t) u4
  have p2755940 : (f 96 → ¬f 100 → ¬f 106 → ¬f 112 → False) := fun u0 u1 u2 u3 => p2755939 u0 u1 u2 u3 (fun t => p2755665 t)
  have p2755941 : (¬f 100 → ¬f 106 → ¬f 112 → False) := fun u0 u1 u2 => p2753346 (fun t => p2755940 t u0 u1 u2)
  have p2755942 : (¬f 100 → ¬f 112 → False) := fun u0 u1 => p2755941 u0 (fun t => p2743190 t) u1
  have p2755955 : (f 12 → ¬f 27 → f 42 → ¬f 63 → ¬f 92 → f 96 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2755942 (fun t => p2755954 u0 u1 u2 u3 u4 u5 t u6 u7 u8 u9 u10) u6
  have p2755956 : (f 12 → ¬f 27 → ¬f 63 → ¬f 92 → f 96 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2743189 (fun t => p2755955 u0 u1 t u2 u3 u4 u5 u6 u7 u8 u9)
  have p2755957 : (f 12 → ¬f 27 → ¬f 63 → f 96 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2755956 u0 u1 u2 (fun t => p2755667 t) u3 u4 u5 u6 u7 u8
  have p2755958 : (f 12 → ¬f 27 → ¬f 63 → f 96 → ¬f 112 → ¬f 114 → ¬f 115 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2755662 (fun t => p2755957 u0 u1 u2 u3 u4 u5 u6 t u7)
  have p2755959 : (f 12 → ¬f 27 → f 96 → ¬f 112 → ¬f 114 → ¬f 115 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2755958 u0 u1 (fun t => p2696166 t) u2 u3 u4 u5 u6
  have p2755960 : (f 12 → ¬f 27 → f 96 → ¬f 112 → ¬f 114 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p2755959 u0 u1 u2 u3 u4 (fun t => p2755663 t) u5
  have p2755961 : (f 12 → f 96 → ¬f 112 → ¬f 114 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 => p2755960 u0 (fun t => p2755185 t) u1 u2 u3 u4
  have p2755962 : (f 12 → f 96 → ¬f 112 → ¬f 127 → False) := fun u0 u1 u2 u3 => p2755961 u0 u1 u2 (fun t => p2614025 t) u3
  have p2755963 : (f 12 → ¬f 112 → ¬f 127 → False) := fun u0 u1 u2 => p2753346 (fun t => p2755962 u0 t u1 u2)
  have p2755964 : (¬f 112 → ¬f 127 → False) := fun u0 u1 => p2755213 (fun t => p2755963 t u0 u1)
  have p2756079 : (f 20 → ¬f 27 → f 42 → f 43 → ¬f 44 → ¬f 58 → f 62 → ¬f 76 → ¬f 92 → f 96 → ¬f 112 → ¬f 115 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2756078 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p4502 t u12 u13) u12 u13
  have p2756080 : (f 20 → ¬f 27 → f 42 → f 43 → ¬f 44 → ¬f 58 → f 62 → ¬f 76 → ¬f 92 → f 96 → ¬f 112 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2755964 u10 (fun t => p2756079 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 t)
  have p2756081 : (f 20 → ¬f 27 → f 42 → f 43 → ¬f 44 → f 62 → ¬f 76 → ¬f 92 → f 96 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2756080 u0 u1 u2 u3 u4 (fun t => p1456286 t u5 u9 u11) u5 u6 u7 u8 u10 u12 u13
  have p2756082 : (f 20 → ¬f 27 → f 42 → f 43 → ¬f 44 → ¬f 76 → ¬f 92 → f 96 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p1652298 u2 u3 (fun t => p2756081 u0 u1 u2 u3 u4 t u5 u6 u7 u8 u9 u10 u11 u12)
  have p2756083 : (f 20 → ¬f 27 → f 42 → ¬f 44 → ¬f 76 → ¬f 92 → f 96 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2755927 (fun t => p2756082 u0 u1 u2 t u3 u4 u5 u6 u7 u8 u9 u10 u11) u8
  have p2756084 : (f 12 → f 20 → ¬f 27 → f 42 → ¬f 76 → ¬f 92 → f 96 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2756083 u1 u2 u3 (fun t => p2599544 u0 u3 t u8) u4 u5 u6 u7 u8 u9 u10 u11
  have p2756085 : (f 12 → f 20 → ¬f 27 → ¬f 76 → ¬f 92 → f 96 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2743189 (fun t => p2756084 u0 u1 u2 t u3 u4 u5 u6 u7 u8 u9 u10)
  have p2756086 : (f 12 → f 20 → ¬f 27 → ¬f 92 → f 96 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2756085 u0 u1 u2 (fun t => p2753348 t) u3 u4 u5 u6 u7 u8 u9
  have p2756087 : (f 12 → f 20 → ¬f 27 → ¬f 92 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2753346 (fun t => p2756086 u0 u1 u2 u3 t u4 u5 u6 u7 u8)
  have p2756088 : (f 12 → f 20 → ¬f 27 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2756087 u0 u1 u2 (fun t => p2755667 t) u3 u4 u5 u6 u7
  have p2756089 : (f 12 → f 20 → ¬f 27 → ¬f 106 → ¬f 112 → ¬f 114 → ¬f 115 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2755662 (fun t => p2756088 u0 u1 u2 u3 u4 u5 u6 t)
  have p2756090 : (f 12 → f 20 → ¬f 27 → ¬f 106 → ¬f 112 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 u5 => p2756089 u0 u1 u2 u3 u4 u5 (fun t => p2755663 t)
  have p2756091 : (f 12 → ¬f 27 → ¬f 106 → ¬f 112 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 => p2722931 (fun t => p2756090 u0 t u1 u2 u3 u4)
  have p2756092 : (f 12 → ¬f 106 → ¬f 112 → ¬f 114 → False) := fun u0 u1 u2 u3 => p2756091 u0 (fun t => p2755185 t) u1 u2 u3
  have p2756093 : (f 12 → ¬f 106 → ¬f 112 → False) := fun u0 u1 u2 => p2756092 u0 u1 u2 (fun t => p2614025 t)
  have p2756094 : (f 12 → ¬f 112 → False) := fun u0 u1 => p2756093 u0 (fun t => p2743190 t) u1
  have p2756095 : (¬f 112 → False) := fun u0 => p2755213 (fun t => p2756094 t u0)
  have p2756098 : (f 96 → f 107 → f 112 → False) := fun u0 u1 u2 => p2755662 (fun t => p2570235 u0 u1 u2 t)
  have p2756099 : (f 107 → f 112 → False) := fun u0 u1 => p2753346 (fun t => p2756098 t u0 u1)
  have p2756100 : (f 107 → False) := fun u0 => p2756095 (fun t => p2756099 u0 t)
  have p2756151 : (f 12 → f 20 → ¬f 43 → ¬f 63 → ¬f 92 → ¬f 106 → f 112 → ¬f 114 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2756150 u0 u1 u2 u3 u4 u5 (fun t => p2756100 t) u6 u7 u8 u9
  have p2756152 : (f 12 → f 20 → ¬f 43 → ¬f 63 → ¬f 92 → ¬f 106 → f 112 → ¬f 114 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2755662 (fun t => p2756151 u0 u1 u2 u3 u4 u5 u6 u7 u8 t)
  have p2756153 : (f 12 → f 20 → ¬f 43 → ¬f 63 → ¬f 106 → f 112 → ¬f 114 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2756152 u0 u1 u2 u3 (fun t => p2755667 t) u4 u5 u6 u7
  have p2756154 : (f 12 → f 20 → ¬f 43 → ¬f 63 → ¬f 106 → f 112 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2756153 u0 u1 u2 u3 u4 u5 u6 (fun t => p2755665 t)
  have p2756155 : (f 12 → f 20 → ¬f 43 → ¬f 63 → ¬f 106 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 u5 => p2756095 (fun t => p2756154 u0 u1 u2 u3 u4 t u5)
  have p2756156 : (f 12 → ¬f 43 → ¬f 63 → ¬f 106 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 => p2722931 (fun t => p2756155 u0 t u1 u2 u3 u4)
  have p2756157 : (¬f 43 → ¬f 63 → ¬f 106 → ¬f 114 → False) := fun u0 u1 u2 u3 => p2755213 (fun t => p2756156 t u0 u1 u2 u3)
  have p2756158 : (¬f 43 → ¬f 63 → ¬f 114 → False) := fun u0 u1 u2 => p2756157 u0 u1 (fun t => p2743190 t) u2
  have p2756159 : (¬f 43 → ¬f 63 → False) := fun u0 u1 => p2756158 u0 u1 (fun t => p2614025 t)
  have p2756160 : (¬f 43 → False) := fun u0 => p2756159 u0 (fun t => p2696166 t)
  have p2756166 : (f 12 → ¬f 27 → f 43 → ¬f 63 → f 96 → f 112 → ¬f 114 → ¬f 115 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2755662 (fun t => p2756165 u0 u1 u2 u3 u4 u5 u6 u7 t u8)
  have p2756167 : (f 12 → ¬f 27 → f 43 → ¬f 63 → f 96 → ¬f 114 → ¬f 115 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2756095 (fun t => p2756166 u0 u1 u2 u3 u4 t u5 u6 u7)
  have p2756168 : (f 12 → ¬f 27 → ¬f 63 → f 96 → ¬f 114 → ¬f 115 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2756160 (fun t => p2756167 u0 u1 t u2 u3 u4 u5 u6)
  have p2756169 : (¬f 27 → ¬f 63 → f 96 → ¬f 114 → ¬f 115 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p2755213 (fun t => p2756168 t u0 u1 u2 u3 u4 u5)
  have p2756170 : (¬f 63 → f 96 → ¬f 114 → ¬f 115 → ¬f 127 → False) := fun u0 u1 u2 u3 u4 => p2756169 (fun t => p2755185 t) u0 u1 u2 u3 u4
  have p2756171 : (¬f 63 → ¬f 114 → ¬f 115 → ¬f 127 → False) := fun u0 u1 u2 u3 => p2753346 (fun t => p2756170 u0 t u1 u2 u3)
  have p2756172 : (¬f 63 → ¬f 114 → ¬f 127 → False) := fun u0 u1 u2 => p2756171 u0 u1 (fun t => p2755663 t) u2
  have p2756173 : (¬f 114 → ¬f 127 → False) := fun u0 u1 => p2756172 (fun t => p2696166 t) u0 u1
  have p2756174 : (¬f 127 → False) := fun u0 => p2756173 (fun t => p2614025 t) u0
  have p2756175 : (f 96 → ¬f 116 → f 127 → False) := fun u0 u1 u2 => p2755662 (fun t => p2570120 u0 u1 t u2)
  have p2756176 : (¬f 116 → f 127 → False) := fun u0 u1 => p2753346 (fun t => p2756175 t u0 u1)
  have p2756177 : (¬f 116 → False) := fun u0 => p2756174 (fun t => p2756176 u0 t)
  have p2756178 : (¬f 92 → f 100 → ¬f 122 → f 124 → f 127 → False) := fun u0 u1 u2 u3 u4 => p2756095 (fun t => p309501 u0 u1 t u2 u3 u4)
  have p2756179 : (¬f 92 → f 100 → f 124 → f 127 → False) := fun u0 u1 u2 u3 => p2756178 u0 u1 (fun t => p2755665 t) u2 u3
  have p2756180 : (f 100 → f 124 → f 127 → False) := fun u0 u1 u2 => p2756179 (fun t => p2755667 t) u0 u1 u2
  have p2756181 : (f 100 → f 127 → False) := fun u0 u1 => p2755662 (fun t => p2756180 u0 t u1)
  have p2756182 : (f 100 → False) := fun u0 => p2756174 (fun t => p2756181 u0 t)
  have p2756183 : (¬f 100 → ¬f 114 → ¬f 115 → f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 => p2722931 (fun t => p1868851 t u0 u1 u2 u3 u4)
  have p2756184 : (¬f 100 → ¬f 114 → f 116 → ¬f 120 → False) := fun u0 u1 u2 u3 => p2756183 u0 u1 (fun t => p2755663 t) u2 u3
  have p2756185 : (¬f 100 → f 116 → ¬f 120 → False) := fun u0 u1 u2 => p2756184 u0 (fun t => p2614025 t) u1 u2
  have p2756186 : (¬f 100 → f 116 → False) := fun u0 u1 => p2756185 u0 u1 (fun t => p2756147 t)
  have p2756187 : (f 116 → False) := fun u0 => p2756186 (fun t => p2756182 t) u0
  have p2756188 : (False) := p2756177 (fun t => p2756187 t)
  exact p2756188
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
