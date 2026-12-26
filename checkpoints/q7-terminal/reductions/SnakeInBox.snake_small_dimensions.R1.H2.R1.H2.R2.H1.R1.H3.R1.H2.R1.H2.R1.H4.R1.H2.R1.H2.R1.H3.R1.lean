import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,5,6,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 2 → f 20 → ¬f 25 → f 29 → ¬f 37 → f 43 → f 45 → ¬f 49 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 59 → ¬f 60 → ¬f 64 → ¬f 84 → f 96 → ¬f 100 → f 106 → f 112 → f 114 → f 115 → ¬f 120 → ¬f 123 → f 127 → False) ∧ (f 20 → ¬f 25 → f 27 → ¬f 28 → f 36 → ¬f 37 → f 43 → ¬f 49 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → f 81 → ¬f 82 → ¬f 84 → ¬f 91 → ¬f 96 → f 102 → f 105 → f 106 → f 112 → f 114 → f 115 → False) ∧ (¬f 2 → f 27 → f 42 → f 45 → f 53 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → f 96 → ¬f 105 → f 107 → f 112 → ¬f 113 → f 115 → ¬f 117 → ¬f 120 → ¬f 122 → f 127 → ¬f 128 → False) ∧ (f 29 → f 45 → f 46 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → ¬f 100 → ¬f 107 → f 112 → f 115 → ¬f 117 → ¬f 120 → f 127 → False) ∧ (¬f 2 → ¬f 25 → f 27 → f 29 → f 45 → ¬f 49 → f 50 → f 53 → ¬f 54 → f 55 → f 56 → ¬f 58 → ¬f 60 → f 62 → f 64 → ¬f 89 → ¬f 91 → ¬f 114 → ¬f 122 → False) ∧ (f 36 → f 43 → f 45 → ¬f 46 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 58 → ¬f 60 → ¬f 64 → ¬f 93 → ¬f 100 → f 114 → f 115 → ¬f 117 → ¬f 120 → f 190 → False) ∧ (¬f 2 → ¬f 25 → f 27 → f 29 → ¬f 41 → f 43 → f 45 → ¬f 49 → f 53 → ¬f 54 → ¬f 55 → ¬f 58 → ¬f 59 → ¬f 60 → f 62 → f 64 → ¬f 93 → ¬f 117 → False) ∧ (¬f 52 → f 53 → f 55 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → f 115 → ¬f 120 → f 127 → False)
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,5,6,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 42 → f 45 → f 53 → f 56 → ¬f 58 → ¬f 60 → f 62 → f 96 → ¬f 105 → ¬f 106 → f 107 → f 112 → ¬f 114 → f 115 → ¬f 120 → f 127 → False) ∧ (f 36 → f 45 → f 52 → f 53 → f 56 → ¬f 60 → f 62 → ¬f 64 → ¬f 100 → ¬f 113 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 122 → False) ∧ (¬f 2 → f 12 → f 20 → f 27 → f 29 → f 36 → ¬f 41 → f 43 → ¬f 44 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 59 → f 62 → f 106 → False) ∧ (f 20 → ¬f 25 → f 29 → f 32 → ¬f 37 → f 43 → ¬f 49 → ¬f 52 → f 53 → ¬f 54 → f 56 → f 58 → f 62 → ¬f 64 → f 106 → False) ∧ (f 20 → ¬f 25 → f 27 → f 29 → f 42 → f 45 → f 56 → ¬f 58 → ¬f 59 → ¬f 60 → f 62 → ¬f 84 → f 96 → f 112 → False) ∧ (f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → f 105 → f 114 → f 115 → False) ∧ (¬f 91 → f 96 → ¬f 100 → f 106 → f 107 → f 112 → f 114 → ¬f 120 → f 127 → False) ∧ (¬f 11 → f 36 → f 39 → f 43 → ¬f 44 → f 45 → f 53 → f 56 → ¬f 59 → False) ∧ (f 96 → ¬f 100 → f 106 → f 107 → f 112 → f 115 → ¬f 120 → f 127 → False) ∧ (f 13 → ¬f 17 → ¬f 23 → f 29 → ¬f 33 → ¬f 39 → f 45 → ¬f 60 → False) ∧ (f 13 → f 29 → f 31 → ¬f 37 → ¬f 49 → f 53 → ¬f 54 → ¬f 181 → False) ∧ (f 12 → f 27 → ¬f 28 → ¬f 31 → ¬f 35 → f 36 → f 43 → f 58 → False) ∧ (f 45 → ¬f 54 → ¬f 60 → ¬f 100 → ¬f 107 → ¬f 112 → ¬f 120 → False) ∧ (¬f 64 → ¬f 114 → False)
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,5,6,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 84 → ¬f 100 → f 106 → f 114 → f 115 → ¬f 117 → ¬f 120 → False) ∧ (¬f 89 → f 93 → ¬f 105 → f 114 → f 115 → ¬f 122 → f 127 → False) ∧ (¬f 82 → ¬f 84 → ¬f 89 → ¬f 91 → ¬f 94 → ¬f 96 → f 106 → False) ∧ (¬f 46 → f 53 → f 56 → ¬f 58 → f 62 → ¬f 64 → ¬f 190 → False) ∧ (f 100 → ¬f 105 → f 107 → f 112 → f 115 → f 127 → False) ∧ (¬f 13 → ¬f 37 → ¬f 41 → f 45 → ¬f 46 → ¬f 173 → False) ∧ (¬f 21 → ¬f 37 → ¬f 49 → f 53 → ¬f 54 → ¬f 181 → False) ∧ (f 91 → f 96 → f 112 → f 115 → ¬f 120 → f 127 → False) ∧ (f 96 → f 112 → f 115 → ¬f 125 → f 127 → False) ∧ (f 53 → ¬f 54 → ¬f 55 → f 58 → ¬f 181 → False) ∧ (f 29 → ¬f 52 → ¬f 64 → f 107 → f 115 → False) ∧ (f 89 → f 96 → f 112 → f 115 → f 127 → False) ∧ (f 76 → f 96 → f 106 → f 112 → f 114 → False) ∧ (f 84 → ¬f 89 → f 96 → f 114 → f 115 → False) ∧ (f 44 → ¬f 76 → ¬f 100 → ¬f 107 → False) ∧ (f 49 → ¬f 60 → ¬f 114 → ¬f 117 → False) ∧ (f 100 → f 106 → f 114 → f 115 → False) ∧ (f 25 → ¬f 60 → ¬f 91 → ¬f 93 → False) ∧ (f 28 → ¬f 84 → ¬f 91 → ¬f 96 → False) ∧ (f 91 → f 93 → ¬f 117 → f 127 → False) ∧ (f 44 → ¬f 76 → f 114 → f 115 → False) ∧ (¬f 50 → ¬f 60 → ¬f 114 → False) ∧ (¬f 42 → ¬f 60 → ¬f 106 → False) ∧ (¬f 43 → ¬f 60 → ¬f 107 → False) ∧ (¬f 36 → ¬f 60 → ¬f 100 → False) ∧ (f 64 → ¬f 112 → ¬f 120 → False)
def H4 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,5,6,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 105 → f 106 → f 107 → False) ∧ (f 113 → f 114 → f 115 → False) ∧ (¬f 81 → f 105 → f 106 → False) ∧ (¬f 29 → ¬f 60 → ¬f 93 → False) ∧ (¬f 12 → ¬f 60 → ¬f 76 → False) ∧ (¬f 27 → ¬f 60 → ¬f 91 → False) ∧ (¬f 32 → ¬f 60 → ¬f 96 → False) ∧ (¬f 20 → ¬f 60 → ¬f 84 → False) ∧ (f 59 → ¬f 91 → ¬f 107 → False) ∧ (f 64 → ¬f 96 → ¬f 120 → False) ∧ (f 93 → f 125 → f 127 → False) ∧ (f 93 → f 94 → ¬f 102 → False) ∧ (f 53 → ¬f 64 → f 100 → False) ∧ (f 81 → f 82 → f 114 → False) ∧ (f 41 → f 43 → f 45 → False) ∧ (f 46 → f 58 → f 64 → False) ∧ (f 11 → f 12 → f 43 → False) ∧ (f 12 → f 20 → f 28 → False) ∧ (f 23 → f 55 → f 56 → False) ∧ (f 17 → f 21 → f 53 → False) ∧ (f 33 → f 35 → f 43 → False) ∧ (f 122 → f 125 → False) ∧ (f 113 → f 125 → False) ∧ (f 105 → f 125 → False) ∧ (f 58 → ¬f 106 → False) ∧ (¬f 60 → ¬f 62 → False) ∧ (f 58 → ¬f 114 → False) ∧ (f 114 → f 122 → False) ∧ (f 58 → f 59 → False) ∧ (f 49 → f 58 → False) ∧ (f 41 → f 58 → False) ∧ (f 25 → f 58 → False) ∧ (f 37 → f 58 → False) ∧ (f 2 → ¬f 60 → False) ∧ (f 89 → f 93 → False) ∧ (¬f 115 → False) ∧ (¬f 127 → False) ∧ (f 120 → False) ∧ (¬f 56 → False) ∧ (f 117 → False) ∧ (¬f 53 → False) ∧ (¬f 45 → False) ∧ (f 123 → False) ∧ (f 128 → False) ∧ (f 173 → False) ∧ (f 181 → False) ∧ (f 60 → False) ∧ (f 54 → False)
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro g0 g1 g2 g3 z inj adj a b c d e len hb hc hd sh he
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  obtain ⟨p2477465,p2477912,p2478765,p2477349,p2478184,p2477422,p2478218,p2477271⟩ := g0 z inj adj a b c d e len hb hc hd sh he
  obtain ⟨p2478114,p2477615,p2478446,p2477573,p2478963,p2477881,p2339279,p2477285,p2290576,p2163588,p2448415,p102567,p2223706,p2476099⟩ := g1 z inj adj a b c d e len hb hc hd sh he
  obtain ⟨p2366579,p862636,p2398605,p77773,p1428599,p2223037,p2223039,p2368193,p1691868,p2223870,p2477037,p1691686,p2358505,p2368195,p1866923,p1866941,p1679250,p1866955,p1977156,p2223612,p2398691,p1866752,p1866759,p1866764,p1866766,p2223141⟩ := g2 z inj adj a b c d e len hb hc hd sh he
  obtain ⟨p5993,p6011,p1178880,p1759651,p1866757,p1866773,p1866780,p1866783,p1866827,p2223214,p4558,p2398580,p2476683,p2398516,p5988,p2478989,p2479021,p2479024,p2479068,p2479071,p2479085,p4487,p4495,p4496,p1095579,p2223028,p2223197,p2398505,p4470,p4472,p4473,p4474,p1544203,p1866781,p2398529,p2466246,p2474028,p2458784,p2458786,p2471395,p2471401,p2474030,p2474032,p2477949,p2479042,p2479043,p2438095,p2471399⟩ := g3 z inj adj a b c d e len hb hc hd sh he
  have p2438096 : (¬f 62 → False) := fun u0 => p2223028 (fun t => p2438095 t) u0
  have p2438097 : (f 2 → False) := fun u0 => p1866781 u0 (fun t => p2438095 t)
  have p2448416 : (f 29 → f 31 → ¬f 37 → ¬f 41 → f 45 → ¬f 46 → ¬f 49 → f 53 → ¬f 54 → ¬f 173 → ¬f 181 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2223037 (fun t => p2448415 t u0 u1 u2 u6 u7 u8 u10) u2 u3 u4 u5 u9
  have p2476684 : (¬f 64 → f 100 → False) := fun u0 u1 => p2471401 (fun t => p2476683 t u0 u1)
  have p2477038 : (f 29 → ¬f 52 → ¬f 64 → f 107 → False) := fun u0 u1 u2 u3 => p2466246 (fun t => p2477037 u0 u1 u2 u3 t)
  have p2477272 : (¬f 52 → f 53 → f 55 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2466246 (fun t => p2477271 u0 u1 u2 u3 u4 u5 u6 t u7 u8)
  have p2477273 : (¬f 52 → f 53 → f 55 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2477272 u0 u1 u2 u3 u4 u5 u6 (fun t => p2458784 t) u7
  have p2477274 : (¬f 52 → f 53 → f 55 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2474028 (fun t => p2477273 u0 u1 u2 u3 u4 u5 u6 t)
  have p2477275 : (¬f 52 → f 53 → f 55 → ¬f 58 → ¬f 64 → ¬f 93 → False) := fun u0 u1 u2 u3 u4 u5 => p2438096 (fun t => p2477274 u0 u1 u2 u3 t u4 u5)
  have p2477276 : (¬f 52 → f 55 → ¬f 58 → ¬f 64 → ¬f 93 → False) := fun u0 u1 u2 u3 u4 => p2471401 (fun t => p2477275 u0 t u1 u2 u3 u4)
  have p2477286 : (¬f 11 → f 36 → f 39 → f 43 → ¬f 44 → f 45 → f 56 → ¬f 59 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2471401 (fun t => p2477285 u0 u1 u2 u3 u4 u5 t u6 u7)
  have p2477287 : (¬f 11 → f 36 → f 39 → f 43 → ¬f 44 → f 45 → ¬f 59 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2458786 (fun t => p2477286 u0 u1 u2 u3 u4 u5 t u6)
  have p2477288 : (¬f 11 → f 36 → f 39 → f 43 → ¬f 44 → ¬f 59 → False) := fun u0 u1 u2 u3 u4 u5 => p2474030 (fun t => p2477287 u0 u1 u2 u3 u4 t u5)
  have p2477350 : (f 29 → f 45 → f 46 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → ¬f 100 → ¬f 107 → f 115 → ¬f 117 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p2223706 u1 u4 u8 u12 u13 (fun t => p2477349 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 t u14 u15 u16 u17) u16
  have p2477351 : (f 29 → f 45 → f 46 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → ¬f 100 → f 115 → ¬f 117 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2477350 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 (fun t => p2477038 u0 u3 u10 t) u13 u14 u15 u16
  have p2477352 : (f 45 → f 46 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → ¬f 100 → f 115 → ¬f 117 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p1759651 (fun t => p2477351 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15) u7 u10
  have p2477353 : (f 45 → f 46 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → f 115 → ¬f 117 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2477352 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun t => p2476684 u9 t) u11 u12 u13 u14
  have p2477354 : (f 45 → f 46 → ¬f 52 → ¬f 54 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → f 115 → ¬f 117 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2477353 u0 u1 u2 u3 (fun t => p2477276 u2 t u5 u8 u9) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p2477355 : (f 45 → f 46 → ¬f 52 → ¬f 54 → f 56 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → f 115 → ¬f 117 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2477354 u0 u1 u2 u3 u4 u5 (fun t => p2438095 t) u6 u7 u8 u9 u10 u11 u12
  have p2477356 : (f 45 → f 46 → ¬f 52 → ¬f 54 → f 56 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → ¬f 117 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2466246 (fun t => p2477355 u0 u1 u2 u3 u4 u5 u6 u7 u8 t u9 u10 u11)
  have p2477357 : (f 45 → f 46 → ¬f 52 → ¬f 54 → f 56 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → ¬f 117 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2477356 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p2458784 t) u10
  have p2477358 : (f 45 → f 46 → ¬f 52 → ¬f 54 → f 56 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2474028 (fun t => p2477357 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 t)
  have p2477359 : (f 45 → f 46 → ¬f 52 → ¬f 54 → f 56 → ¬f 58 → ¬f 64 → ¬f 93 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2438096 (fun t => p2477358 u0 u1 u2 u3 u4 u5 t u6 u7 u8)
  have p2477360 : (f 45 → f 46 → ¬f 52 → ¬f 54 → ¬f 58 → ¬f 64 → ¬f 93 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2458786 (fun t => p2477359 u0 u1 u2 u3 t u4 u5 u6 u7)
  have p2477361 : (f 45 → f 46 → ¬f 52 → ¬f 58 → ¬f 64 → ¬f 93 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2477360 u0 u1 u2 (fun t => p2471399 t) u3 u4 u5 u6
  have p2477362 : (f 45 → f 46 → ¬f 52 → ¬f 58 → ¬f 64 → ¬f 93 → False) := fun u0 u1 u2 u3 u4 u5 => p2477361 u0 u1 u2 u3 u4 u5 (fun t => p2471395 t)
  have p2477363 : (f 46 → ¬f 52 → ¬f 58 → ¬f 64 → ¬f 93 → False) := fun u0 u1 u2 u3 u4 => p2474030 (fun t => p2477362 t u0 u1 u2 u3 u4)
  have p2477423 : (f 36 → f 43 → f 45 → ¬f 46 → ¬f 52 → f 53 → ¬f 54 → ¬f 55 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → ¬f 100 → f 114 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p77773 u3 u5 u8 u9 u11 u12 (fun t => p2477422 u0 u1 u2 u3 u4 u6 u7 u8 u9 u10 u12 u13 u14 u15 u16 u17 u18 t)
  have p2477424 : (f 36 → f 43 → f 45 → ¬f 52 → f 53 → ¬f 54 → ¬f 55 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → ¬f 100 → f 114 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p2477423 u0 u1 u2 (fun t => p2477363 t u3 u8 u11 u12) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
  have p2477425 : (f 36 → f 43 → f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → ¬f 100 → f 114 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2477424 u0 u1 u2 u3 u4 u5 (fun t => p2477276 u3 t u7 u10 u11) u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p2477426 : (f 36 → f 43 → f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → ¬f 100 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2476099 u10 (fun t => p2477425 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 t u13 u14 u15)
  have p2477427 : (f 43 → f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → ¬f 100 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p1866766 (fun t => p2477426 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14) u7 u11
  have p2477428 : (f 43 → f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2477427 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun t => p2476684 u9 t) u11 u12 u13
  have p2477429 : (f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → ¬f 107 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p1866764 (fun t => p2477428 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u11 u12 u13) u6 u10
  have p2477430 : (f 29 → f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2477429 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun t => p2477038 u0 u2 u9 t) u11 u12 u13
  have p2477431 : (f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p1759651 (fun t => p2477430 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u6 u9
  have p2477432 : (¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2474030 (fun t => p2477431 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11)
  have p2477433 : (¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2477432 u0 u1 u2 u3 u4 (fun t => p2438095 t) u5 u6 u7 u8 u9 u10
  have p2477434 : (¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2466246 (fun t => p2477433 u0 u1 u2 u3 u4 u5 u6 u7 t u8 u9)
  have p2477435 : (¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2477434 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p2458784 t)
  have p2477436 : (¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2477435 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p2471395 t)
  have p2477437 : (¬f 52 → f 53 → ¬f 54 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2458786 (fun t => p2477436 u0 u1 u2 t u3 u4 u5 u6)
  have p2477438 : (¬f 52 → f 53 → ¬f 58 → f 62 → ¬f 64 → ¬f 93 → False) := fun u0 u1 u2 u3 u4 u5 => p2477437 u0 u1 (fun t => p2471399 t) u2 u3 u4 u5
  have p2477439 : (¬f 52 → f 53 → ¬f 58 → ¬f 64 → ¬f 93 → False) := fun u0 u1 u2 u3 u4 => p2438096 (fun t => p2477438 u0 u1 u2 t u3 u4)
  have p2477440 : (¬f 52 → ¬f 58 → ¬f 64 → ¬f 93 → False) := fun u0 u1 u2 u3 => p2471401 (fun t => p2477439 u0 t u1 u2 u3)
  have p2477466 : (¬f 2 → f 20 → ¬f 25 → f 29 → ¬f 37 → f 43 → f 45 → ¬f 49 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → ¬f 64 → ¬f 84 → f 96 → ¬f 100 → f 106 → f 112 → f 114 → f 115 → ¬f 120 → ¬f 123 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p2477465 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p4470 u11 t) u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23
  have p2477467 : (¬f 2 → f 20 → ¬f 25 → f 29 → ¬f 37 → f 43 → f 45 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → ¬f 64 → ¬f 84 → f 96 → ¬f 100 → f 106 → f 112 → f 114 → f 115 → ¬f 120 → ¬f 123 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 => p2477466 u0 u1 u2 u3 u4 u5 u6 (fun t => p4472 t u10) u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22
  have p2477468 : (¬f 2 → f 20 → f 29 → ¬f 37 → f 43 → f 45 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → ¬f 64 → ¬f 84 → f 96 → ¬f 100 → f 106 → f 112 → f 114 → f 115 → ¬f 120 → ¬f 123 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p2477467 u0 u1 (fun t => p4474 t u9) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
  have p2477469 : (¬f 2 → f 20 → f 29 → f 43 → f 45 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → ¬f 64 → ¬f 84 → f 96 → ¬f 100 → f 106 → f 112 → f 114 → f 115 → ¬f 120 → ¬f 123 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p2477468 u0 u1 u2 (fun t => p1544203 t u8) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
  have p2477470 : (¬f 2 → f 29 → f 43 → f 45 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → ¬f 64 → ¬f 84 → f 96 → ¬f 100 → f 106 → f 112 → f 114 → f 115 → ¬f 120 → ¬f 123 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p1866783 (fun t => p2477469 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19) u8 u10
  have p2477471 : (¬f 2 → f 29 → f 43 → f 45 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → ¬f 64 → f 96 → ¬f 100 → f 106 → f 112 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 123 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p2477470 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p2366579 t u11 u12 u14 u15 u16 u17) u10 u11 u12 u13 u14 u15 u17 u18 u19
  have p2477472 : (¬f 2 → f 29 → f 43 → f 45 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → ¬f 64 → f 96 → ¬f 100 → f 112 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 123 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p1095579 u7 (fun t => p2477471 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 t u12 u13 u14 u15 u16 u17 u18)
  have p2477473 : (¬f 2 → f 29 → f 43 → f 45 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → ¬f 64 → f 96 → ¬f 100 → f 112 → f 115 → ¬f 117 → ¬f 120 → ¬f 123 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p2476099 u9 (fun t => p2477472 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 t u13 u14 u15 u16 u17)
  have p2477474 : (¬f 2 → f 29 → f 43 → f 45 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → ¬f 64 → f 96 → f 112 → f 115 → ¬f 117 → ¬f 120 → ¬f 123 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2477473 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun t => p2476684 u9 t) u11 u12 u13 u14 u15 u16
  have p2477475 : (¬f 2 → f 29 → f 43 → f 45 → ¬f 54 → f 56 → f 58 → ¬f 60 → ¬f 64 → f 96 → f 112 → f 115 → ¬f 117 → ¬f 120 → ¬f 123 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2471401 (fun t => p2477474 u0 u1 u2 u3 t u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15)
  have p2477476 : (¬f 2 → f 29 → f 43 → f 45 → f 56 → f 58 → ¬f 60 → ¬f 64 → f 96 → f 112 → f 115 → ¬f 117 → ¬f 120 → ¬f 123 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2477475 u0 u1 u2 u3 (fun t => p2471399 t) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p2477477 : (¬f 2 → f 29 → f 43 → f 45 → f 56 → f 58 → ¬f 60 → ¬f 64 → f 96 → f 112 → f 115 → ¬f 117 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2477476 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 (fun t => p2474032 t) u13
  have p2477478 : (¬f 2 → f 29 → f 43 → f 45 → f 56 → f 58 → ¬f 60 → ¬f 64 → f 96 → f 112 → f 115 → ¬f 117 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2477477 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p2458784 t) u12
  have p2477479 : (¬f 2 → f 29 → f 43 → f 56 → f 58 → ¬f 60 → ¬f 64 → f 96 → f 112 → f 115 → ¬f 117 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2474030 (fun t => p2477478 u0 u1 u2 t u3 u4 u5 u6 u7 u8 u9 u10 u11)
  have p2477480 : (¬f 2 → f 29 → f 43 → f 58 → ¬f 60 → ¬f 64 → f 96 → f 112 → f 115 → ¬f 117 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2458786 (fun t => p2477479 u0 u1 u2 t u3 u4 u5 u6 u7 u8 u9 u10)
  have p2477481 : (f 29 → f 43 → f 58 → ¬f 60 → ¬f 64 → f 96 → f 112 → f 115 → ¬f 117 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2477480 (fun t => p2438097 t) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have p2477482 : (f 29 → f 43 → f 58 → ¬f 60 → ¬f 64 → f 96 → f 112 → ¬f 117 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2466246 (fun t => p2477481 u0 u1 u2 u3 u4 u5 u6 t u7 u8)
  have p2477483 : (f 29 → f 43 → f 58 → ¬f 64 → f 96 → f 112 → ¬f 117 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2477482 u0 u1 u2 (fun t => p2438095 t) u3 u4 u5 u6 u7
  have p2477484 : (f 29 → f 43 → f 58 → ¬f 64 → f 96 → f 112 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2474028 (fun t => p2477483 u0 u1 u2 u3 u4 u5 u6 t)
  have p2477485 : (f 29 → f 43 → f 58 → ¬f 64 → f 96 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 => p2477484 u0 u1 u2 u3 u4 u5 (fun t => p2471395 t)
  have p2477574 : (f 20 → ¬f 25 → f 29 → ¬f 37 → f 43 → ¬f 49 → ¬f 52 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 96 → f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p1866780 (fun t => p2477573 u0 u1 u2 t u3 u4 u5 u6 u7 u8 u9 u10 u12 u13 u15) u11 u14
  have p2477575 : (f 20 → ¬f 25 → f 29 → ¬f 37 → f 43 → ¬f 49 → ¬f 52 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → f 62 → ¬f 64 → f 106 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2477574 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 (fun t => p2477485 u2 u4 u10 u13 t u15) u14
  have p2477576 : (¬f 25 → f 29 → ¬f 37 → f 43 → ¬f 49 → ¬f 52 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 84 → f 106 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p1866783 (fun t => p2477575 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u14 u15) u10 u13
  have p2477577 : (¬f 25 → f 29 → ¬f 37 → f 43 → ¬f 49 → ¬f 52 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 100 → f 106 → f 112 → f 114 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p2477576 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 (fun t => p2366579 t u13 u14 u16 u17 u18 u19) u14 u15
  have p2477578 : (¬f 25 → f 29 → f 43 → ¬f 49 → ¬f 52 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 100 → f 106 → f 112 → f 114 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p2477577 u0 u1 (fun t => p1544203 t u8) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
  have p2477579 : (¬f 25 → f 29 → f 43 → ¬f 49 → ¬f 52 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 100 → f 112 → f 114 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p1095579 u8 (fun t => p2477578 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 t u13 u14 u15 u16 u17)
  have p2477580 : (f 29 → f 43 → ¬f 49 → ¬f 52 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 100 → f 112 → f 114 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2477579 (fun t => p4474 t u7) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p2477581 : (f 29 → f 43 → ¬f 52 → f 53 → ¬f 54 → f 56 → f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 100 → f 112 → f 114 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2477580 u0 u1 (fun t => p4472 t u6) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p2477582 : (f 29 → f 43 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → ¬f 100 → f 112 → f 114 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2477440 u2 (fun t => p2477581 u0 u1 u2 u3 u4 u5 t u6 u7 u8 u10 u11 u12 u13 u14 u15) u8 u9
  have p2477583 : (f 29 → f 43 → f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → ¬f 100 → ¬f 107 → f 114 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2223706 u2 u5 u7 u11 u12 (fun t => p2477582 u0 u1 u3 u4 u5 u6 u7 u8 u9 u10 u11 t u13 u14 u15 u16) u16
  have p2477584 : (f 29 → f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → ¬f 100 → ¬f 107 → f 114 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p1866764 (fun t => p2477583 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15) u6 u11
  have p2477585 : (f 29 → f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → ¬f 100 → f 114 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2477584 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun t => p2477038 u0 u2 u8 t) u11 u12 u13 u14
  have p2477586 : (f 29 → f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → ¬f 100 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2476099 u8 (fun t => p2477585 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 t u11 u12 u13)
  have p2477587 : (f 29 → f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2477586 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p2476684 u8 t) u10 u11 u12
  have p2477588 : (f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p1759651 (fun t => p2477587 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11) u5 u8
  have p2477589 : (f 45 → ¬f 52 → f 53 → ¬f 54 → ¬f 60 → f 62 → ¬f 64 → ¬f 93 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2458786 (fun t => p2477588 u0 u1 u2 u3 t u4 u5 u6 u7 u8 u9 u10)
  have p2477590 : (f 45 → ¬f 52 → f 53 → ¬f 54 → ¬f 60 → ¬f 64 → ¬f 93 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2438096 (fun t => p2477589 u0 u1 u2 u3 u4 t u5 u6 u7 u8 u9)
  have p2477591 : (f 45 → ¬f 52 → ¬f 54 → ¬f 60 → ¬f 64 → ¬f 93 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2471401 (fun t => p2477590 u0 u1 t u2 u3 u4 u5 u6 u7 u8)
  have p2477592 : (f 45 → ¬f 52 → ¬f 60 → ¬f 64 → ¬f 93 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2477591 u0 u1 (fun t => p2471399 t) u2 u3 u4 u5 u6 u7
  have p2477593 : (f 45 → ¬f 52 → ¬f 64 → ¬f 93 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2477592 u0 u1 (fun t => p2438095 t) u2 u3 u4 u5 u6
  have p2477594 : (f 45 → ¬f 52 → ¬f 64 → ¬f 93 → f 115 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 => p2477593 u0 u1 u2 u3 u4 u5 (fun t => p2458784 t)
  have p2477595 : (f 45 → ¬f 52 → ¬f 64 → ¬f 93 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 => p2466246 (fun t => p2477594 u0 u1 u2 u3 t u4)
  have p2477596 : (f 45 → ¬f 52 → ¬f 64 → ¬f 93 → False) := fun u0 u1 u2 u3 => p2477595 u0 u1 u2 u3 (fun t => p2471395 t)
  have p2477597 : (¬f 52 → ¬f 64 → ¬f 93 → False) := fun u0 u1 u2 => p2474030 (fun t => p2477596 t u0 u1 u2)
  have p2477616 : (f 36 → f 45 → f 52 → f 53 → f 56 → ¬f 60 → f 62 → ¬f 64 → ¬f 100 → ¬f 113 → f 114 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2477615 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 (fun t => p2398505 u10 t)
  have p2477617 : (f 36 → f 45 → f 52 → f 53 → f 56 → ¬f 60 → f 62 → ¬f 64 → ¬f 100 → f 114 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2477616 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p6011 t u9 u10) u9 u10 u11 u12
  have p2477618 : (f 36 → f 45 → f 52 → f 53 → f 56 → ¬f 60 → f 62 → ¬f 64 → ¬f 100 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2476099 u7 (fun t => p2477617 u0 u1 u2 u3 u4 u5 u6 u7 u8 t u9 u10 u11)
  have p2477619 : (f 45 → f 52 → f 53 → f 56 → ¬f 60 → f 62 → ¬f 64 → ¬f 100 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p1866766 (fun t => p2477618 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10) u4 u7
  have p2477620 : (f 45 → f 52 → f 53 → f 56 → ¬f 60 → f 62 → ¬f 64 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2477619 u0 u1 u2 u3 u4 u5 u6 (fun t => p2476684 u6 t) u7 u8 u9
  have p2477621 : (f 45 → f 52 → f 53 → f 56 → f 62 → ¬f 64 → f 115 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2477620 u0 u1 u2 u3 (fun t => p2438095 t) u4 u5 u6 u7 u8
  have p2477622 : (f 45 → f 52 → f 53 → f 56 → f 62 → ¬f 64 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2466246 (fun t => p2477621 u0 u1 u2 u3 u4 u5 t u6 u7)
  have p2477623 : (f 45 → f 52 → f 53 → f 56 → ¬f 64 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2438096 (fun t => p2477622 u0 u1 u2 u3 t u4 u5 u6)
  have p2477624 : (f 45 → f 52 → f 53 → ¬f 64 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p2458786 (fun t => p2477623 u0 u1 u2 t u3 u4 u5)
  have p2477625 : (f 45 → f 52 → ¬f 64 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 => p2471401 (fun t => p2477624 u0 u1 t u2 u3 u4)
  have p2477626 : (f 52 → ¬f 64 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 => p2474030 (fun t => p2477625 t u0 u1 u2 u3)
  have p2477627 : (f 52 → ¬f 64 → ¬f 117 → False) := fun u0 u1 u2 => p2477626 u0 u1 u2 (fun t => p2458784 t)
  have p2477628 : (f 52 → ¬f 64 → False) := fun u0 u1 => p2477627 u0 u1 (fun t => p2471395 t)
  have p2477882 : (f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → ¬f 89 → f 93 → f 114 → f 115 → ¬f 122 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p862636 u9 u10 (fun t => p2477881 u0 u1 u2 u3 u4 u5 u6 u7 u8 t u11 u12) u11 u12 u13 u14
  have p2477883 : (f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → f 93 → f 114 → f 115 → ¬f 122 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2477882 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p2398529 t u9) u9 u10 u11 u12 u13
  have p2477884 : (f 45 → ¬f 52 → f 53 → ¬f 54 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → f 114 → f 115 → ¬f 122 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2477597 u1 u8 (fun t => p2477883 u0 u1 u2 u3 u4 u5 u6 u7 u8 t u9 u10 u11 u12)
  have p2477885 : (f 45 → f 53 → ¬f 54 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → f 114 → f 115 → ¬f 122 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2477884 u0 (fun t => p2477628 t u7) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p2477886 : (f 45 → f 53 → ¬f 54 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → f 114 → f 115 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2477885 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p2398505 u8 t) u10
  have p2477887 : (f 45 → f 53 → ¬f 54 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 64 → f 115 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2476099 u7 (fun t => p2477886 u0 u1 u2 u3 u4 u5 u6 u7 t u8 u9)
  have p2477888 : (f 45 → f 53 → ¬f 54 → f 56 → ¬f 58 → f 62 → ¬f 64 → f 115 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2477887 u0 u1 u2 u3 u4 (fun t => p2438095 t) u5 u6 u7 u8
  have p2477889 : (f 45 → f 53 → ¬f 54 → ¬f 58 → f 62 → ¬f 64 → f 115 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2458786 (fun t => p2477888 u0 u1 u2 t u3 u4 u5 u6 u7)
  have p2477890 : (f 45 → f 53 → ¬f 58 → f 62 → ¬f 64 → f 115 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2477889 u0 u1 (fun t => p2471399 t) u2 u3 u4 u5 u6
  have p2477891 : (f 45 → f 53 → ¬f 58 → f 62 → ¬f 64 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p2466246 (fun t => p2477890 u0 u1 u2 u3 u4 t u5)
  have p2477892 : (f 45 → f 53 → ¬f 58 → ¬f 64 → f 127 → False) := fun u0 u1 u2 u3 u4 => p2438096 (fun t => p2477891 u0 u1 u2 t u3 u4)
  have p2477893 : (f 45 → ¬f 58 → ¬f 64 → f 127 → False) := fun u0 u1 u2 u3 => p2471401 (fun t => p2477892 u0 t u1 u2 u3)
  have p2477894 : (¬f 58 → ¬f 64 → f 127 → False) := fun u0 u1 u2 => p2474030 (fun t => p2477893 t u0 u1 u2)
  have p2477895 : (¬f 58 → ¬f 64 → False) := fun u0 u1 => p2474028 (fun t => p2477894 u0 u1 t)
  have p2477913 : (f 20 → ¬f 25 → f 27 → ¬f 28 → f 36 → ¬f 37 → f 43 → ¬f 49 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → f 81 → ¬f 82 → ¬f 84 → ¬f 91 → f 93 → f 94 → ¬f 96 → f 105 → f 106 → f 112 → f 114 → f 115 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 => p2398580 u17 u18 (fun t => p2477912 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u19 t u20 u21 u22 u23 u24)
  have p2477914 : (f 20 → ¬f 25 → f 27 → f 36 → ¬f 37 → f 43 → ¬f 49 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → f 81 → ¬f 82 → ¬f 84 → ¬f 91 → f 93 → f 94 → ¬f 96 → f 105 → f 106 → f 112 → f 114 → f 115 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p2477913 u0 u1 u2 (fun t => p1977156 t u14 u15 u18) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23
  have p2477915 : (f 20 → ¬f 25 → f 27 → f 36 → ¬f 37 → f 43 → ¬f 49 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → f 81 → ¬f 82 → ¬f 84 → ¬f 89 → ¬f 91 → f 93 → ¬f 96 → f 105 → f 106 → f 112 → f 114 → f 115 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p2398605 u13 u14 u15 u16 (fun t => p2477914 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u16 u17 t u18 u19 u20 u21 u22 u23) u18 u20
  have p2477916 : (f 20 → ¬f 25 → f 27 → f 36 → ¬f 37 → f 43 → ¬f 49 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → f 81 → ¬f 82 → ¬f 84 → ¬f 89 → ¬f 91 → f 93 → f 105 → f 106 → f 112 → f 114 → f 115 → ¬f 125 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 => p2477915 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 (fun t => p1691868 t u20 u22 u23 u24) u18 u19 u20 u21 u22
  have p2477917 : (f 20 → ¬f 25 → f 27 → f 36 → ¬f 37 → f 43 → ¬f 49 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → f 81 → ¬f 84 → ¬f 89 → ¬f 91 → f 93 → f 105 → f 106 → f 112 → f 114 → f 115 → ¬f 125 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p2477916 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 (fun t => p2398516 u12 t u20) u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23
  have p2477918 : (¬f 25 → f 27 → f 36 → ¬f 37 → f 43 → ¬f 49 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → f 81 → ¬f 84 → ¬f 89 → ¬f 91 → f 93 → f 105 → f 106 → f 112 → f 114 → f 115 → ¬f 125 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 => p1866783 (fun t => p2477917 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22) u10 u12
  have p2477919 : (¬f 25 → f 27 → f 36 → ¬f 37 → f 43 → f 45 → ¬f 49 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → f 81 → ¬f 84 → ¬f 89 → ¬f 91 → f 93 → ¬f 100 → f 105 → f 106 → ¬f 107 → f 114 → f 115 → ¬f 120 → ¬f 125 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 => p2223706 u5 u8 u11 u17 u20 (fun t => p2477918 u0 u1 u2 u3 u4 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u18 u19 t u21 u22 u24 u25) u23
  have p2477920 : (¬f 25 → f 27 → f 36 → ¬f 37 → f 45 → ¬f 49 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → f 81 → ¬f 84 → ¬f 89 → ¬f 91 → f 93 → ¬f 100 → f 105 → f 106 → ¬f 107 → f 114 → f 115 → ¬f 120 → ¬f 125 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 => p1866764 (fun t => p2477919 u0 u1 u2 u3 t u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24) u10 u19
  have p2477921 : (¬f 25 → f 27 → f 36 → ¬f 37 → f 45 → ¬f 49 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → ¬f 84 → ¬f 89 → ¬f 91 → f 93 → ¬f 100 → f 105 → f 106 → ¬f 107 → f 114 → f 115 → ¬f 120 → ¬f 125 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p1178880 (fun t => p2477920 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 t u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23) u16 u17
  have p2477922 : (¬f 25 → f 27 → f 36 → ¬f 37 → f 45 → ¬f 49 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → ¬f 89 → ¬f 91 → f 93 → ¬f 100 → f 105 → f 106 → ¬f 107 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 125 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 u23 => p2477921 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun t => p2366579 t u14 u16 u18 u19 u20 u21) u11 u12 u13 u14 u15 u16 u17 u18 u19 u21 u22 u23
  have p2477923 : (¬f 25 → f 27 → f 36 → ¬f 37 → f 45 → ¬f 49 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → ¬f 89 → ¬f 91 → f 93 → ¬f 100 → f 105 → f 106 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 125 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u22 => p2477922 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 (fun t => p5993 u15 u16 t) u17 u18 u19 u20 u21 u22
  have p2477924 : (¬f 25 → f 27 → f 36 → f 45 → ¬f 49 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → ¬f 89 → ¬f 91 → f 93 → ¬f 100 → f 105 → f 106 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 125 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 => p2477923 u0 u1 u2 (fun t => p1544203 t u7) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21
  have p2477925 : (¬f 25 → f 27 → f 36 → f 45 → ¬f 49 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → ¬f 89 → ¬f 91 → f 93 → ¬f 100 → f 105 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 125 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 => p1095579 u7 (fun t => p2477924 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 t u15 u16 u17 u18 u19 u20)
  have p2477926 : (f 27 → f 36 → f 45 → ¬f 49 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → ¬f 89 → ¬f 91 → f 93 → ¬f 100 → f 105 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 125 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p2477925 (fun t => p4474 t u6) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
  have p2477927 : (f 27 → f 36 → f 45 → f 53 → ¬f 54 → f 58 → ¬f 59 → ¬f 60 → ¬f 89 → ¬f 91 → f 93 → ¬f 100 → f 105 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 125 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p2477926 u0 u1 u2 (fun t => p4472 t u5) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
  have p2477928 : (f 27 → f 36 → f 45 → f 53 → ¬f 54 → f 58 → ¬f 60 → ¬f 89 → ¬f 91 → f 93 → ¬f 100 → f 105 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 125 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p2477927 u0 u1 u2 u3 u4 u5 (fun t => p4470 u5 t) u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17
  have p2477929 : (f 27 → f 36 → f 45 → f 53 → ¬f 54 → ¬f 60 → ¬f 64 → ¬f 89 → ¬f 91 → f 93 → ¬f 100 → f 105 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 125 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p2477895 (fun t => p2477928 u0 u1 u2 u3 u4 t u5 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17) u6
  have p2477930 : (f 36 → f 45 → f 53 → ¬f 54 → ¬f 60 → ¬f 64 → ¬f 89 → ¬f 91 → f 93 → ¬f 100 → f 105 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 125 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p1866773 (fun t => p2477929 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16) u4 u7
  have p2477931 : (f 36 → f 45 → f 53 → ¬f 54 → ¬f 60 → ¬f 64 → ¬f 89 → ¬f 91 → f 93 → ¬f 100 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 122 → ¬f 125 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p862636 u6 u8 (fun t => p2477930 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 t u10 u11 u12 u13 u15 u16) u10 u11 u14 u16
  have p2477932 : (f 36 → f 45 → f 53 → ¬f 54 → ¬f 60 → ¬f 64 → ¬f 89 → ¬f 91 → f 93 → ¬f 100 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 122 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2477931 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 (fun t => p4558 u8 t u15) u15
  have p2477933 : (f 36 → f 45 → f 53 → ¬f 54 → ¬f 60 → ¬f 64 → ¬f 89 → f 93 → ¬f 100 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 122 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2477932 u0 u1 u2 u3 u4 u5 u6 (fun t => p2223612 t u7 u11 u14) u7 u8 u9 u10 u11 u12 u13 u14
  have p2477934 : (f 36 → f 45 → f 53 → ¬f 54 → ¬f 60 → ¬f 64 → f 93 → ¬f 100 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 122 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2477933 u0 u1 u2 u3 u4 u5 (fun t => p2398529 t u6) u6 u7 u8 u9 u10 u11 u12 u13
  have p2477935 : (f 36 → f 45 → ¬f 52 → f 53 → ¬f 54 → ¬f 60 → ¬f 64 → ¬f 100 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 122 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2477597 u2 u6 (fun t => p2477934 u0 u1 u3 u4 u5 u6 t u7 u8 u9 u10 u11 u12 u13)
  have p2477936 : (f 36 → f 45 → f 53 → ¬f 54 → ¬f 60 → ¬f 64 → ¬f 100 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 122 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2477935 u0 u1 (fun t => p2477628 t u5) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p2477937 : (f 45 → f 53 → ¬f 54 → ¬f 60 → ¬f 64 → ¬f 100 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 122 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p1866766 (fun t => p2477936 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11) u3 u5
  have p2477938 : (f 45 → f 53 → ¬f 54 → ¬f 60 → ¬f 64 → f 114 → f 115 → ¬f 117 → ¬f 120 → ¬f 122 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2477937 u0 u1 u2 u3 u4 (fun t => p2476684 u4 t) u5 u6 u7 u8 u9 u10
  have p2477939 : (f 45 → f 53 → ¬f 54 → ¬f 60 → ¬f 64 → f 114 → f 115 → ¬f 117 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2477938 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p2398505 u5 t) u9
  have p2477940 : (f 45 → f 53 → ¬f 54 → ¬f 60 → ¬f 64 → f 115 → ¬f 117 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2476099 u4 (fun t => p2477939 u0 u1 u2 u3 u4 t u5 u6 u7 u8)
  have p2477941 : (f 45 → f 53 → ¬f 60 → ¬f 64 → f 115 → ¬f 117 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2477940 u0 u1 (fun t => p2471399 t) u2 u3 u4 u5 u6 u7
  have p2477942 : (f 45 → ¬f 60 → ¬f 64 → f 115 → ¬f 117 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2471401 (fun t => p2477941 u0 t u1 u2 u3 u4 u5 u6)
  have p2477943 : (f 45 → ¬f 60 → ¬f 64 → ¬f 117 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p2466246 (fun t => p2477942 u0 u1 u2 t u3 u4 u5)
  have p2477944 : (f 45 → ¬f 64 → ¬f 117 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 => p2477943 u0 (fun t => p2438095 t) u1 u2 u3 u4
  have p2477945 : (f 45 → ¬f 64 → ¬f 117 → ¬f 120 → False) := fun u0 u1 u2 u3 => p2474028 (fun t => p2477944 u0 u1 u2 u3 t)
  have p2477946 : (f 45 → ¬f 64 → ¬f 117 → False) := fun u0 u1 u2 => p2477945 u0 u1 u2 (fun t => p2458784 t)
  have p2477947 : (¬f 64 → ¬f 117 → False) := fun u0 u1 => p2474030 (fun t => p2477946 t u0 u1)
  have p2477948 : (¬f 64 → False) := fun u0 => p2477947 u0 (fun t => p2471395 t)
  have p2477953 : (f 64 → ¬f 96 → False) := fun u0 u1 => p2223214 u0 u1 (fun t => p2458784 t)
  have p2477954 : (¬f 96 → False) := fun u0 => p2477948 (fun t => p2477953 t u0)
  have p2477955 : (f 64 → ¬f 112 → False) := fun u0 u1 => p2223141 u0 u1 (fun t => p2458784 t)
  have p2477956 : (¬f 112 → False) := fun u0 => p2477948 (fun t => p2477955 t u0)
  have p2477960 : (f 91 → f 96 → f 112 → f 115 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 => p2474028 (fun t => p2368193 u0 u1 u2 u3 u4 t)
  have p2477961 : (f 91 → f 96 → f 115 → ¬f 120 → False) := fun u0 u1 u2 u3 => p2477956 (fun t => p2477960 u0 u1 t u2 u3)
  have p2477962 : (f 91 → f 96 → f 115 → False) := fun u0 u1 u2 => p2477961 u0 u1 u2 (fun t => p2458784 t)
  have p2477963 : (f 91 → f 96 → False) := fun u0 u1 => p2466246 (fun t => p2477962 u0 u1 t)
  have p2477964 : (f 91 → False) := fun u0 => p2477954 (fun t => p2477963 u0 t)
  have p2477965 : (f 89 → f 96 → f 112 → f 127 → False) := fun u0 u1 u2 u3 => p2466246 (fun t => p1691686 u0 u1 u2 t u3)
  have p2477966 : (f 89 → f 96 → f 112 → False) := fun u0 u1 u2 => p2474028 (fun t => p2477965 u0 u1 u2 t)
  have p2477967 : (f 89 → f 96 → False) := fun u0 u1 => p2477956 (fun t => p2477966 u0 u1 t)
  have p2477968 : (f 89 → False) := fun u0 => p2477954 (fun t => p2477967 u0 t)
  have p2477969 : (f 96 → f 112 → f 115 → ¬f 125 → False) := fun u0 u1 u2 u3 => p2474028 (fun t => p1691868 u0 u1 u2 u3 t)
  have p2477970 : (f 112 → f 115 → ¬f 125 → False) := fun u0 u1 u2 => p2477954 (fun t => p2477969 t u0 u1 u2)
  have p2477971 : (f 112 → ¬f 125 → False) := fun u0 u1 => p2466246 (fun t => p2477970 u0 t u1)
  have p2477972 : (¬f 125 → False) := fun u0 => p2477956 (fun t => p2477971 t u0)
  have p2477973 : (¬f 27 → ¬f 91 → False) := fun u0 u1 => p1866773 u0 (fun t => p2438095 t) u1
  have p2477974 : (¬f 27 → False) := fun u0 => p2477973 u0 (fun t => p2477964 t)
  have p2477975 : (f 113 → False) := fun u0 => p2477972 (fun t => p4495 u0 t)
  have p2477976 : (f 122 → False) := fun u0 => p2477972 (fun t => p4487 u0 t)
  have p2477977 : (f 105 → False) := fun u0 => p2477972 (fun t => p4496 u0 t)
  have p2477978 : (f 93 → f 125 → False) := fun u0 u1 => p2474028 (fun t => p4558 u0 u1 t)
  have p2477979 : (f 93 → False) := fun u0 => p2477972 (fun t => p2477978 u0 t)
  have p2477980 : (¬f 29 → ¬f 93 → False) := fun u0 u1 => p1759651 u0 (fun t => p2438095 t) u1
  have p2477981 : (¬f 29 → False) := fun u0 => p2477980 u0 (fun t => p2477979 t)
  have p2477982 : (f 25 → ¬f 91 → ¬f 93 → False) := fun u0 u1 u2 => p1866955 u0 (fun t => p2438095 t) u1 u2
  have p2477983 : (f 25 → ¬f 93 → False) := fun u0 u1 => p2477982 u0 (fun t => p2477964 t) u1
  have p2477984 : (f 25 → False) := fun u0 => p2477983 u0 (fun t => p2477979 t)
  have p2478041 : (f 96 → ¬f 105 → f 106 → f 107 → f 112 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2290576 u0 (fun t => p1428599 t u1 u3 u4 u5 u7) u2 u3 u4 u5 u6 u7
  have p2478042 : (¬f 105 → f 106 → f 107 → f 112 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2477954 (fun t => p2478041 t u0 u1 u2 u3 u4 u5 u6)
  have p2478043 : (¬f 105 → f 106 → f 107 → f 112 → f 115 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p2478042 u0 u1 u2 u3 u4 (fun t => p2458784 t) u5
  have p2478044 : (¬f 105 → f 106 → f 107 → f 112 → f 115 → False) := fun u0 u1 u2 u3 u4 => p2474028 (fun t => p2478043 u0 u1 u2 u3 u4 t)
  have p2478045 : (¬f 105 → f 106 → f 107 → f 115 → False) := fun u0 u1 u2 u3 => p2477956 (fun t => p2478044 u0 u1 u2 t u3)
  have p2478046 : (¬f 105 → f 106 → f 107 → False) := fun u0 u1 u2 => p2466246 (fun t => p2478045 u0 u1 u2 t)
  have p2478047 : (f 106 → f 107 → False) := fun u0 u1 => p2478046 (fun t => p2477977 t) u0 u1
  have p2478115 : (f 45 → f 53 → f 56 → ¬f 58 → ¬f 60 → f 62 → f 96 → ¬f 105 → ¬f 106 → f 107 → f 112 → ¬f 114 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p1866759 (fun t => p2478114 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14) u4 u8
  have p2478116 : (f 53 → f 56 → ¬f 58 → ¬f 60 → f 62 → f 96 → ¬f 105 → ¬f 106 → f 107 → f 112 → ¬f 114 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2474030 (fun t => p2478115 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13)
  have p2478117 : (f 53 → f 56 → ¬f 58 → ¬f 60 → f 62 → f 96 → ¬f 105 → ¬f 106 → f 107 → f 112 → ¬f 114 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2466246 (fun t => p2478116 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 t u11 u12)
  have p2478118 : (f 56 → ¬f 58 → ¬f 60 → f 62 → f 96 → ¬f 105 → ¬f 106 → f 107 → f 112 → ¬f 114 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2471401 (fun t => p2478117 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11)
  have p2478119 : (¬f 58 → ¬f 60 → f 62 → f 96 → ¬f 105 → ¬f 106 → f 107 → f 112 → ¬f 114 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2458786 (fun t => p2478118 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10)
  have p2478120 : (¬f 58 → f 62 → f 96 → ¬f 105 → ¬f 106 → f 107 → f 112 → ¬f 114 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2478119 u0 (fun t => p2438095 t) u1 u2 u3 u4 u5 u6 u7 u8 u9
  have p2478121 : (¬f 58 → f 62 → f 96 → ¬f 105 → ¬f 106 → f 107 → f 112 → ¬f 114 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2474028 (fun t => p2478120 u0 u1 u2 u3 u4 u5 u6 u7 u8 t)
  have p2478122 : (¬f 58 → f 62 → ¬f 105 → ¬f 106 → f 107 → f 112 → ¬f 114 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2477954 (fun t => p2478121 u0 u1 t u2 u3 u4 u5 u6 u7)
  have p2478123 : (¬f 58 → f 62 → ¬f 105 → ¬f 106 → f 107 → ¬f 114 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2477956 (fun t => p2478122 u0 u1 u2 u3 u4 t u5 u6)
  have p2478124 : (¬f 58 → f 62 → ¬f 105 → ¬f 106 → f 107 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 u5 => p2478123 u0 u1 u2 u3 u4 u5 (fun t => p2458784 t)
  have p2478125 : (¬f 58 → f 62 → ¬f 106 → f 107 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 => p2478124 u0 u1 (fun t => p2477977 t) u2 u3 u4
  have p2478126 : (¬f 58 → ¬f 106 → f 107 → ¬f 114 → False) := fun u0 u1 u2 u3 => p2438096 (fun t => p2478125 u0 t u1 u2 u3)
  have p2478185 : (¬f 2 → ¬f 25 → f 27 → f 29 → f 45 → ¬f 49 → f 53 → ¬f 54 → f 55 → f 56 → ¬f 58 → ¬f 60 → f 62 → f 64 → ¬f 89 → ¬f 91 → ¬f 114 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p1866752 (fun t => p2478184 u0 u1 u2 u3 u4 u5 t u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17) u11 u16
  have p2478186 : (¬f 2 → ¬f 25 → f 27 → f 29 → f 45 → f 53 → ¬f 54 → f 55 → f 56 → ¬f 58 → ¬f 60 → f 62 → f 64 → ¬f 89 → ¬f 91 → ¬f 114 → ¬f 117 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p2478185 u0 u1 u2 u3 u4 (fun t => p1866941 t u10 u15 u16) u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u17
  have p2478187 : (¬f 2 → f 27 → f 29 → f 45 → f 53 → ¬f 54 → f 55 → f 56 → ¬f 58 → ¬f 60 → f 62 → f 64 → ¬f 89 → ¬f 91 → ¬f 114 → ¬f 117 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2478186 u0 (fun t => p2477984 t) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p2478188 : (¬f 2 → f 27 → f 45 → f 53 → ¬f 54 → f 55 → f 56 → ¬f 58 → ¬f 60 → f 62 → f 64 → ¬f 89 → ¬f 91 → ¬f 114 → ¬f 117 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2477981 (fun t => p2478187 u0 u1 t u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15)
  have p2478189 : (f 27 → f 45 → f 53 → ¬f 54 → f 55 → f 56 → ¬f 58 → ¬f 60 → f 62 → f 64 → ¬f 89 → ¬f 91 → ¬f 114 → ¬f 117 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2478188 (fun t => p2438097 t) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p2478190 : (f 27 → f 53 → ¬f 54 → f 55 → f 56 → ¬f 58 → ¬f 60 → f 62 → f 64 → ¬f 89 → ¬f 91 → ¬f 114 → ¬f 117 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2474030 (fun t => p2478189 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13)
  have p2478191 : (f 27 → f 53 → ¬f 54 → f 55 → f 56 → ¬f 58 → f 62 → f 64 → ¬f 89 → ¬f 91 → ¬f 114 → ¬f 117 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2478190 u0 u1 u2 u3 u4 u5 (fun t => p2438095 t) u6 u7 u8 u9 u10 u11 u12
  have p2478192 : (f 53 → ¬f 54 → f 55 → f 56 → ¬f 58 → f 62 → f 64 → ¬f 89 → ¬f 91 → ¬f 114 → ¬f 117 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2477974 (fun t => p2478191 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11)
  have p2478193 : (f 53 → ¬f 54 → f 55 → f 56 → ¬f 58 → f 62 → f 64 → ¬f 89 → ¬f 91 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2478192 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun t => p2477976 t)
  have p2478194 : (f 53 → ¬f 54 → f 55 → f 56 → ¬f 58 → f 62 → f 64 → ¬f 91 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2478193 u0 u1 u2 u3 u4 u5 u6 (fun t => p2477968 t) u7 u8 u9
  have p2478195 : (f 53 → ¬f 54 → f 55 → f 56 → ¬f 58 → f 64 → ¬f 91 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2438096 (fun t => p2478194 u0 u1 u2 u3 u4 t u5 u6 u7 u8)
  have p2478196 : (f 53 → f 55 → f 56 → ¬f 58 → f 64 → ¬f 91 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2478195 u0 (fun t => p2471399 t) u1 u2 u3 u4 u5 u6 u7
  have p2478197 : (f 53 → f 55 → f 56 → ¬f 58 → f 64 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2478196 u0 u1 u2 u3 u4 (fun t => p2477964 t) u5 u6
  have p2478198 : (f 53 → f 55 → ¬f 58 → f 64 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 => p2458786 (fun t => p2478197 u0 u1 t u2 u3 u4 u5)
  have p2478199 : (f 55 → ¬f 58 → f 64 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 => p2471401 (fun t => p2478198 t u0 u1 u2 u3 u4)
  have p2478200 : (f 55 → ¬f 58 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 => p2477948 (fun t => p2478199 u0 u1 t u2 u3)
  have p2478201 : (f 55 → ¬f 58 → ¬f 114 → False) := fun u0 u1 u2 => p2478200 u0 u1 u2 (fun t => p2471395 t)
  have p2478219 : (¬f 2 → ¬f 25 → f 27 → f 29 → f 43 → f 45 → ¬f 49 → f 53 → ¬f 54 → ¬f 55 → ¬f 58 → ¬f 59 → ¬f 60 → f 62 → f 64 → ¬f 93 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2478218 u0 u1 u2 u3 (fun t => p5988 t u4 u5) u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p2478220 : (¬f 2 → ¬f 25 → f 27 → f 29 → f 43 → f 45 → ¬f 49 → f 53 → ¬f 54 → ¬f 55 → ¬f 58 → ¬f 60 → f 62 → f 64 → ¬f 91 → ¬f 93 → ¬f 107 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p2478219 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun t => p1866827 t u14 u16) u11 u12 u13 u15 u17
  have p2478221 : (¬f 2 → ¬f 25 → f 27 → f 29 → f 45 → ¬f 49 → f 53 → ¬f 54 → ¬f 55 → ¬f 58 → ¬f 60 → f 62 → f 64 → ¬f 91 → ¬f 93 → ¬f 107 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p1866764 (fun t => p2478220 u0 u1 u2 u3 t u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16) u10 u15
  have p2478222 : (¬f 2 → ¬f 25 → f 27 → f 29 → f 45 → f 53 → ¬f 54 → ¬f 55 → ¬f 58 → ¬f 60 → f 62 → f 64 → ¬f 91 → ¬f 93 → ¬f 107 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2478221 u0 u1 u2 u3 u4 (fun t => p1866941 t u9 u15 u16) u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u16
  have p2478223 : (¬f 2 → ¬f 25 → f 27 → f 29 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → f 62 → f 64 → ¬f 91 → ¬f 93 → ¬f 107 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2478222 u0 u1 u2 u3 u4 u5 u6 (fun t => p2478201 t u7 u14) u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p2478224 : (¬f 2 → ¬f 25 → f 27 → f 29 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → f 64 → ¬f 91 → ¬f 93 → ¬f 107 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2438096 (fun t => p2478223 u0 u1 u2 u3 u4 u5 u6 u7 u8 t u9 u10 u11 u12 u13 u14)
  have p2478225 : (¬f 2 → ¬f 25 → f 27 → f 29 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → ¬f 91 → ¬f 93 → ¬f 107 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2477948 (fun t => p2478224 u0 u1 u2 u3 u4 u5 u6 u7 u8 t u9 u10 u11 u12 u13)
  have p2478226 : (¬f 2 → ¬f 25 → f 27 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → ¬f 91 → ¬f 93 → ¬f 107 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2477981 (fun t => p2478225 u0 u1 u2 t u3 u4 u5 u6 u7 u8 u9 u10 u11 u12)
  have p2478227 : (¬f 2 → f 27 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → ¬f 91 → ¬f 93 → ¬f 107 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2478226 u0 (fun t => p2477984 t) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p2478228 : (¬f 2 → f 27 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → ¬f 91 → ¬f 93 → ¬f 107 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2474030 (fun t => p2478227 u0 u1 t u2 u3 u4 u5 u6 u7 u8 u9 u10)
  have p2478229 : (¬f 2 → f 27 → ¬f 54 → ¬f 58 → ¬f 60 → ¬f 91 → ¬f 93 → ¬f 107 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2471401 (fun t => p2478228 u0 u1 t u2 u3 u4 u5 u6 u7 u8 u9)
  have p2478230 : (f 27 → ¬f 54 → ¬f 58 → ¬f 60 → ¬f 91 → ¬f 93 → ¬f 107 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2478229 (fun t => p2438097 t) u0 u1 u2 u3 u4 u5 u6 u7 u8
  have p2478231 : (¬f 54 → ¬f 58 → ¬f 60 → ¬f 91 → ¬f 93 → ¬f 107 → ¬f 114 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2477974 (fun t => p2478230 t u0 u1 u2 u3 u4 u5 u6 u7)
  have p2478232 : (¬f 54 → ¬f 58 → ¬f 60 → ¬f 91 → ¬f 93 → ¬f 107 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2478231 u0 u1 u2 u3 u4 u5 u6 (fun t => p2471395 t)
  have p2478233 : (¬f 54 → ¬f 58 → ¬f 60 → ¬f 91 → ¬f 107 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 u5 => p2478232 u0 u1 u2 u3 (fun t => p2477979 t) u4 u5
  have p2478234 : (¬f 54 → ¬f 58 → ¬f 91 → ¬f 107 → ¬f 114 → False) := fun u0 u1 u2 u3 u4 => p2478233 u0 u1 (fun t => p2438095 t) u2 u3 u4
  have p2478235 : (¬f 58 → ¬f 91 → ¬f 107 → ¬f 114 → False) := fun u0 u1 u2 u3 => p2478234 (fun t => p2471399 t) u0 u1 u2 u3
  have p2478236 : (¬f 58 → ¬f 107 → ¬f 114 → False) := fun u0 u1 u2 => p2478235 u0 (fun t => p2477964 t) u1 u2
  have p2478237 : (¬f 58 → f 107 → ¬f 114 → False) := fun u0 u1 u2 => p2478126 u0 (fun t => p2478047 t u1) u1 u2
  have p2478238 : (¬f 58 → ¬f 114 → False) := fun u0 u1 => p2478236 u0 (fun t => p2478237 u0 t u1) u1
  have p2478359 : (f 13 → ¬f 17 → ¬f 23 → f 29 → ¬f 33 → ¬f 39 → f 45 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2163588 u0 u1 u2 u3 u4 u5 u6 (fun t => p2438095 t)
  have p2478360 : (f 13 → ¬f 17 → ¬f 23 → ¬f 33 → ¬f 39 → f 45 → False) := fun u0 u1 u2 u3 u4 u5 => p2477981 (fun t => p2478359 u0 u1 u2 t u3 u4 u5)
  have p2478361 : (f 13 → ¬f 17 → ¬f 23 → ¬f 33 → ¬f 39 → False) := fun u0 u1 u2 u3 u4 => p2474030 (fun t => p2478360 u0 u1 u2 u3 u4 t)
  have p2478447 : (¬f 2 → f 12 → f 20 → f 27 → f 29 → f 36 → f 43 → ¬f 44 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 59 → f 62 → f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2478446 u0 u1 u2 u3 u4 u5 (fun t => p5988 t u6 u8) u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p2478448 : (¬f 2 → f 20 → f 27 → f 29 → f 36 → f 43 → ¬f 44 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 59 → ¬f 60 → f 62 → ¬f 76 → f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p1866757 (fun t => p2478447 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u13 u15) u12 u14
  have p2478449 : (¬f 2 → f 20 → f 27 → f 29 → f 36 → f 43 → ¬f 44 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → f 62 → ¬f 76 → ¬f 91 → f 106 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2478448 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun t => p1866827 t u14 u16) u11 u12 u13 u15
  have p2478450 : (¬f 2 → f 20 → f 27 → f 29 → f 36 → ¬f 44 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → f 62 → ¬f 76 → ¬f 91 → f 106 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p1866764 (fun t => p2478449 u0 u1 u2 u3 u4 t u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15) u10 u15
  have p2478451 : (¬f 2 → f 20 → f 27 → f 29 → f 36 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → f 62 → ¬f 76 → ¬f 91 → ¬f 100 → f 106 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2478450 u0 u1 u2 u3 u4 (fun t => p1866923 t u11 u13 u15) u5 u6 u7 u8 u9 u10 u11 u12 u14 u15
  have p2478452 : (¬f 2 → f 20 → f 27 → f 29 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → f 62 → ¬f 76 → ¬f 91 → ¬f 100 → f 106 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p1866766 (fun t => p2478451 u0 u1 u2 u3 t u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14) u8 u12
  have p2478453 : (¬f 2 → f 20 → f 27 → f 29 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → f 62 → ¬f 91 → f 96 → ¬f 100 → f 106 → ¬f 107 → f 112 → f 114 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2478452 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p2358505 t u11 u13 u15 u16) u10 u12 u13 u14
  have p2478454 : (¬f 2 → f 20 → f 27 → f 29 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → f 62 → ¬f 91 → f 96 → ¬f 100 → f 106 → f 112 → f 114 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p2478453 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 (fun t => p2339279 u10 u11 u12 u13 t u14 u15 u16 u17) u14 u15
  have p2478455 : (¬f 2 → f 20 → f 27 → f 29 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → f 62 → ¬f 91 → f 96 → f 106 → f 112 → f 114 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p2478454 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p1679250 t u12 u14 u15) u12 u13 u14 u16 u17
  have p2478456 : (¬f 2 → f 27 → f 29 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → f 62 → ¬f 84 → ¬f 91 → f 96 → f 106 → f 112 → f 114 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p1866783 (fun t => p2478455 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u10 u11 u12 u13 u14 u15 u16 u17) u7 u9
  have p2478457 : (¬f 2 → f 27 → f 29 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → ¬f 91 → f 96 → f 106 → f 112 → f 114 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p2478456 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p2368195 t u9 u11 u14 u15) u10 u11 u12 u13 u14 u15 u16 u17
  have p2478458 : (¬f 2 → f 27 → f 29 → f 45 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → ¬f 91 → f 96 → f 106 → f 112 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2478238 u6 (fun t => p2478457 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 t u14 u15 u16)
  have p2478459 : (¬f 2 → f 27 → f 29 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → ¬f 91 → f 96 → f 106 → f 112 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2474030 (fun t => p2478458 u0 u1 u2 t u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15)
  have p2478460 : (f 27 → f 29 → f 53 → ¬f 54 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → ¬f 91 → f 96 → f 106 → f 112 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2478459 (fun t => p2438097 t) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p2478461 : (f 27 → f 29 → ¬f 54 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → ¬f 91 → f 96 → f 106 → f 112 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2471401 (fun t => p2478460 u0 u1 t u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13)
  have p2478462 : (f 27 → ¬f 54 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → ¬f 91 → f 96 → f 106 → f 112 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2477981 (fun t => p2478461 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12)
  have p2478463 : (f 27 → ¬f 54 → ¬f 58 → ¬f 60 → ¬f 89 → ¬f 91 → f 96 → f 106 → f 112 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2438096 (fun t => p2478462 u0 u1 u2 u3 t u4 u5 u6 u7 u8 u9 u10 u11)
  have p2478464 : (f 27 → ¬f 58 → ¬f 60 → ¬f 89 → ¬f 91 → f 96 → f 106 → f 112 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2478463 u0 (fun t => p2471399 t) u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have p2478465 : (¬f 58 → ¬f 60 → ¬f 89 → ¬f 91 → f 96 → f 106 → f 112 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2477974 (fun t => p2478464 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9)
  have p2478466 : (¬f 58 → ¬f 89 → ¬f 91 → f 96 → f 106 → f 112 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2478465 u0 (fun t => p2438095 t) u1 u2 u3 u4 u5 u6 u7 u8
  have p2478467 : (¬f 58 → ¬f 89 → f 96 → f 106 → f 112 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2478466 u0 u1 (fun t => p2477964 t) u2 u3 u4 u5 u6 u7
  have p2478468 : (¬f 58 → ¬f 89 → f 96 → f 106 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2477956 (fun t => p2478467 u0 u1 u2 u3 t u4 u5 u6)
  have p2478469 : (¬f 58 → ¬f 89 → f 106 → f 115 → ¬f 120 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p2477954 (fun t => p2478468 u0 u1 t u2 u3 u4 u5)
  have p2478470 : (¬f 58 → ¬f 89 → f 106 → f 115 → f 127 → False) := fun u0 u1 u2 u3 u4 => p2478469 u0 u1 u2 u3 (fun t => p2458784 t) u4
  have p2478471 : (¬f 58 → ¬f 89 → f 106 → f 115 → False) := fun u0 u1 u2 u3 => p2474028 (fun t => p2478470 u0 u1 u2 u3 t)
  have p2478472 : (¬f 58 → ¬f 89 → f 106 → False) := fun u0 u1 u2 => p2466246 (fun t => p2478471 u0 u1 u2 t)
  have p2478473 : (¬f 58 → f 106 → False) := fun u0 u1 => p2478472 u0 (fun t => p2477968 t) u1
  have p2478766 : (¬f 2 → f 27 → f 45 → f 53 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → f 96 → ¬f 105 → ¬f 106 → f 107 → f 112 → ¬f 113 → f 115 → ¬f 117 → ¬f 120 → ¬f 122 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p1866759 (fun t => p2478765 u0 u1 t u2 u3 u4 u5 u6 u7 u8 u9 u11 u12 u13 u14 u15 u16 u17 u18 u19) u5 u10
  have p2478767 : (¬f 2 → f 27 → f 45 → f 53 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → f 96 → ¬f 105 → f 107 → f 112 → ¬f 113 → f 115 → ¬f 117 → ¬f 120 → ¬f 122 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p2478766 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p2478473 u4 t) u10 u11 u12 u13 u14 u15 u16 u17 u18
  have p2478768 : (¬f 2 → f 27 → f 45 → f 53 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → f 96 → ¬f 105 → f 107 → ¬f 113 → f 115 → ¬f 117 → ¬f 120 → ¬f 122 → f 127 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p2477956 (fun t => p2478767 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 t u11 u12 u13 u14 u15 u16 u17)
  have p2478769 : (¬f 2 → f 27 → f 45 → f 53 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → f 96 → ¬f 105 → f 107 → ¬f 113 → f 115 → ¬f 117 → ¬f 120 → ¬f 122 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2478768 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 (fun t => p2477949 t)
  have p2478770 : (¬f 2 → f 27 → f 45 → f 53 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → f 96 → ¬f 105 → f 107 → ¬f 113 → f 115 → ¬f 117 → ¬f 122 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2478769 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 (fun t => p2458784 t) u14 u15
  have p2478771 : (¬f 2 → f 27 → f 45 → f 53 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → f 96 → ¬f 105 → f 107 → ¬f 113 → f 115 → ¬f 122 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2478770 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 (fun t => p2471395 t) u13 u14
  have p2478772 : (¬f 2 → f 27 → f 45 → f 53 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → f 96 → ¬f 105 → f 107 → f 115 → ¬f 122 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2478771 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun t => p2477975 t) u11 u12 u13
  have p2478773 : (¬f 2 → f 27 → f 45 → f 53 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → f 96 → ¬f 105 → f 107 → f 115 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2478772 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p2477976 t) u12
  have p2478774 : (¬f 2 → f 27 → f 45 → f 53 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → ¬f 105 → f 107 → f 115 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2477954 (fun t => p2478773 u0 u1 u2 u3 u4 u5 u6 u7 t u8 u9 u10 u11)
  have p2478775 : (¬f 2 → f 27 → f 45 → f 53 → ¬f 58 → ¬f 60 → f 62 → ¬f 105 → f 107 → f 115 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2478774 u0 u1 u2 u3 u4 u5 u6 (fun t => p2477968 t) u7 u8 u9 u10
  have p2478776 : (f 27 → f 45 → f 53 → ¬f 58 → ¬f 60 → f 62 → ¬f 105 → f 107 → f 115 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2478775 (fun t => p2438097 t) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have p2478777 : (f 27 → f 53 → ¬f 58 → ¬f 60 → f 62 → ¬f 105 → f 107 → f 115 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2474030 (fun t => p2478776 u0 t u1 u2 u3 u4 u5 u6 u7 u8)
  have p2478778 : (f 27 → f 53 → ¬f 58 → ¬f 60 → ¬f 105 → f 107 → f 115 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2438096 (fun t => p2478777 u0 u1 u2 u3 t u4 u5 u6 u7)
  have p2478779 : (f 27 → ¬f 58 → ¬f 60 → ¬f 105 → f 107 → f 115 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2471401 (fun t => p2478778 u0 t u1 u2 u3 u4 u5 u6)
  have p2478780 : (¬f 58 → ¬f 60 → ¬f 105 → f 107 → f 115 → f 127 → False) := fun u0 u1 u2 u3 u4 u5 => p2477974 (fun t => p2478779 t u0 u1 u2 u3 u4 u5)
  have p2478781 : (¬f 58 → ¬f 60 → ¬f 105 → f 107 → f 127 → False) := fun u0 u1 u2 u3 u4 => p2466246 (fun t => p2478780 u0 u1 u2 u3 t u4)
  have p2478782 : (¬f 58 → ¬f 105 → f 107 → f 127 → False) := fun u0 u1 u2 u3 => p2478781 u0 (fun t => p2438095 t) u1 u2 u3
  have p2478783 : (¬f 58 → ¬f 105 → f 107 → False) := fun u0 u1 u2 => p2474028 (fun t => p2478782 u0 u1 u2 t)
  have p2478784 : (¬f 58 → f 107 → False) := fun u0 u1 => p2478783 u0 (fun t => p2477977 t) u1
  have p2478964 : (f 20 → ¬f 25 → f 27 → f 29 → f 42 → f 45 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 84 → ¬f 91 → f 96 → ¬f 107 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2478963 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p1866827 t u11 u13) u8 u9 u10 u12 u14
  have p2478965 : (f 20 → ¬f 25 → f 27 → f 29 → f 42 → f 45 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 84 → ¬f 91 → f 96 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2478964 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 (fun t => p2478784 u7 t) u13
  have p2478966 : (f 20 → ¬f 25 → f 27 → f 29 → f 45 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 84 → ¬f 91 → f 96 → ¬f 106 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p1866759 (fun t => p2478965 u0 u1 u2 u3 t u4 u5 u6 u7 u8 u9 u10 u11 u13) u7 u12
  have p2478967 : (f 20 → ¬f 25 → f 27 → f 29 → f 45 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 84 → ¬f 91 → f 96 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2478966 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p2478473 u6 t) u12
  have p2478968 : (¬f 25 → f 27 → f 29 → f 45 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 84 → ¬f 91 → f 96 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p1866783 (fun t => p2478967 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11) u6 u8
  have p2478969 : (¬f 25 → f 27 → f 29 → f 45 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → ¬f 91 → f 96 → f 112 → f 114 → f 115 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2478968 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p2368195 t u8 u10 u12 u13) u9 u10 u11
  have p2478970 : (¬f 25 → f 27 → f 29 → f 45 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → ¬f 91 → f 96 → f 112 → f 115 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2478238 u5 (fun t => p2478969 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 t u12)
  have p2478971 : (¬f 25 → f 27 → f 29 → f 45 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → ¬f 91 → f 96 → f 115 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2477956 (fun t => p2478970 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 t u11)
  have p2478972 : (¬f 25 → f 27 → f 29 → f 45 → f 56 → ¬f 58 → ¬f 60 → f 62 → ¬f 89 → ¬f 91 → f 115 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2477954 (fun t => p2478971 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 t u10)
  have p2478973 : (¬f 25 → f 27 → f 29 → f 45 → f 56 → ¬f 58 → f 62 → ¬f 89 → ¬f 91 → f 115 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2478972 u0 u1 u2 u3 u4 u5 (fun t => p2438095 t) u6 u7 u8 u9
  have p2478974 : (¬f 25 → f 29 → f 45 → f 56 → ¬f 58 → f 62 → ¬f 89 → ¬f 91 → f 115 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2477974 (fun t => p2478973 u0 t u1 u2 u3 u4 u5 u6 u7 u8)
  have p2478975 : (¬f 25 → f 45 → f 56 → ¬f 58 → f 62 → ¬f 89 → ¬f 91 → f 115 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2477981 (fun t => p2478974 u0 t u1 u2 u3 u4 u5 u6 u7)
  have p2478976 : (f 45 → f 56 → ¬f 58 → f 62 → ¬f 89 → ¬f 91 → f 115 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2478975 (fun t => p2477984 t) u0 u1 u2 u3 u4 u5 u6
  have p2478977 : (f 45 → ¬f 58 → f 62 → ¬f 89 → ¬f 91 → f 115 → False) := fun u0 u1 u2 u3 u4 u5 => p2458786 (fun t => p2478976 u0 t u1 u2 u3 u4 u5)
  have p2478978 : (f 45 → ¬f 58 → ¬f 89 → ¬f 91 → f 115 → False) := fun u0 u1 u2 u3 u4 => p2438096 (fun t => p2478977 u0 u1 t u2 u3 u4)
  have p2478979 : (¬f 58 → ¬f 89 → ¬f 91 → f 115 → False) := fun u0 u1 u2 u3 => p2474030 (fun t => p2478978 t u0 u1 u2 u3)
  have p2478980 : (¬f 58 → ¬f 89 → f 115 → False) := fun u0 u1 u2 => p2478979 u0 u1 (fun t => p2477964 t) u2
  have p2478981 : (¬f 58 → f 115 → False) := fun u0 u1 => p2478980 u0 (fun t => p2477968 t) u1
  have p2478982 : (¬f 58 → False) := fun u0 => p2466246 (fun t => p2478981 u0 t)
  have p2478983 : (f 59 → False) := fun u0 => p2478982 (fun t => p4470 t u0)
  have p2478984 : (f 49 → False) := fun u0 => p2478982 (fun t => p4472 u0 t)
  have p2478985 : (f 41 → False) := fun u0 => p2478982 (fun t => p4473 u0 t)
  have p2478986 : (¬f 114 → False) := fun u0 => p2478982 (fun t => p2223197 t u0)
  have p2478987 : (¬f 106 → False) := fun u0 => p2478982 (fun t => p1095579 t u0)
  have p2478988 : (f 37 → False) := fun u0 => p2478982 (fun t => p1544203 u0 t)
  have p2478990 : (f 46 → f 58 → False) := fun u0 u1 => p2477948 (fun t => p2478989 u0 u1 t)
  have p2478991 : (f 46 → False) := fun u0 => p2478982 (fun t => p2478990 u0 t)
  have p2478992 : (f 84 → ¬f 89 → f 96 → f 114 → False) := fun u0 u1 u2 u3 => p2466246 (fun t => p2368195 u0 u1 u2 u3 t)
  have p2478993 : (f 84 → ¬f 89 → f 114 → False) := fun u0 u1 u2 => p2477954 (fun t => p2478992 u0 u1 t u2)
  have p2478994 : (f 84 → f 114 → False) := fun u0 u1 => p2478993 u0 (fun t => p2477968 t) u1
  have p2478995 : (f 84 → False) := fun u0 => p2478986 (fun t => p2478994 u0 t)
  have p2478996 : (f 100 → f 106 → f 115 → False) := fun u0 u1 u2 => p2478986 (fun t => p1679250 u0 u1 t u2)
  have p2478997 : (f 100 → f 106 → False) := fun u0 u1 => p2466246 (fun t => p2478996 u0 u1 t)
  have p2478998 : (f 100 → False) := fun u0 => p2478987 (fun t => p2478997 u0 t)
  have p2479005 : (f 107 → False) := fun u0 => p2478987 (fun t => p2478047 t u0)
  have p2479006 : (f 76 → f 106 → f 112 → f 114 → False) := fun u0 u1 u2 u3 => p2477954 (fun t => p2358505 u0 t u1 u2 u3)
  have p2479007 : (f 76 → f 106 → f 112 → False) := fun u0 u1 u2 => p2478986 (fun t => p2479006 u0 u1 u2 t)
  have p2479008 : (f 76 → f 106 → False) := fun u0 u1 => p2477956 (fun t => p2479007 u0 u1 t)
  have p2479009 : (f 76 → False) := fun u0 => p2478987 (fun t => p2479008 u0 t)
  have p2479010 : (¬f 20 → ¬f 84 → False) := fun u0 u1 => p1866783 u0 (fun t => p2438095 t) u1
  have p2479011 : (¬f 20 → False) := fun u0 => p2479010 u0 (fun t => p2478995 t)
  have p2479012 : (¬f 36 → ¬f 100 → False) := fun u0 u1 => p1866766 u0 (fun t => p2438095 t) u1
  have p2479013 : (¬f 36 → False) := fun u0 => p2479012 u0 (fun t => p2478998 t)
  have p2479014 : (¬f 43 → ¬f 107 → False) := fun u0 u1 => p1866764 u0 (fun t => p2438095 t) u1
  have p2479015 : (¬f 43 → False) := fun u0 => p2479014 u0 (fun t => p2479005 t)
  have p2479016 : (¬f 12 → ¬f 76 → False) := fun u0 u1 => p1866757 u0 (fun t => p2438095 t) u1
  have p2479017 : (¬f 12 → False) := fun u0 => p2479016 u0 (fun t => p2479009 t)
  have p2479018 : (f 44 → ¬f 76 → f 115 → False) := fun u0 u1 u2 => p2478986 (fun t => p2398691 u0 u1 t u2)
  have p2479019 : (f 44 → ¬f 76 → False) := fun u0 u1 => p2466246 (fun t => p2479018 u0 u1 t)
  have p2479020 : (f 44 → False) := fun u0 => p2479019 u0 (fun t => p2479009 t)
  have p2479022 : (f 11 → f 12 → False) := fun u0 u1 => p2479015 (fun t => p2479021 u0 u1 t)
  have p2479023 : (f 11 → False) := fun u0 => p2479017 (fun t => p2479022 u0 t)
  have p2479025 : (f 12 → f 28 → False) := fun u0 u1 => p2479011 (fun t => p2479024 u0 t u1)
  have p2479026 : (f 28 → False) := fun u0 => p2479017 (fun t => p2479025 t u0)
  have p2479030 : (¬f 11 → f 39 → f 43 → ¬f 44 → ¬f 59 → False) := fun u0 u1 u2 u3 u4 => p2479013 (fun t => p2477288 u0 t u1 u2 u3 u4)
  have p2479031 : (¬f 11 → f 39 → ¬f 44 → ¬f 59 → False) := fun u0 u1 u2 u3 => p2479015 (fun t => p2479030 u0 u1 t u2 u3)
  have p2479032 : (¬f 11 → f 39 → ¬f 59 → False) := fun u0 u1 u2 => p2479031 u0 u1 (fun t => p2479020 t) u2
  have p2479033 : (¬f 11 → f 39 → False) := fun u0 u1 => p2479032 u0 u1 (fun t => p2478983 t)
  have p2479034 : (f 39 → False) := fun u0 => p2479033 (fun t => p2479023 t) u0
  have p2479044 : (¬f 13 → ¬f 37 → f 45 → ¬f 46 → ¬f 173 → False) := fun u0 u1 u2 u3 u4 => p2223037 u0 u1 (fun t => p2478985 t) u2 u3 u4
  have p2479045 : (¬f 13 → ¬f 37 → f 45 → ¬f 173 → False) := fun u0 u1 u2 u3 => p2479044 u0 u1 u2 (fun t => p2478991 t) u3
  have p2479046 : (¬f 13 → f 45 → ¬f 173 → False) := fun u0 u1 u2 => p2479045 u0 (fun t => p2478988 t) u1 u2
  have p2479047 : (¬f 13 → ¬f 173 → False) := fun u0 u1 => p2474030 (fun t => p2479046 u0 t u1)
  have p2479048 : (¬f 13 → False) := fun u0 => p2479047 u0 (fun t => p2479042 t)
  have p2479049 : (f 53 → ¬f 55 → f 58 → ¬f 181 → False) := fun u0 u1 u2 u3 => p2223870 u0 (fun t => p2471399 t) u1 u2 u3
  have p2479050 : (f 53 → ¬f 55 → ¬f 181 → False) := fun u0 u1 u2 => p2478982 (fun t => p2479049 u0 u1 t u2)
  have p2479051 : (¬f 55 → ¬f 181 → False) := fun u0 u1 => p2471401 (fun t => p2479050 t u0 u1)
  have p2479052 : (¬f 55 → False) := fun u0 => p2479051 u0 (fun t => p2479043 t)
  have p2479053 : (¬f 21 → ¬f 37 → ¬f 49 → ¬f 54 → ¬f 181 → False) := fun u0 u1 u2 u3 u4 => p2471401 (fun t => p2223039 u0 u1 u2 t u3 u4)
  have p2479054 : (¬f 21 → ¬f 49 → ¬f 54 → ¬f 181 → False) := fun u0 u1 u2 u3 => p2479053 u0 (fun t => p2478988 t) u1 u2 u3
  have p2479055 : (¬f 21 → ¬f 54 → ¬f 181 → False) := fun u0 u1 u2 => p2479054 u0 (fun t => p2478984 t) u1 u2
  have p2479056 : (¬f 21 → ¬f 181 → False) := fun u0 u1 => p2479055 u0 (fun t => p2471399 t) u1
  have p2479057 : (¬f 21 → False) := fun u0 => p2479056 u0 (fun t => p2479043 t)
  have p2479058 : (f 29 → f 31 → ¬f 37 → ¬f 41 → ¬f 46 → ¬f 49 → f 53 → ¬f 54 → ¬f 173 → ¬f 181 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2474030 (fun t => p2448416 u0 u1 u2 u3 t u4 u5 u6 u7 u8 u9)
  have p2479059 : (f 29 → f 31 → ¬f 37 → ¬f 41 → ¬f 46 → ¬f 49 → ¬f 54 → ¬f 173 → ¬f 181 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2471401 (fun t => p2479058 u0 u1 u2 u3 u4 u5 t u6 u7 u8)
  have p2479060 : (f 29 → f 31 → ¬f 37 → ¬f 41 → ¬f 46 → ¬f 49 → ¬f 173 → ¬f 181 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2479059 u0 u1 u2 u3 u4 u5 (fun t => p2471399 t) u6 u7
  have p2479061 : (f 29 → f 31 → ¬f 37 → ¬f 41 → ¬f 46 → ¬f 49 → ¬f 181 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2479060 u0 u1 u2 u3 u4 u5 (fun t => p2479042 t) u6
  have p2479062 : (f 31 → ¬f 37 → ¬f 41 → ¬f 46 → ¬f 49 → ¬f 181 → False) := fun u0 u1 u2 u3 u4 u5 => p2477981 (fun t => p2479061 t u0 u1 u2 u3 u4 u5)
  have p2479063 : (f 31 → ¬f 41 → ¬f 46 → ¬f 49 → ¬f 181 → False) := fun u0 u1 u2 u3 u4 => p2479062 u0 (fun t => p2478988 t) u1 u2 u3 u4
  have p2479064 : (f 31 → ¬f 46 → ¬f 49 → ¬f 181 → False) := fun u0 u1 u2 u3 => p2479063 u0 (fun t => p2478985 t) u1 u2 u3
  have p2479065 : (f 31 → ¬f 49 → ¬f 181 → False) := fun u0 u1 u2 => p2479064 u0 (fun t => p2478991 t) u1 u2
  have p2479066 : (f 31 → ¬f 181 → False) := fun u0 u1 => p2479065 u0 (fun t => p2478984 t) u1
  have p2479067 : (f 31 → False) := fun u0 => p2479066 u0 (fun t => p2479043 t)
  have p2479069 : (f 23 → f 55 → False) := fun u0 u1 => p2458786 (fun t => p2479068 u0 u1 t)
  have p2479070 : (f 23 → False) := fun u0 => p2479052 (fun t => p2479069 u0 t)
  have p2479072 : (f 17 → f 21 → False) := fun u0 u1 => p2471401 (fun t => p2479071 u0 u1 t)
  have p2479073 : (f 17 → False) := fun u0 => p2479057 (fun t => p2479072 u0 t)
  have p2479074 : (f 12 → f 27 → ¬f 28 → ¬f 31 → ¬f 35 → f 43 → f 58 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2479013 (fun t => p102567 u0 u1 u2 u3 u4 t u5 u6)
  have p2479075 : (f 12 → f 27 → ¬f 28 → ¬f 31 → ¬f 35 → f 43 → False) := fun u0 u1 u2 u3 u4 u5 => p2478982 (fun t => p2479074 u0 u1 u2 u3 u4 u5 t)
  have p2479076 : (f 12 → ¬f 28 → ¬f 31 → ¬f 35 → f 43 → False) := fun u0 u1 u2 u3 u4 => p2477974 (fun t => p2479075 u0 t u1 u2 u3 u4)
  have p2479077 : (f 12 → ¬f 28 → ¬f 31 → ¬f 35 → False) := fun u0 u1 u2 u3 => p2479015 (fun t => p2479076 u0 u1 u2 u3 t)
  have p2479078 : (¬f 28 → ¬f 31 → ¬f 35 → False) := fun u0 u1 u2 => p2479017 (fun t => p2479077 t u0 u1 u2)
  have p2479079 : (¬f 31 → ¬f 35 → False) := fun u0 u1 => p2479078 (fun t => p2479026 t) u0 u1
  have p2479080 : (¬f 35 → False) := fun u0 => p2479079 (fun t => p2479067 t) u0
  have p2479081 : (f 13 → ¬f 23 → ¬f 33 → ¬f 39 → False) := fun u0 u1 u2 u3 => p2478361 u0 (fun t => p2479073 t) u1 u2 u3
  have p2479082 : (¬f 23 → ¬f 33 → ¬f 39 → False) := fun u0 u1 u2 => p2479048 (fun t => p2479081 t u0 u1 u2)
  have p2479083 : (¬f 23 → ¬f 33 → False) := fun u0 u1 => p2479082 u0 u1 (fun t => p2479034 t)
  have p2479084 : (¬f 33 → False) := fun u0 => p2479083 (fun t => p2479070 t) u0
  have p2479086 : (f 33 → f 35 → False) := fun u0 u1 => p2479015 (fun t => p2479085 u0 u1 t)
  have p2479087 : (f 35 → False) := fun u0 => p2479084 (fun t => p2479086 t u0)
  have p2479088 : (False) := p2479080 (fun t => p2479087 t)
  exact p2479088
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
