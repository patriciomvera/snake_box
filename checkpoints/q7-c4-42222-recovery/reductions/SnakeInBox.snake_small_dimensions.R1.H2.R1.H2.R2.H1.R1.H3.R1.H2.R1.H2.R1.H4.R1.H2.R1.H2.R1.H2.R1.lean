import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,6,36,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 22 → f 32 → f 48 → f 56 → ¬f 66 → ¬f 73 → ¬f 89 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 122 → ¬f 123 → f 124 → ¬f 126 → False) ∧ (¬f 10 → f 14 → f 20 → f 22 → f 26 → f 32 → ¬f 48 → ¬f 56 → ¬f 60 → ¬f 63 → ¬f 90 → f 91 → ¬f 124 → False) ∧ (f 22 → f 32 → ¬f 52 → f 56 → ¬f 58 → ¬f 59 → f 60 → ¬f 63 → ¬f 66 → f 84 → f 90 → f 91 → ¬f 122 → False) ∧ (¬f 14 → f 22 → f 32 → f 48 → f 56 → ¬f 74 → f 90 → ¬f 92 → ¬f 100 → ¬f 122 → ¬f 123 → f 124 → False) ∧ (¬f 14 → f 22 → f 32 → f 48 → ¬f 56 → ¬f 60 → ¬f 74 → f 90 → ¬f 122 → ¬f 124 → ¬f 126 → False) ∧ (¬f 48 → ¬f 63 → ¬f 82 → ¬f 89 → ¬f 116 → ¬f 120 → ¬f 122 → ¬f 123 → f 126 → ¬f 128 → False) ∧ (¬f 84 → ¬f 89 → f 91 → ¬f 92 → f 93 → ¬f 95 → f 105 → ¬f 107 → ¬f 123 → ¬f 125 → False) ∧ (f 20 → ¬f 22 → f 26 → f 32 → ¬f 48 → ¬f 60 → ¬f 63 → ¬f 90 → f 91 → ¬f 124 → False) ∧ (¬f 14 → f 22 → f 32 → f 48 → f 56 → ¬f 60 → ¬f 74 → f 90 → ¬f 122 → ¬f 124 → False) ∧ (f 22 → f 32 → f 48 → f 56 → ¬f 60 → ¬f 63 → f 90 → ¬f 91 → ¬f 122 → f 124 → False) ∧ (f 56 → ¬f 60 → ¬f 63 → ¬f 90 → ¬f 91 → ¬f 122 → ¬f 124 → ¬f 125 → f 126 → False) ∧ (¬f 60 → ¬f 66 → ¬f 73 → ¬f 81 → f 90 → f 91 → ¬f 122 → ¬f 123 → ¬f 125 → False) ∧ (f 26 → f 32 → ¬f 56 → ¬f 60 → ¬f 63 → ¬f 90 → ¬f 91 → ¬f 124 → f 126 → False)
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,6,36,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 14 → f 20 → f 22 → f 32 → ¬f 60 → ¬f 63 → ¬f 90 → f 91 → ¬f 124 → False) ∧ (f 14 → f 22 → f 32 → f 48 → ¬f 60 → ¬f 63 → f 90 → ¬f 122 → ¬f 124 → False) ∧ (f 28 → ¬f 32 → ¬f 56 → f 60 → ¬f 66 → ¬f 89 → f 90 → f 91 → f 120 → False) ∧ (¬f 20 → ¬f 84 → f 90 → ¬f 118 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False) ∧ (f 14 → f 22 → ¬f 48 → ¬f 60 → ¬f 62 → ¬f 63 → ¬f 90 → ¬f 124 → False) ∧ (¬f 63 → ¬f 111 → ¬f 117 → ¬f 120 → ¬f 123 → ¬f 125 → ¬f 128 → False) ∧ (f 14 → ¬f 28 → ¬f 32 → f 48 → ¬f 56 → f 60 → f 120 → f 126 → False) ∧ (¬f 48 → ¬f 63 → f 109 → ¬f 120 → ¬f 123 → ¬f 125 → ¬f 128 → False) ∧ (¬f 66 → ¬f 73 → ¬f 81 → ¬f 82 → ¬f 113 → ¬f 116 → ¬f 122 → False) ∧ (f 14 → f 20 → f 22 → ¬f 28 → f 32 → ¬f 44 → f 48 → f 60 → False) ∧ (f 32 → ¬f 60 → ¬f 63 → ¬f 90 → ¬f 91 → ¬f 124 → ¬f 126 → False) ∧ (¬f 60 → ¬f 74 → ¬f 84 → f 90 → f 91 → ¬f 122 → ¬f 124 → False) ∧ (¬f 14 → f 48 → ¬f 56 → ¬f 60 → ¬f 63 → f 90 → f 126 → False) ∧ (¬f 3 → f 22 → f 32 → ¬f 33 → ¬f 60 → ¬f 91 → ¬f 124 → False) ∧ (¬f 89 → ¬f 105 → ¬f 113 → ¬f 122 → ¬f 123 → ¬f 125 → False) ∧ (f 22 → ¬f 28 → f 56 → ¬f 58 → f 60 → f 90 → ¬f 122 → False) ∧ (f 20 → f 26 → f 32 → f 48 → ¬f 60 → ¬f 90 → ¬f 124 → False) ∧ (¬f 89 → f 109 → f 111 → ¬f 113 → ¬f 122 → ¬f 123 → False) ∧ (f 59 → f 60 → False)
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,6,36,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 63 → ¬f 89 → ¬f 105 → ¬f 113 → f 124 → ¬f 125 → False) ∧ (f 81 → f 91 → ¬f 105 → ¬f 122 → ¬f 123 → ¬f 125 → False) ∧ (¬f 66 → ¬f 82 → f 90 → ¬f 100 → ¬f 113 → ¬f 116 → False) ∧ (f 20 → f 22 → f 26 → f 32 → f 56 → f 62 → ¬f 90 → False) ∧ (¬f 63 → ¬f 75 → ¬f 89 → f 91 → ¬f 92 → f 93 → False) ∧ (f 32 → ¬f 48 → f 90 → f 91 → f 100 → f 107 → False) ∧ (¬f 84 → ¬f 100 → f 116 → ¬f 120 → ¬f 124 → False) ∧ (¬f 60 → f 90 → ¬f 92 → ¬f 94 → ¬f 124 → False) ∧ (¬f 60 → f 74 → ¬f 81 → f 90 → ¬f 124 → False) ∧ (f 48 → ¬f 56 → ¬f 62 → f 90 → ¬f 120 → False) ∧ (¬f 14 → ¬f 28 → ¬f 56 → f 60 → f 120 → False) ∧ (f 73 → ¬f 84 → f 90 → f 91 → ¬f 123 → False) ∧ (f 14 → f 22 → ¬f 93 → f 94 → ¬f 126 → False) ∧ (¬f 73 → f 105 → ¬f 107 → ¬f 109 → False) ∧ (¬f 92 → f 100 → ¬f 123 → f 124 → False) ∧ (¬f 56 → f 90 → ¬f 120 → ¬f 126 → False) ∧ (¬f 20 → ¬f 60 → f 91 → ¬f 124 → False) ∧ (¬f 48 → ¬f 63 → f 126 → f 128 → False) ∧ (¬f 63 → f 124 → f 126 → f 128 → False) ∧ (¬f 63 → f 120 → f 126 → f 128 → False) ∧ (f 91 → ¬f 100 → f 107 → f 124 → False) ∧ (¬f 28 → ¬f 56 → f 60 → ¬f 126 → False) ∧ (¬f 56 → f 62 → f 90 → ¬f 120 → False) ∧ (¬f 28 → ¬f 56 → f 60 → f 84 → False) ∧ (f 28 → f 32 → f 60 → ¬f 84 → False) ∧ (¬f 63 → f 91 → f 93 → f 95 → False) ∧ (f 90 → f 92 → f 124 → False)
def H4 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,6,36,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 81 → f 84 → f 91 → f 120 → False) ∧ (f 14 → f 22 → f 32 → f 63 → False) ∧ (¬f 63 → f 123 → f 124 → False) ∧ (¬f 26 → ¬f 60 → ¬f 90 → False) ∧ (¬f 48 → f 120 → f 126 → False) ∧ (f 118 → f 120 → f 126 → False) ∧ (¬f 66 → ¬f 73 → f 113 → False) ∧ (¬f 56 → f 60 → ¬f 120 → False) ∧ (¬f 63 → f 93 → f 125 → False) ∧ (¬f 63 → f 91 → f 123 → False) ∧ (f 84 → f 116 → f 124 → False) ∧ (¬f 56 → f 84 → f 116 → False) ∧ (¬f 22 → ¬f 60 → f 90 → False) ∧ (¬f 48 → f 90 → f 124 → False) ∧ (f 75 → f 91 → f 107 → False) ∧ (¬f 14 → f 74 → f 90 → False) ∧ (f 28 → f 60 → ¬f 91 → False) ∧ (¬f 32 → f 56 → f 60 → False) ∧ (f 89 → f 90 → f 91 → False) ∧ (f 82 → f 84 → f 90 → False) ∧ (f 90 → f 91 → f 92 → False) ∧ (f 10 → f 14 → f 26 → False) ∧ (f 52 → f 56 → f 60 → False) ∧ (f 44 → f 48 → f 60 → False) ∧ (f 32 → f 56 → f 63 → False) ∧ (f 66 → f 90 → f 91 → False) ∧ (f 73 → f 84 → f 90 → False) ∧ (f 74 → f 82 → f 94 → False) ∧ (f 109 → f 117 → False) ∧ (f 120 → f 124 → False) ∧ (f 122 → f 126 → False) ∧ (f 125 → f 126 → False) ∧ (¬f 32 → ¬f 60 → False) ∧ (¬f 90 → f 124 → False) ∧ (f 33 → ¬f 124 → False) ∧ (f 90 → f 122 → False) ∧ (¬f 60 → f 63 → False) ∧ (f 60 → ¬f 90 → False) ∧ (¬f 22 → f 60 → False) ∧ (f 3 → ¬f 124 → False) ∧ (f 58 → f 60 → False) ∧ (f 84 → False)
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro g0 g1 g2 g3 z inj adj a b c d e len hb hc hd sh he
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  obtain ⟨p2487486,p2486738,p2483651,p2487030,p2486847,p2455115,p2487121,p2486550,p2486949,p2487442,p2485730,p1007347,p2485119⟩ := g0 z inj adj a b c d e len hb hc hd sh he
  obtain ⟨p2486687,p2487349,p2483341,p2481350,p2486802,p2478455,p2481345,p2442044,p2320383,p2457262,p2484979,p2465526,p2478536,p2488222,p4469,p2482635,p2486088,p1307667,p2478099⟩ := g1 z inj adj a b c d e len hb hc hd sh he
  obtain ⟨p2305115,p2305171,p2478501,p2486756,p2039369,p2478410,p2478041,p2478605,p2478207,p2478404,p2481207,p2478301,p2478463,p2478061,p2478316,p2478386,p1453878,p1936020,p1955895,p1955897,p2478315,p2481078,p2487357,p2480439,p1954949,p1955902,p2478036⟩ := g2 z inj adj a b c d e len hb hc hd sh he
  obtain ⟨p2478369,p2478469,p311016,p1846767,p1862849,p2304743,p2305422,p2478454,p1955888,p1955889,p2304742,p2313460,p2478430,p2478472,p2478101,p2478461,p2483202,p2483620,p5785,p2304741,p2478037,p2478043,p2478049,p2478118,p2478241,p2478313,p2478341,p2488261,p4363,p1724142,p2304738,p2305139,p2478474,p2478545,p2487531,p2304740,p2478513,p2479498,p2480411,p2487529,p2478130,p2488244⟩ := g3 z inj adj a b c d e len hb hc hd sh he
  have p2481208 : (¬f 14 → ¬f 28 → ¬f 56 → f 60 → False) := fun u0 u1 u2 u3 => p2478454 u2 u3 (fun t => p2481207 u0 u1 u2 u3 t)
  have p2481346 : (¬f 28 → ¬f 32 → f 48 → ¬f 56 → f 60 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2481208 (fun t => p2481345 t u0 u1 u2 u3 u4 u5 u6) u0 u3 u4
  have p2481347 : (¬f 28 → ¬f 32 → ¬f 56 → f 60 → f 120 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p1862849 (fun t => p2481346 u0 u1 t u2 u3 u4 u5) u4 u5
  have p2481348 : (¬f 28 → ¬f 32 → ¬f 56 → f 60 → f 120 → False) := fun u0 u1 u2 u3 u4 => p2481078 u0 u2 u3 (fun t => p2481347 u0 u1 u2 u3 u4 t)
  have p2481349 : (¬f 28 → ¬f 32 → ¬f 56 → f 60 → False) := fun u0 u1 u2 u3 => p2478454 u2 u3 (fun t => p2481348 u0 u1 u2 u3 t)
  have p2481351 : (¬f 20 → ¬f 63 → ¬f 84 → f 90 → ¬f 118 → f 120 → ¬f 122 → ¬f 125 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2481350 u0 u2 u3 u4 u6 u7 u8 (fun t => p1955897 u1 u5 u8 t)
  have p2481352 : (f 14 → f 22 → ¬f 28 → f 32 → ¬f 44 → f 48 → f 60 → ¬f 63 → ¬f 84 → f 90 → ¬f 118 → f 120 → ¬f 122 → ¬f 125 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2481351 (fun t => p2457262 u0 t u1 u2 u3 u4 u5 u6) u7 u8 u9 u10 u11 u12 u13 u14
  have p2481353 : (f 14 → f 22 → ¬f 28 → f 32 → ¬f 44 → f 48 → f 60 → ¬f 84 → f 90 → ¬f 118 → f 120 → ¬f 122 → ¬f 125 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2481352 u0 u1 u2 u3 u4 u5 u6 (fun t => p2478469 u0 u1 u3 t) u7 u8 u9 u10 u11 u12 u13
  have p2481354 : (f 14 → f 22 → ¬f 28 → ¬f 44 → f 48 → ¬f 56 → f 60 → ¬f 84 → f 90 → ¬f 118 → f 120 → ¬f 122 → ¬f 125 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2481349 u2 (fun t => p2481353 u0 u1 u2 t u3 u4 u6 u7 u8 u9 u10 u11 u12 u13) u5 u6
  have p2481355 : (f 22 → ¬f 28 → ¬f 44 → f 48 → ¬f 56 → f 60 → ¬f 84 → f 90 → ¬f 118 → f 120 → ¬f 122 → ¬f 125 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2481208 (fun t => p2481354 t u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12) u1 u4 u5
  have p2481356 : (f 22 → ¬f 28 → f 48 → ¬f 56 → f 60 → ¬f 84 → f 90 → ¬f 118 → f 120 → ¬f 122 → ¬f 125 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2481355 u0 u1 (fun t => p2478118 t u2 u4) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11
  have p2481357 : (f 22 → ¬f 28 → f 48 → ¬f 56 → f 60 → ¬f 84 → f 90 → f 120 → ¬f 122 → ¬f 125 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2481356 u0 u1 u2 u3 u4 u5 u6 (fun t => p2304743 t u7 u10) u7 u8 u9 u10
  have p2481358 : (f 22 → ¬f 28 → ¬f 56 → f 60 → ¬f 84 → f 90 → f 120 → ¬f 122 → ¬f 125 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p1862849 (fun t => p2481357 u0 u1 t u2 u3 u4 u5 u6 u7 u8 u9) u6 u9
  have p2481359 : (f 22 → ¬f 28 → ¬f 56 → f 60 → ¬f 84 → f 90 → f 120 → ¬f 122 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2481358 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p2305139 t u8) u8
  have p2481360 : (f 22 → ¬f 28 → ¬f 56 → f 60 → ¬f 84 → f 90 → f 120 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2481078 u1 u2 u3 (fun t => p2481359 u0 u1 u2 u3 u4 u5 u6 u7 t)
  have p2481361 : (f 22 → ¬f 28 → ¬f 56 → f 60 → f 90 → f 120 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2481360 u0 u1 u2 u3 (fun t => p2480439 u1 u2 u3 t) u4 u5 u6
  have p2481362 : (f 22 → ¬f 28 → ¬f 56 → f 60 → f 90 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 => p2478454 u2 u3 (fun t => p2481361 u0 u1 u2 u3 u4 t u5)
  have p2481363 : (f 22 → ¬f 28 → ¬f 56 → f 60 → f 90 → False) := fun u0 u1 u2 u3 u4 => p2481362 u0 u1 u2 u3 u4 (fun t => p2304740 u4 t)
  have p2481364 : (f 22 → ¬f 28 → ¬f 56 → f 60 → False) := fun u0 u1 u2 u3 => p2479498 u3 (fun t => p2481363 u0 u1 u2 u3 t)
  have p2481365 : (¬f 28 → ¬f 56 → f 60 → False) := fun u0 u1 u2 => p2480411 (fun t => p2481364 t u0 u1 u2) u2
  have p2482636 : (f 22 → ¬f 28 → ¬f 58 → f 60 → f 90 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 => p2481365 u1 (fun t => p2482635 u0 u1 t u2 u3 u4 u5) u3
  have p2482637 : (f 22 → ¬f 28 → f 60 → f 90 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 => p2482636 u0 u1 (fun t => p2478130 t u2) u2 u3 u4
  have p2482638 : (f 22 → ¬f 28 → f 60 → f 90 → False) := fun u0 u1 u2 u3 => p2482637 u0 u1 u2 u3 (fun t => p2304740 u3 t)
  have p2482639 : (f 22 → ¬f 28 → f 60 → False) := fun u0 u1 u2 => p2479498 u2 (fun t => p2482638 u0 u1 u2 t)
  have p2482640 : (¬f 28 → f 60 → False) := fun u0 u1 => p2480411 (fun t => p2482639 t u0 u1) u1
  have p2483203 : (f 60 → ¬f 91 → False) := fun u0 u1 => p2482640 (fun t => p2483202 t u0 u1) u0
  have p2483342 : (¬f 32 → ¬f 56 → f 60 → ¬f 66 → ¬f 89 → f 90 → f 91 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2482640 (fun t => p2483341 t u0 u1 u2 u3 u4 u5 u6 u7) u2
  have p2483343 : (¬f 32 → ¬f 56 → f 60 → ¬f 66 → f 90 → f 91 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2483342 u0 u1 u2 u3 (fun t => p5785 t u4 u5) u4 u5 u6
  have p2483344 : (¬f 32 → ¬f 56 → f 60 → f 90 → f 91 → f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p2483343 u0 u1 u2 (fun t => p2478313 t u3 u4) u3 u4 u5
  have p2483345 : (¬f 32 → ¬f 56 → f 60 → f 90 → f 120 → False) := fun u0 u1 u2 u3 u4 => p2483203 u2 (fun t => p2483344 u0 u1 u2 u3 t u4)
  have p2483346 : (¬f 32 → ¬f 56 → f 60 → f 120 → False) := fun u0 u1 u2 u3 => p2479498 u2 (fun t => p2483345 u0 u1 u2 t u3)
  have p2483347 : (¬f 32 → ¬f 56 → f 60 → False) := fun u0 u1 u2 => p2478454 u1 u2 (fun t => p2483346 u0 u1 u2 t)
  have p2483348 : (¬f 66 → ¬f 73 → ¬f 81 → ¬f 82 → ¬f 116 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 => p2320383 u0 u1 u2 u3 (fun t => p2305422 u0 u1 t) u4 u5
  have p2483349 : (¬f 66 → ¬f 73 → ¬f 82 → f 84 → f 91 → ¬f 116 → f 120 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2483348 u0 u1 (fun t => p2478369 t u3 u4 u6) u2 u5 u7
  have p2483350 : (¬f 56 → ¬f 66 → ¬f 73 → ¬f 82 → f 84 → f 91 → f 120 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2483349 u1 u2 u3 u4 u5 (fun t => p2313460 u0 u4 t) u6 u7
  have p2483351 : (¬f 56 → ¬f 66 → ¬f 73 → f 84 → f 90 → f 91 → f 120 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2483350 u0 u1 u2 (fun t => p2304741 t u3 u4) u3 u5 u6 u7
  have p2483352 : (¬f 56 → ¬f 66 → f 84 → f 90 → f 91 → f 120 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2483351 u0 u1 (fun t => p2478341 t u2 u3) u2 u3 u4 u5 u6
  have p2483353 : (f 28 → f 32 → ¬f 56 → f 60 → ¬f 66 → f 90 → f 91 → f 120 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p1954949 u0 u1 u3 (fun t => p2483352 u2 u4 t u5 u6 u7 u8)
  have p2483354 : (f 28 → ¬f 56 → f 60 → ¬f 66 → f 90 → f 91 → f 120 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2483347 (fun t => p2483353 u0 t u1 u2 u3 u4 u5 u6 u7) u1 u2
  have p2483355 : (f 28 → ¬f 56 → f 60 → ¬f 66 → f 90 → f 91 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2478454 u1 u2 (fun t => p2483354 u0 u1 u2 u3 u4 u5 t u6)
  have p2483356 : (f 28 → ¬f 56 → f 60 → ¬f 66 → f 90 → f 91 → False) := fun u0 u1 u2 u3 u4 u5 => p2483355 u0 u1 u2 u3 u4 u5 (fun t => p2304740 u4 t)
  have p2483357 : (¬f 56 → f 60 → ¬f 66 → f 90 → f 91 → False) := fun u0 u1 u2 u3 u4 => p2482640 (fun t => p2483356 t u0 u1 u2 u3 u4) u1
  have p2483358 : (¬f 56 → f 60 → f 90 → f 91 → False) := fun u0 u1 u2 u3 => p2483357 u0 u1 (fun t => p2478313 t u2 u3) u2 u3
  have p2483359 : (¬f 56 → f 60 → f 90 → False) := fun u0 u1 u2 => p2483203 u1 (fun t => p2483358 u0 u1 u2 t)
  have p2483360 : (¬f 56 → f 60 → False) := fun u0 u1 => p2479498 u1 (fun t => p2483359 u0 u1 t)
  have p2483621 : (¬f 32 → f 60 → False) := fun u0 u1 => p2483360 (fun t => p2483620 u0 t u1) u1
  have p2483652 : (f 22 → f 32 → ¬f 52 → f 56 → ¬f 58 → ¬f 59 → f 60 → ¬f 66 → f 84 → f 90 → f 91 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2483651 u0 u1 u2 u3 u4 u5 u6 (fun t => p2478241 u1 u3 t) u7 u8 u9 u10 u11
  have p2483653 : (f 22 → f 28 → f 32 → ¬f 52 → f 56 → ¬f 58 → ¬f 59 → f 60 → ¬f 66 → f 90 → f 91 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p1954949 u1 u2 u7 (fun t => p2483652 u0 u2 u3 u4 u5 u6 u7 u8 t u9 u10 u11)
  have p2483654 : (f 22 → f 28 → ¬f 52 → f 56 → ¬f 58 → ¬f 59 → f 60 → ¬f 66 → f 90 → f 91 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2483621 (fun t => p2483653 u0 u1 t u2 u3 u4 u5 u6 u7 u8 u9 u10) u6
  have p2483655 : (f 22 → f 28 → f 56 → ¬f 58 → ¬f 59 → f 60 → ¬f 66 → f 90 → f 91 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2483654 u0 u1 (fun t => p2478049 t u2 u5) u2 u3 u4 u5 u6 u7 u8 u9
  have p2483656 : (f 22 → f 28 → ¬f 58 → ¬f 59 → f 60 → ¬f 66 → f 90 → f 91 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2483360 (fun t => p2483655 u0 u1 t u2 u3 u4 u5 u6 u7 u8) u4
  have p2483657 : (f 22 → f 28 → ¬f 58 → ¬f 59 → f 60 → f 90 → f 91 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2483656 u0 u1 u2 u3 u4 (fun t => p2478313 t u5 u6) u5 u6 u7
  have p2483658 : (f 22 → f 28 → ¬f 58 → ¬f 59 → f 60 → f 90 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2483203 u4 (fun t => p2483657 u0 u1 u2 u3 u4 u5 t u6)
  have p2483659 : (f 22 → ¬f 58 → ¬f 59 → f 60 → f 90 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 => p2482640 (fun t => p2483658 u0 t u1 u2 u3 u4 u5) u3
  have p2483660 : (¬f 58 → ¬f 59 → f 60 → f 90 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 => p2480411 (fun t => p2483659 t u0 u1 u2 u3 u4) u2
  have p2483661 : (¬f 58 → ¬f 59 → f 60 → f 90 → False) := fun u0 u1 u2 u3 => p2483660 u0 u1 u2 u3 (fun t => p2304740 u3 t)
  have p2483662 : (¬f 58 → ¬f 59 → f 60 → False) := fun u0 u1 u2 => p2479498 u2 (fun t => p2483661 u0 u1 u2 t)
  have p2483663 : (¬f 59 → f 60 → False) := fun u0 u1 => p2483662 (fun t => p2478130 t u1) u0 u1
  have p2483664 : (f 60 → False) := fun u0 => p2483663 (fun t => p2478099 t u0) u0
  have p2483665 : (f 63 → False) := fun u0 => p2478513 (fun t => p2483664 t) u0
  have p2483666 : (¬f 32 → False) := fun u0 => p2478474 u0 (fun t => p2483664 t)
  have p2484980 : (f 32 → ¬f 60 → ¬f 63 → ¬f 90 → ¬f 91 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p2484979 u0 u1 u2 u3 u4 (fun t => p2478545 u3 t) u5
  have p2484981 : (f 32 → ¬f 60 → ¬f 90 → ¬f 91 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 => p2484980 u0 u1 (fun t => p2483665 t) u2 u3 u4
  have p2484982 : (f 32 → ¬f 90 → ¬f 91 → ¬f 126 → False) := fun u0 u1 u2 u3 => p2484981 u0 (fun t => p2483664 t) u1 u2 u3
  have p2484983 : (¬f 90 → ¬f 91 → ¬f 126 → False) := fun u0 u1 u2 => p2483666 (fun t => p2484982 t u0 u1 u2)
  have p2485120 : (f 26 → f 32 → ¬f 56 → ¬f 60 → ¬f 63 → ¬f 90 → ¬f 91 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2485119 u0 u1 u2 u3 u4 u5 u6 (fun t => p2478545 u5 t) u7
  have p2485121 : (f 32 → ¬f 56 → ¬f 60 → ¬f 63 → ¬f 90 → ¬f 91 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p1846767 (fun t => p2485120 t u0 u1 u2 u3 u4 u5 u6) u2 u4
  have p2485122 : (f 32 → ¬f 56 → ¬f 60 → ¬f 63 → ¬f 90 → ¬f 91 → False) := fun u0 u1 u2 u3 u4 u5 => p2484983 u4 u5 (fun t => p2485121 u0 u1 u2 u3 u4 u5 t)
  have p2485123 : (f 32 → ¬f 56 → ¬f 60 → ¬f 90 → ¬f 91 → False) := fun u0 u1 u2 u3 u4 => p2485122 u0 u1 u2 (fun t => p2483665 t) u3 u4
  have p2485124 : (f 32 → ¬f 56 → ¬f 90 → ¬f 91 → False) := fun u0 u1 u2 u3 => p2485123 u0 u1 (fun t => p2483664 t) u2 u3
  have p2485125 : (¬f 56 → ¬f 90 → ¬f 91 → False) := fun u0 u1 u2 => p2483666 (fun t => p2485124 t u0 u1 u2)
  have p2485731 : (¬f 60 → ¬f 63 → ¬f 90 → ¬f 91 → ¬f 122 → ¬f 124 → ¬f 125 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2485125 (fun t => p2485730 t u0 u1 u2 u3 u4 u5 u6 u7) u2 u3
  have p2485732 : (¬f 60 → ¬f 63 → ¬f 90 → ¬f 91 → ¬f 122 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2485731 u0 u1 u2 u3 u4 u5 (fun t => p2305139 t u6) u6
  have p2485733 : (¬f 60 → ¬f 63 → ¬f 90 → ¬f 91 → ¬f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p2485732 u0 u1 u2 u3 (fun t => p2304738 t u5) u4 u5
  have p2485734 : (¬f 60 → ¬f 63 → ¬f 90 → ¬f 91 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p2484983 u2 u3 (fun t => p2485733 u0 u1 u2 u3 u4 t)
  have p2485735 : (¬f 60 → ¬f 63 → ¬f 90 → ¬f 91 → False) := fun u0 u1 u2 u3 => p2485734 u0 u1 u2 u3 (fun t => p2478545 u2 t)
  have p2485736 : (¬f 60 → ¬f 90 → ¬f 91 → False) := fun u0 u1 u2 => p2485735 u0 (fun t => p2483665 t) u1 u2
  have p2485737 : (¬f 90 → ¬f 91 → False) := fun u0 u1 => p2485736 (fun t => p2483664 t) u0 u1
  have p2486089 : (f 26 → f 32 → f 48 → ¬f 60 → ¬f 90 → f 91 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p1453878 (fun t => p2486088 t u0 u1 u2 u3 u4 u6) u3 u5 u6
  have p2486090 : (f 26 → f 32 → f 48 → ¬f 60 → ¬f 90 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2485737 u4 (fun t => p2486089 u0 u1 u2 u3 u4 t u5)
  have p2486091 : (f 26 → f 32 → f 48 → ¬f 60 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 => p2486090 u0 u1 u2 u3 u4 (fun t => p2478545 u4 t)
  have p2486092 : (f 32 → f 48 → ¬f 60 → ¬f 90 → False) := fun u0 u1 u2 u3 => p1846767 (fun t => p2486091 t u0 u1 u2 u3) u2 u3
  have p2486093 : (f 48 → ¬f 60 → ¬f 90 → False) := fun u0 u1 u2 => p2483666 (fun t => p2486092 t u0 u1 u2)
  have p2486094 : (f 48 → ¬f 90 → False) := fun u0 u1 => p2486093 u0 (fun t => p2483664 t) u1
  have p2486551 : (¬f 22 → f 26 → f 32 → ¬f 48 → ¬f 60 → ¬f 63 → ¬f 90 → f 91 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p1453878 (fun t => p2486550 t u0 u1 u2 u3 u4 u5 u6 u7 u8) u4 u7 u8
  have p2486552 : (¬f 22 → f 26 → f 32 → ¬f 48 → ¬f 60 → ¬f 63 → ¬f 90 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2485737 u6 (fun t => p2486551 u0 u1 u2 u3 u4 u5 u6 t u7)
  have p2486553 : (¬f 22 → f 26 → f 32 → ¬f 48 → ¬f 60 → ¬f 63 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2486552 u0 u1 u2 u3 u4 u5 u6 (fun t => p2478545 u6 t)
  have p2486554 : (¬f 22 → f 32 → ¬f 48 → ¬f 60 → ¬f 63 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 u5 => p1846767 (fun t => p2486553 u0 t u1 u2 u3 u4 u5) u3 u5
  have p2486555 : (¬f 22 → f 32 → ¬f 60 → ¬f 63 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 => p2486554 u0 u1 (fun t => p2486094 t u4) u2 u3 u4
  have p2486556 : (¬f 22 → f 32 → ¬f 60 → ¬f 90 → False) := fun u0 u1 u2 u3 => p2486555 u0 u1 u2 (fun t => p2483665 t) u3
  have p2486557 : (¬f 22 → f 32 → ¬f 90 → False) := fun u0 u1 u2 => p2486556 u0 u1 (fun t => p2483664 t) u2
  have p2486558 : (¬f 22 → ¬f 90 → False) := fun u0 u1 => p2483666 (fun t => p2486557 u0 t u1)
  have p2486688 : (¬f 14 → f 20 → f 32 → ¬f 60 → ¬f 63 → ¬f 90 → f 91 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2486558 (fun t => p2486687 u0 u1 t u2 u3 u4 u5 u6 u7) u5
  have p2486689 : (¬f 14 → f 32 → ¬f 60 → ¬f 63 → ¬f 90 → f 91 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p1453878 (fun t => p2486688 u0 t u1 u2 u3 u4 u5 u6) u2 u5 u6
  have p2486690 : (¬f 14 → f 32 → ¬f 60 → ¬f 63 → ¬f 90 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2485737 u4 (fun t => p2486689 u0 u1 u2 u3 u4 t u5)
  have p2486691 : (¬f 14 → f 32 → ¬f 60 → ¬f 63 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 => p2486690 u0 u1 u2 u3 u4 (fun t => p2478545 u4 t)
  have p2486692 : (¬f 14 → f 32 → ¬f 60 → ¬f 90 → False) := fun u0 u1 u2 u3 => p2486691 u0 u1 u2 (fun t => p2483665 t) u3
  have p2486693 : (¬f 14 → ¬f 60 → ¬f 90 → False) := fun u0 u1 u2 => p2483666 (fun t => p2486692 u0 t u1 u2)
  have p2486694 : (¬f 14 → ¬f 90 → False) := fun u0 u1 => p2486693 u0 (fun t => p2483664 t) u1
  have p2486739 : (¬f 10 → f 14 → f 22 → f 26 → f 32 → ¬f 48 → ¬f 56 → ¬f 60 → ¬f 63 → ¬f 90 → f 91 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p1453878 (fun t => p2486738 u0 u1 t u2 u3 u4 u5 u6 u7 u8 u9 u10 u11) u7 u10 u11
  have p2486740 : (¬f 10 → f 14 → f 22 → f 26 → f 32 → ¬f 48 → ¬f 56 → ¬f 60 → ¬f 63 → ¬f 90 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2485737 u9 (fun t => p2486739 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 t u10)
  have p2486741 : (¬f 10 → f 14 → f 22 → f 26 → f 32 → ¬f 48 → ¬f 56 → ¬f 60 → ¬f 63 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2486740 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p2478545 u9 t)
  have p2486742 : (¬f 10 → f 14 → f 22 → f 26 → f 32 → ¬f 56 → ¬f 60 → ¬f 63 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2486741 u0 u1 u2 u3 u4 (fun t => p2486094 t u8) u5 u6 u7 u8
  have p2486743 : (¬f 10 → f 14 → f 26 → f 32 → ¬f 56 → ¬f 60 → ¬f 63 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2486558 (fun t => p2486742 u0 u1 t u2 u3 u4 u5 u6 u7) u7
  have p2486744 : (f 14 → f 26 → f 32 → ¬f 56 → ¬f 60 → ¬f 63 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2486743 (fun t => p2478043 t u0 u1) u0 u1 u2 u3 u4 u5 u6
  have p2486745 : (f 26 → f 32 → ¬f 56 → ¬f 60 → ¬f 63 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 u5 => p2486694 (fun t => p2486744 t u0 u1 u2 u3 u4 u5) u5
  have p2486746 : (f 32 → ¬f 56 → ¬f 60 → ¬f 63 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 => p1846767 (fun t => p2486745 t u0 u1 u2 u3 u4) u2 u4
  have p2486747 : (f 32 → ¬f 56 → ¬f 60 → ¬f 90 → False) := fun u0 u1 u2 u3 => p2486746 u0 u1 u2 (fun t => p2483665 t) u3
  have p2486748 : (f 32 → ¬f 56 → ¬f 90 → False) := fun u0 u1 u2 => p2486747 u0 u1 (fun t => p2483664 t) u2
  have p2486749 : (¬f 56 → ¬f 90 → False) := fun u0 u1 => p2483666 (fun t => p2486748 t u0 u1)
  have p2486757 : (f 20 → f 26 → f 32 → f 56 → f 62 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 u5 => p2486558 (fun t => p2486756 u0 t u1 u2 u3 u4 u5) u5
  have p2486758 : (f 26 → f 32 → f 56 → ¬f 60 → f 62 → ¬f 90 → f 91 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p1453878 (fun t => p2486757 t u0 u1 u2 u4 u5) u3 u6 u7
  have p2486759 : (f 26 → f 32 → f 56 → ¬f 60 → f 62 → ¬f 90 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2485737 u5 (fun t => p2486758 u0 u1 u2 u3 u4 u5 t u6)
  have p2486760 : (f 26 → f 32 → f 56 → ¬f 60 → f 62 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 u5 => p2486759 u0 u1 u2 u3 u4 u5 (fun t => p2478545 u5 t)
  have p2486761 : (f 32 → f 56 → ¬f 60 → f 62 → ¬f 90 → False) := fun u0 u1 u2 u3 u4 => p1846767 (fun t => p2486760 t u0 u1 u2 u3 u4) u2 u4
  have p2486762 : (f 32 → ¬f 60 → f 62 → ¬f 90 → False) := fun u0 u1 u2 u3 => p2486749 (fun t => p2486761 u0 t u1 u2 u3) u3
  have p2486763 : (¬f 60 → f 62 → ¬f 90 → False) := fun u0 u1 u2 => p2483666 (fun t => p2486762 t u0 u1 u2)
  have p2486764 : (f 62 → ¬f 90 → False) := fun u0 u1 => p2486763 (fun t => p2483664 t) u0 u1
  have p2486803 : (f 14 → f 22 → ¬f 48 → ¬f 60 → ¬f 63 → ¬f 90 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2486802 u0 u1 u2 u3 (fun t => p2486764 t u5) u4 u5 u6
  have p2486804 : (f 22 → ¬f 48 → ¬f 60 → ¬f 63 → ¬f 90 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2486694 (fun t => p2486803 t u0 u1 u2 u3 u4 u5) u4
  have p2486805 : (¬f 48 → ¬f 60 → ¬f 63 → ¬f 90 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p2486558 (fun t => p2486804 t u0 u1 u2 u3 u4) u3
  have p2486806 : (¬f 60 → ¬f 63 → ¬f 90 → ¬f 124 → False) := fun u0 u1 u2 u3 => p2486805 (fun t => p2486094 t u2) u0 u1 u2 u3
  have p2486807 : (¬f 60 → ¬f 63 → ¬f 90 → False) := fun u0 u1 u2 => p2486806 u0 u1 u2 (fun t => p2478545 u2 t)
  have p2486808 : (¬f 63 → ¬f 90 → False) := fun u0 u1 => p2486807 (fun t => p2483664 t) u0 u1
  have p2486809 : (¬f 90 → False) := fun u0 => p2486808 (fun t => p2483665 t) u0
  have p2486810 : (f 122 → False) := fun u0 => p2486809 (fun t => p2304740 t u0)
  have p2486811 : (¬f 22 → f 90 → False) := fun u0 u1 => p2478430 u0 (fun t => p2483664 t) u1
  have p2486812 : (¬f 22 → False) := fun u0 => p2486809 (fun t => p2486811 u0 t)
  have p2486848 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 56 → ¬f 60 → ¬f 63 → ¬f 74 → f 90 → ¬f 122 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2486847 u0 u1 u2 u3 u4 u5 u7 u8 u9 u10 (fun t => p2478536 u0 u3 u4 u5 u6 u8 t)
  have p2486849 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 56 → ¬f 60 → ¬f 63 → f 90 → ¬f 122 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2486848 u0 u1 u2 u3 u4 u5 u6 (fun t => p2478461 u0 t u7) u7 u8 u9
  have p2486850 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 56 → ¬f 63 → f 90 → ¬f 122 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2486849 u0 u1 u2 u3 u4 (fun t => p2483664 t) u5 u6 u7 u8
  have p2486851 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 56 → ¬f 63 → ¬f 122 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2486809 (fun t => p2486850 u0 u1 u2 u3 u4 u5 t u6 u7)
  have p2486852 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 56 → ¬f 63 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2486851 u0 u1 u2 u3 u4 u5 (fun t => p2486810 t) u6
  have p2486853 : (¬f 14 → f 32 → f 48 → ¬f 56 → ¬f 63 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2486812 (fun t => p2486852 u0 t u1 u2 u3 u4 u5)
  have p2486854 : (¬f 14 → f 48 → ¬f 56 → ¬f 63 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p2483666 (fun t => p2486853 u0 t u1 u2 u3 u4)
  have p2486855 : (¬f 14 → f 48 → ¬f 56 → ¬f 124 → False) := fun u0 u1 u2 u3 => p2486854 u0 u1 u2 (fun t => p2483665 t) u3
  have p2486950 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 60 → ¬f 74 → f 90 → ¬f 122 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2486855 u0 u3 (fun t => p2486949 u0 u1 u2 u3 t u4 u5 u6 u7 u8) u8
  have p2486951 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 60 → f 90 → ¬f 122 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2486950 u0 u1 u2 u3 u4 (fun t => p2478461 u0 t u5) u5 u6 u7
  have p2486952 : (¬f 14 → f 22 → f 32 → f 48 → f 90 → ¬f 122 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2486951 u0 u1 u2 u3 (fun t => p2483664 t) u4 u5 u6
  have p2486953 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 122 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2486809 (fun t => p2486952 u0 u1 u2 u3 t u4 u5)
  have p2486954 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p2486953 u0 u1 u2 u3 (fun t => p2486810 t) u4
  have p2486955 : (¬f 14 → f 32 → f 48 → ¬f 124 → False) := fun u0 u1 u2 u3 => p2486812 (fun t => p2486954 u0 t u1 u2 u3)
  have p2486956 : (¬f 14 → f 48 → ¬f 124 → False) := fun u0 u1 u2 => p2483666 (fun t => p2486955 u0 t u1 u2)
  have p2486957 : (¬f 14 → f 48 → ¬f 56 → ¬f 60 → ¬f 63 → f 90 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2478386 u2 u5 u6 (fun t => p2478536 u0 u1 u2 u3 u4 u5 t)
  have p2486958 : (¬f 14 → f 48 → ¬f 56 → ¬f 60 → ¬f 63 → f 90 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2486957 u0 u1 u2 u3 u4 u5 (fun t => p1724142 t u6)
  have p2486959 : (¬f 14 → f 48 → ¬f 56 → ¬f 60 → ¬f 63 → f 90 → False) := fun u0 u1 u2 u3 u4 u5 => p2486956 u0 u1 (fun t => p2486958 u0 u1 u2 u3 u4 u5 t)
  have p2486960 : (¬f 14 → f 48 → ¬f 56 → ¬f 60 → ¬f 63 → False) := fun u0 u1 u2 u3 u4 => p2486809 (fun t => p2486959 u0 u1 u2 u3 u4 t)
  have p2486961 : (¬f 14 → f 48 → ¬f 56 → ¬f 60 → False) := fun u0 u1 u2 u3 => p2486960 u0 u1 u2 u3 (fun t => p2483665 t)
  have p2486962 : (¬f 14 → f 48 → ¬f 56 → False) := fun u0 u1 u2 => p2486961 u0 u1 u2 (fun t => p2483664 t)
  have p2487031 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 74 → f 90 → ¬f 92 → ¬f 100 → ¬f 122 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2486962 u0 u3 (fun t => p2487030 u0 u1 u2 u3 t u4 u5 u6 u7 u8 u9 u10)
  have p2487032 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 74 → f 90 → ¬f 92 → ¬f 122 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2487031 u0 u1 u2 u3 u4 u5 u6 (fun t => p2478316 u6 t u8 u9) u7 u8 u9
  have p2487033 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 74 → f 90 → ¬f 122 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2487032 u0 u1 u2 u3 u4 u5 (fun t => p2478036 u5 t u8) u6 u7 u8
  have p2487034 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 63 → ¬f 74 → f 90 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2487033 u0 u1 u2 u3 u5 u6 u7 (fun t => p311016 u4 t u8) u8
  have p2487035 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 63 → ¬f 74 → f 90 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2486956 u0 u3 (fun t => p2487034 u0 u1 u2 u3 u4 u5 u6 u7 t)
  have p2487036 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 63 → f 90 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2487035 u0 u1 u2 u3 u4 (fun t => p2478461 u0 t u5) u5 u6
  have p2487037 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 63 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 => p2486809 (fun t => p2487036 u0 u1 u2 u3 u4 t u5)
  have p2487038 : (¬f 14 → f 22 → f 32 → f 48 → ¬f 63 → False) := fun u0 u1 u2 u3 u4 => p2487037 u0 u1 u2 u3 u4 (fun t => p2486810 t)
  have p2487039 : (¬f 14 → f 32 → f 48 → ¬f 63 → False) := fun u0 u1 u2 u3 => p2486812 (fun t => p2487038 u0 t u1 u2 u3)
  have p2487040 : (¬f 14 → f 48 → ¬f 63 → False) := fun u0 u1 u2 => p2483666 (fun t => p2487039 u0 t u1 u2)
  have p2487041 : (¬f 14 → f 48 → False) := fun u0 u1 => p2487040 u0 u1 (fun t => p2483665 t)
  have p2487122 : (f 75 → ¬f 84 → ¬f 89 → f 91 → ¬f 92 → f 93 → ¬f 95 → f 105 → ¬f 123 → ¬f 125 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2487121 u1 u2 u3 u4 u5 u6 u7 (fun t => p2478101 u0 u3 t) u8 u9
  have p2487123 : (f 75 → f 81 → ¬f 84 → ¬f 89 → f 91 → ¬f 92 → f 93 → ¬f 95 → ¬f 122 → ¬f 123 → ¬f 125 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2305171 u1 u4 (fun t => p2487122 u0 u2 u3 u4 u5 u6 u7 t u9 u10) u8 u9 u10
  have p2487124 : (¬f 63 → f 75 → f 81 → ¬f 84 → ¬f 89 → f 91 → ¬f 92 → f 93 → ¬f 122 → ¬f 123 → ¬f 125 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2487123 u1 u2 u3 u4 u5 u6 u7 (fun t => p1955902 u0 u5 u7 t) u8 u9 u10
  have p2487125 : (¬f 63 → f 81 → ¬f 84 → ¬f 89 → f 91 → ¬f 92 → f 93 → ¬f 122 → ¬f 123 → ¬f 125 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2039369 u0 (fun t => p2487124 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u9) u3 u4 u5 u6
  have p2487126 : (¬f 63 → f 81 → ¬f 84 → ¬f 89 → f 91 → ¬f 92 → f 93 → ¬f 122 → ¬f 123 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2487125 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p1955888 u0 u6 t)
  have p2487127 : (¬f 63 → f 81 → ¬f 84 → ¬f 89 → f 90 → f 91 → f 93 → ¬f 122 → ¬f 123 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2487126 u0 u1 u2 u3 u5 (fun t => p2478037 u4 u5 t) u6 u7 u8
  have p2487128 : (¬f 63 → f 81 → ¬f 84 → f 90 → f 91 → f 93 → ¬f 122 → ¬f 123 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2487127 u0 u1 u2 (fun t => p5785 t u3 u4) u3 u4 u5 u6 u7
  have p2487129 : (¬f 63 → f 81 → ¬f 84 → f 90 → f 91 → f 93 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2487128 u0 u1 u2 u3 u4 u5 u6 (fun t => p1955889 u0 u4 t)
  have p2487130 : (¬f 63 → f 81 → ¬f 84 → f 90 → f 91 → f 93 → False) := fun u0 u1 u2 u3 u4 u5 => p2487129 u0 u1 u2 u3 u4 u5 (fun t => p2486810 t)
  have p2487131 : (f 81 → ¬f 84 → f 90 → f 91 → f 93 → False) := fun u0 u1 u2 u3 u4 => p2487130 (fun t => p2483665 t) u0 u1 u2 u3 u4
  have p2487132 : (f 81 → ¬f 84 → f 91 → f 93 → False) := fun u0 u1 u2 u3 => p2486809 (fun t => p2487131 u0 u1 t u2 u3)
  have p2487350 : (f 22 → f 32 → f 48 → ¬f 60 → ¬f 63 → f 90 → ¬f 122 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2487041 (fun t => p2487349 t u0 u1 u2 u3 u4 u5 u6 u7) u2
  have p2487351 : (f 22 → f 32 → f 48 → ¬f 60 → f 90 → ¬f 122 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2487350 u0 u1 u2 u3 (fun t => p2483665 t) u4 u5 u6
  have p2487352 : (f 22 → f 32 → f 48 → ¬f 60 → f 90 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2487351 u0 u1 u2 u3 u4 (fun t => p2486810 t) u5
  have p2487353 : (f 22 → f 32 → f 48 → ¬f 60 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p2486809 (fun t => p2487352 u0 u1 u2 u3 t u4)
  have p2487354 : (f 22 → f 48 → ¬f 60 → ¬f 124 → False) := fun u0 u1 u2 u3 => p2483666 (fun t => p2487353 u0 t u1 u2 u3)
  have p2487355 : (f 48 → ¬f 60 → ¬f 124 → False) := fun u0 u1 u2 => p2486812 (fun t => p2487354 t u0 u1 u2)
  have p2487356 : (f 48 → ¬f 124 → False) := fun u0 u1 => p2487355 u0 (fun t => p2483664 t) u1
  have p2487358 : (f 48 → ¬f 56 → f 90 → ¬f 120 → False) := fun u0 u1 u2 u3 => p2478404 u0 u1 (fun t => p2487357 u1 t u2 u3) u2 u3
  have p2487359 : (f 48 → ¬f 56 → ¬f 120 → False) := fun u0 u1 u2 => p2486809 (fun t => p2487358 u0 u1 t u2)
  have p2487360 : (¬f 66 → ¬f 73 → ¬f 82 → f 90 → ¬f 100 → ¬f 116 → False) := fun u0 u1 u2 u3 u4 u5 => p2478501 u0 u2 u3 u4 (fun t => p2305422 u0 u1 t) u5
  have p2487443 : (f 22 → f 32 → f 48 → ¬f 60 → ¬f 63 → f 90 → ¬f 91 → ¬f 120 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2487359 u2 (fun t => p2487442 u0 u1 u2 t u3 u4 u5 u6 u8 u9) u7
  have p2487444 : (f 22 → f 32 → f 48 → ¬f 60 → ¬f 63 → f 90 → ¬f 91 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2487443 u0 u1 u2 u3 u4 u5 u6 (fun t => p1724142 t u8) u7 u8
  have p2487445 : (f 22 → f 32 → f 48 → ¬f 60 → ¬f 63 → f 90 → ¬f 91 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2487356 u2 (fun t => p2487444 u0 u1 u2 u3 u4 u5 u6 u7 t)
  have p2487446 : (f 22 → f 32 → f 48 → ¬f 60 → f 90 → ¬f 91 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2487445 u0 u1 u2 u3 (fun t => p2483665 t) u4 u5 u6
  have p2487447 : (f 22 → f 48 → ¬f 60 → f 90 → ¬f 91 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 => p2483666 (fun t => p2487446 u0 t u1 u2 u3 u4 u5)
  have p2487448 : (f 48 → ¬f 60 → f 90 → ¬f 91 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 => p2486812 (fun t => p2487447 t u0 u1 u2 u3 u4)
  have p2487449 : (f 48 → ¬f 60 → ¬f 91 → ¬f 122 → False) := fun u0 u1 u2 u3 => p2486809 (fun t => p2487448 u0 u1 t u2 u3)
  have p2487450 : (f 48 → ¬f 60 → ¬f 91 → False) := fun u0 u1 u2 => p2487449 u0 u1 u2 (fun t => p2486810 t)
  have p2487451 : (f 48 → ¬f 91 → False) := fun u0 u1 => p2487450 u0 (fun t => p2483664 t) u1
  have p2487452 : (¬f 66 → ¬f 73 → ¬f 82 → f 84 → f 90 → ¬f 100 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2487360 u0 u1 u2 u4 u5 (fun t => p2304742 u3 t u6)
  have p2487453 : (¬f 66 → ¬f 73 → f 84 → f 90 → ¬f 100 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2487452 u0 u1 (fun t => p2304741 t u2 u3) u2 u3 u4 u5
  have p2487454 : (¬f 66 → f 84 → f 90 → ¬f 100 → f 124 → False) := fun u0 u1 u2 u3 u4 => p2487453 u0 (fun t => p2478341 t u1 u2) u1 u2 u3 u4
  have p2487455 : (¬f 66 → f 84 → f 90 → ¬f 92 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2487454 u0 u1 u2 (fun t => p2478316 u3 t u4 u5) u5
  have p2487456 : (¬f 63 → ¬f 66 → f 84 → f 90 → ¬f 92 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2487455 u1 u2 u3 u4 (fun t => p311016 u0 t u5) u5
  have p2487457 : (¬f 63 → ¬f 66 → f 84 → f 90 → f 124 → False) := fun u0 u1 u2 u3 u4 => p2487456 u0 u1 u2 u3 (fun t => p2478036 u3 t u4) u4
  have p2487458 : (f 48 → ¬f 63 → ¬f 66 → f 84 → f 90 → False) := fun u0 u1 u2 u3 u4 => p2487356 u0 (fun t => p2487457 u1 u2 u3 u4 t)
  have p2487459 : (f 48 → ¬f 63 → f 84 → f 90 → f 91 → False) := fun u0 u1 u2 u3 u4 => p2487458 u0 u1 (fun t => p2478313 t u3 u4) u2 u3
  have p2487460 : (f 48 → ¬f 63 → f 84 → f 90 → False) := fun u0 u1 u2 u3 => p2487451 u0 (fun t => p2487459 u0 u1 u2 u3 t)
  have p2487461 : (f 48 → ¬f 63 → f 84 → False) := fun u0 u1 u2 => p2486809 (fun t => p2487460 u0 u1 u2 t)
  have p2487462 : (f 48 → f 84 → False) := fun u0 u1 => p2487461 u0 (fun t => p2483665 t) u1
  have p2487463 : (¬f 60 → ¬f 66 → ¬f 73 → ¬f 84 → f 90 → f 91 → f 93 → ¬f 122 → ¬f 123 → ¬f 125 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p1007347 u0 u1 u2 (fun t => p2487132 t u3 u5 u6) u4 u5 u7 u8 u9
  have p2487464 : (¬f 60 → ¬f 63 → ¬f 66 → ¬f 73 → ¬f 84 → f 90 → f 91 → f 93 → ¬f 122 → ¬f 123 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2487463 u0 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p1955888 u1 u7 t)
  have p2487465 : (¬f 60 → ¬f 63 → ¬f 73 → ¬f 84 → f 90 → f 91 → f 93 → ¬f 122 → ¬f 123 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2487464 u0 u1 (fun t => p2478313 t u4 u5) u2 u3 u4 u5 u6 u7 u8
  have p2487466 : (¬f 60 → ¬f 63 → ¬f 84 → f 90 → f 91 → f 93 → ¬f 122 → ¬f 123 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2487465 u0 u1 (fun t => p2478301 t u2 u3 u4 u7) u2 u3 u4 u5 u6 u7
  have p2487467 : (f 48 → ¬f 60 → ¬f 63 → f 90 → f 91 → f 93 → ¬f 122 → ¬f 123 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2487466 u1 u2 (fun t => p2487462 u0 t) u3 u4 u5 u6 u7
  have p2487468 : (f 48 → ¬f 60 → ¬f 63 → f 90 → f 93 → ¬f 122 → ¬f 123 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2487451 u0 (fun t => p2487467 u0 u1 u2 u3 t u4 u5 u6)
  have p2487469 : (f 48 → ¬f 60 → ¬f 63 → f 90 → f 93 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2487468 u0 u1 u2 u3 u4 u5 (fun t => p311016 u2 t u6)
  have p2487470 : (f 48 → ¬f 60 → ¬f 63 → f 90 → f 93 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 u5 => p2487356 u0 (fun t => p2487469 u0 u1 u2 u3 u4 u5 t)
  have p2487471 : (f 48 → ¬f 63 → f 90 → f 93 → ¬f 122 → False) := fun u0 u1 u2 u3 u4 => p2487470 u0 (fun t => p2483664 t) u1 u2 u3 u4
  have p2487472 : (f 48 → ¬f 63 → f 93 → ¬f 122 → False) := fun u0 u1 u2 u3 => p2486809 (fun t => p2487471 u0 u1 t u2 u3)
  have p2487473 : (f 48 → ¬f 63 → f 93 → False) := fun u0 u1 u2 => p2487472 u0 u1 u2 (fun t => p2486810 t)
  have p2487474 : (f 48 → f 93 → False) := fun u0 u1 => p2487473 u0 (fun t => p2483665 t) u1
  have p2487487 : (f 22 → f 32 → f 48 → ¬f 66 → ¬f 73 → ¬f 89 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 120 → ¬f 122 → ¬f 123 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2487359 u2 (fun t => p2487486 u0 u1 u2 t u3 u4 u5 u6 u7 u8 u9 u10 u11 u13 u14 u15 u16) u12
  have p2487488 : (f 22 → f 32 → f 48 → ¬f 66 → ¬f 73 → ¬f 89 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 122 → ¬f 123 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2487487 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p1724142 t u14) u12 u13 u14 u15
  have p2487489 : (f 22 → f 32 → f 48 → ¬f 66 → ¬f 73 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 122 → ¬f 123 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2487488 u0 u1 u2 u3 u4 (fun t => p5785 t u5 u6) u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p2487490 : (f 22 → f 32 → f 48 → ¬f 73 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 107 → ¬f 122 → ¬f 123 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2487489 u0 u1 u2 (fun t => p2478313 t u4 u5) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p2487491 : (f 22 → f 32 → f 48 → ¬f 73 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 100 → ¬f 122 → ¬f 123 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2487490 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p2478315 u5 u8 t u11) u9 u10 u11 u12
  have p2487492 : (f 22 → f 32 → f 48 → ¬f 73 → f 90 → f 91 → ¬f 92 → ¬f 93 → ¬f 122 → ¬f 123 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2487491 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p2478316 u6 t u9 u10) u8 u9 u10 u11
  have p2487493 : (f 22 → f 32 → f 48 → ¬f 73 → f 90 → f 91 → ¬f 93 → ¬f 122 → ¬f 123 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2487492 u0 u1 u2 u3 u4 u5 (fun t => p2478036 u4 t u9) u6 u7 u8 u9 u10
  have p2487494 : (f 22 → f 32 → f 48 → ¬f 84 → f 90 → f 91 → ¬f 93 → ¬f 122 → ¬f 123 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2487493 u0 u1 u2 (fun t => p2478301 t u3 u4 u5 u8) u4 u5 u6 u7 u8 u9 u10
  have p2487495 : (f 22 → f 32 → f 48 → f 90 → f 91 → ¬f 93 → ¬f 122 → ¬f 123 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2487494 u0 u1 u2 (fun t => p2487462 u2 t) u3 u4 u5 u6 u7 u8 u9
  have p2487496 : (f 22 → f 32 → f 48 → f 90 → ¬f 93 → ¬f 122 → ¬f 123 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2487451 u2 (fun t => p2487495 u0 u1 u2 u3 t u4 u5 u6 u7 u8)
  have p2487497 : (f 22 → f 32 → f 48 → ¬f 63 → f 90 → ¬f 93 → ¬f 122 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2487496 u0 u1 u2 u4 u5 u6 (fun t => p311016 u3 t u7) u7 u8
  have p2487498 : (f 22 → f 32 → f 48 → ¬f 63 → f 90 → ¬f 93 → ¬f 122 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2487356 u2 (fun t => p2487497 u0 u1 u2 u3 u4 u5 u6 t u7)
  have p2487499 : (f 22 → f 32 → f 48 → ¬f 63 → f 90 → ¬f 122 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2487498 u0 u1 u2 u3 u4 (fun t => p2487474 u2 t) u5 u6
  have p2487500 : (f 22 → f 32 → f 48 → ¬f 63 → f 90 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p2487499 u0 u1 u2 u3 u4 (fun t => p2486810 t) u5
  have p2487501 : (f 22 → f 32 → f 48 → ¬f 63 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 => p2486809 (fun t => p2487500 u0 u1 u2 u3 t u4)
  have p2487502 : (f 32 → f 48 → ¬f 63 → ¬f 126 → False) := fun u0 u1 u2 u3 => p2486812 (fun t => p2487501 t u0 u1 u2 u3)
  have p2487503 : (f 32 → f 48 → ¬f 126 → False) := fun u0 u1 u2 => p2487502 u0 u1 (fun t => p2483665 t) u2
  have p2487504 : (f 48 → ¬f 126 → False) := fun u0 u1 => p2483666 (fun t => p2487503 t u0 u1)
  have p2487505 : (¬f 63 → ¬f 89 → f 109 → ¬f 113 → ¬f 117 → ¬f 120 → ¬f 122 → ¬f 123 → ¬f 125 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2478455 u0 (fun t => p1307667 u1 u2 t u3 u6 u7) u4 u5 u7 u8 u9
  have p2487506 : (¬f 63 → ¬f 89 → f 109 → ¬f 113 → ¬f 120 → ¬f 122 → ¬f 123 → ¬f 125 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2487505 u0 u1 u2 u3 (fun t => p4363 u2 t) u4 u5 u6 u7 u8
  have p2487507 : (¬f 63 → ¬f 73 → ¬f 89 → f 105 → ¬f 107 → ¬f 113 → ¬f 120 → ¬f 122 → ¬f 123 → ¬f 125 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2478061 u1 u3 u4 (fun t => p2487506 u0 u2 t u5 u6 u7 u8 u9 u10)
  have p2487508 : (¬f 63 → ¬f 73 → ¬f 89 → ¬f 107 → ¬f 113 → ¬f 120 → ¬f 122 → ¬f 123 → f 124 → ¬f 125 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2305115 u0 u2 (fun t => p2487507 u0 u1 u2 t u3 u4 u5 u6 u7 u9 u10) u4 u8 u9
  have p2487509 : (¬f 63 → ¬f 73 → ¬f 89 → ¬f 107 → ¬f 113 → ¬f 120 → ¬f 122 → ¬f 123 → f 124 → ¬f 125 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2487508 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p1955895 u0 u8 u10 t)
  have p2487510 : (¬f 63 → ¬f 73 → ¬f 89 → ¬f 107 → ¬f 113 → ¬f 120 → ¬f 122 → ¬f 123 → f 124 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2487509 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p2305139 t u9) u9
  have p2487511 : (f 48 → ¬f 63 → ¬f 73 → ¬f 89 → ¬f 107 → ¬f 113 → ¬f 120 → ¬f 122 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2487504 u0 (fun t => p2487510 u1 u2 u3 u4 u5 u6 u7 u8 u9 t)
  have p2487512 : (f 48 → ¬f 63 → ¬f 66 → ¬f 73 → ¬f 89 → ¬f 107 → ¬f 120 → ¬f 122 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2487511 u0 u1 u3 u4 u5 (fun t => p2305422 u2 u3 t) u6 u7 u8 u9
  have p2487513 : (f 48 → ¬f 63 → ¬f 66 → ¬f 84 → ¬f 89 → f 90 → f 91 → ¬f 107 → ¬f 120 → ¬f 122 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2487512 u0 u1 u2 (fun t => p2478301 t u3 u5 u6 u10) u4 u7 u8 u9 u10 u11
  have p2487514 : (f 48 → ¬f 63 → ¬f 66 → ¬f 89 → f 90 → f 91 → ¬f 107 → ¬f 120 → ¬f 122 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2487513 u0 u1 u2 (fun t => p2487462 u0 t) u3 u4 u5 u6 u7 u8 u9 u10
  have p2487515 : (f 48 → ¬f 63 → ¬f 66 → ¬f 89 → f 90 → f 91 → ¬f 100 → ¬f 120 → ¬f 122 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2487514 u0 u1 u2 u3 u4 u5 (fun t => p2478315 u5 u6 t u10) u7 u8 u9 u10
  have p2487516 : (f 48 → ¬f 63 → ¬f 89 → f 90 → f 91 → ¬f 100 → ¬f 120 → ¬f 122 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2487515 u0 u1 (fun t => p2478313 t u3 u4) u2 u3 u4 u5 u6 u7 u8 u9
  have p2487517 : (f 48 → ¬f 63 → f 90 → f 91 → ¬f 100 → ¬f 120 → ¬f 122 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2487516 u0 u1 (fun t => p5785 t u2 u3) u2 u3 u4 u5 u6 u7 u8
  have p2487518 : (f 48 → ¬f 63 → f 90 → ¬f 100 → ¬f 120 → ¬f 122 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2487451 u0 (fun t => p2487517 u0 u1 u2 t u3 u4 u5 u6 u7)
  have p2487519 : (f 48 → ¬f 63 → f 90 → ¬f 92 → ¬f 120 → ¬f 122 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2487518 u0 u1 u2 (fun t => p2478316 u3 t u6 u7) u4 u5 u6 u7
  have p2487520 : (f 48 → ¬f 63 → f 90 → ¬f 120 → ¬f 122 → ¬f 123 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2487519 u0 u1 u2 (fun t => p2478036 u2 t u6) u3 u4 u5 u6
  have p2487521 : (f 48 → ¬f 63 → f 90 → ¬f 120 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2487520 u0 u1 u2 u3 u4 (fun t => p311016 u1 t u5) u5
  have p2487522 : (f 48 → ¬f 63 → f 90 → ¬f 122 → f 124 → False) := fun u0 u1 u2 u3 u4 => p2487521 u0 u1 u2 (fun t => p1724142 t u4) u3 u4
  have p2487523 : (f 48 → ¬f 63 → f 90 → ¬f 122 → False) := fun u0 u1 u2 u3 => p2487356 u0 (fun t => p2487522 u0 u1 u2 u3 t)
  have p2487524 : (f 48 → f 90 → ¬f 122 → False) := fun u0 u1 u2 => p2487523 u0 (fun t => p2483665 t) u1 u2
  have p2487525 : (f 48 → f 90 → False) := fun u0 u1 => p2487524 u0 u1 (fun t => p2486810 t)
  have p2487526 : (f 48 → False) := fun u0 => p2486809 (fun t => p2487525 u0 t)
  have p2487527 : (¬f 48 → f 124 → False) := fun u0 u1 => p2486809 (fun t => p2478472 u0 t u1)
  have p2487528 : (f 124 → False) := fun u0 => p2487527 (fun t => p2487526 t) u0
  have p2487530 : (f 3 → False) := fun u0 => p2487529 u0 (fun t => p2487528 t)
  have p2487532 : (f 33 → False) := fun u0 => p2487531 u0 (fun t => p2487528 t)
  have p2488223 : (f 22 → f 32 → ¬f 33 → ¬f 60 → ¬f 91 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2488222 (fun t => p2487530 t) u0 u1 u2 u3 u4 u5
  have p2488224 : (f 22 → f 32 → ¬f 60 → ¬f 91 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p2488223 u0 u1 (fun t => p2487532 t) u2 u3 u4
  have p2488225 : (f 22 → f 32 → ¬f 60 → ¬f 91 → False) := fun u0 u1 u2 u3 => p2488224 u0 u1 u2 u3 (fun t => p2487528 t)
  have p2488226 : (f 22 → f 32 → ¬f 91 → False) := fun u0 u1 u2 => p2488225 u0 u1 (fun t => p2483664 t) u2
  have p2488227 : (f 32 → ¬f 91 → False) := fun u0 u1 => p2486812 (fun t => p2488226 t u0 u1)
  have p2488228 : (¬f 91 → False) := fun u0 => p2483666 (fun t => p2488227 t u0)
  have p2488229 : (f 91 → f 92 → False) := fun u0 u1 => p2486809 (fun t => p2478037 t u0 u1)
  have p2488230 : (f 92 → False) := fun u0 => p2488228 (fun t => p2488229 t u0)
  have p2488231 : (f 89 → f 91 → False) := fun u0 u1 => p2486809 (fun t => p5785 u0 t u1)
  have p2488232 : (f 89 → False) := fun u0 => p2488228 (fun t => p2488231 u0 t)
  have p2488236 : (f 66 → f 91 → False) := fun u0 u1 => p2486809 (fun t => p2478313 u0 t u1)
  have p2488237 : (f 66 → False) := fun u0 => p2488228 (fun t => p2488236 u0 t)
  have p2488238 : (f 91 → f 123 → False) := fun u0 u1 => p1955889 (fun t => p2483665 t) u0 u1
  have p2488239 : (f 123 → False) := fun u0 => p2488228 (fun t => p2488238 t u0)
  have p2488240 : (¬f 60 → ¬f 92 → ¬f 94 → ¬f 124 → False) := fun u0 u1 u2 u3 => p2486809 (fun t => p2478605 u0 t u1 u2 u3)
  have p2488241 : (¬f 60 → ¬f 92 → ¬f 94 → False) := fun u0 u1 u2 => p2488240 u0 u1 u2 (fun t => p2487528 t)
  have p2488242 : (¬f 92 → ¬f 94 → False) := fun u0 u1 => p2488241 (fun t => p2483664 t) u0 u1
  have p2488243 : (¬f 94 → False) := fun u0 => p2488242 (fun t => p2488230 t) u0
  have p2488245 : (¬f 60 → ¬f 74 → ¬f 84 → f 90 → f 91 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2465526 u0 u1 u2 u3 u4 (fun t => p2486810 t) u5
  have p2488246 : (¬f 60 → ¬f 74 → ¬f 84 → f 90 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 => p2488228 (fun t => p2488245 u0 u1 u2 u3 t u4)
  have p2488247 : (¬f 60 → ¬f 74 → ¬f 84 → ¬f 124 → False) := fun u0 u1 u2 u3 => p2486809 (fun t => p2488246 u0 u1 u2 t u3)
  have p2488248 : (¬f 74 → ¬f 84 → ¬f 124 → False) := fun u0 u1 u2 => p2488247 (fun t => p2483664 t) u0 u1 u2
  have p2488249 : (¬f 74 → ¬f 84 → False) := fun u0 u1 => p2488248 u0 u1 (fun t => p2487528 t)
  have p2488250 : (¬f 74 → False) := fun u0 => p2488249 u0 (fun t => p2488244 t)
  have p2488251 : (f 73 → ¬f 84 → f 90 → f 91 → False) := fun u0 u1 u2 u3 => p2478301 u0 u1 u2 u3 (fun t => p2488239 t)
  have p2488252 : (f 73 → ¬f 84 → f 91 → False) := fun u0 u1 u2 => p2486809 (fun t => p2488251 u0 u1 t u2)
  have p2488253 : (f 73 → ¬f 84 → False) := fun u0 u1 => p2488228 (fun t => p2488252 u0 u1 t)
  have p2488254 : (f 73 → False) := fun u0 => p2488253 u0 (fun t => p2488244 t)
  have p2488255 : (¬f 14 → f 74 → False) := fun u0 u1 => p2486809 (fun t => p2478461 u0 u1 t)
  have p2488256 : (¬f 14 → False) := fun u0 => p2488250 (fun t => p2488255 u0 t)
  have p2488257 : (¬f 60 → f 74 → ¬f 81 → f 90 → False) := fun u0 u1 u2 u3 => p2478207 u0 u1 u2 u3 (fun t => p2487528 t)
  have p2488258 : (¬f 60 → f 74 → ¬f 81 → False) := fun u0 u1 u2 => p2486809 (fun t => p2488257 u0 u1 u2 t)
  have p2488259 : (f 74 → ¬f 81 → False) := fun u0 u1 => p2488258 (fun t => p2483664 t) u0 u1
  have p2488260 : (¬f 81 → False) := fun u0 => p2488250 (fun t => p2488259 t u0)
  have p2488262 : (f 74 → f 82 → False) := fun u0 u1 => p2488243 (fun t => p2488261 u0 u1 t)
  have p2488263 : (f 82 → False) := fun u0 => p2488250 (fun t => p2488262 t u0)
  have p2488264 : (¬f 73 → f 113 → False) := fun u0 u1 => p2305422 (fun t => p2488237 t) u0 u1
  have p2488265 : (f 113 → False) := fun u0 => p2488264 (fun t => p2488254 t) u0
  have p2488266 : (f 81 → ¬f 84 → f 93 → False) := fun u0 u1 u2 => p2488228 (fun t => p2487132 u0 u1 t u2)
  have p2488267 : (f 81 → f 93 → False) := fun u0 u1 => p2488266 u0 (fun t => p2488244 t) u1
  have p2488268 : (f 93 → False) := fun u0 => p2488260 (fun t => p2488267 t u0)
  have p2488269 : (f 14 → f 22 → ¬f 93 → ¬f 126 → False) := fun u0 u1 u2 u3 => p2488243 (fun t => p2478463 u0 u1 u2 t u3)
  have p2488270 : (f 14 → ¬f 93 → ¬f 126 → False) := fun u0 u1 u2 => p2486812 (fun t => p2488269 u0 t u1 u2)
  have p2488271 : (¬f 93 → ¬f 126 → False) := fun u0 u1 => p2488256 (fun t => p2488270 t u0 u1)
  have p2488272 : (¬f 126 → False) := fun u0 => p2488271 (fun t => p2488268 t) u0
  have p2488273 : (f 125 → False) := fun u0 => p2488272 (fun t => p2305139 u0 t)
  have p2488274 : (f 120 → f 126 → False) := fun u0 u1 => p1862849 (fun t => p2487526 t) u0 u1
  have p2488275 : (f 120 → False) := fun u0 => p2488272 (fun t => p2488274 u0 t)
  have p2488276 : (¬f 48 → f 126 → f 128 → False) := fun u0 u1 u2 => p1936020 u0 (fun t => p2483665 t) u1 u2
  have p2488277 : (f 126 → f 128 → False) := fun u0 u1 => p2488276 (fun t => p2487526 t) u0 u1
  have p2488278 : (f 128 → False) := fun u0 => p2488272 (fun t => p2488277 t u0)
  have p2488279 : (¬f 48 → ¬f 63 → ¬f 82 → ¬f 116 → ¬f 120 → ¬f 122 → ¬f 123 → f 126 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2455115 u0 u1 u2 (fun t => p2488232 t) u3 u4 u5 u6 u7 u8
  have p2488280 : (¬f 48 → ¬f 63 → ¬f 82 → ¬f 116 → ¬f 120 → ¬f 122 → ¬f 123 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2488279 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p2488278 t)
  have p2488281 : (¬f 63 → ¬f 82 → ¬f 116 → ¬f 120 → ¬f 122 → ¬f 123 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2488280 (fun t => p2487526 t) u0 u1 u2 u3 u4 u5 u6
  have p2488282 : (¬f 63 → ¬f 82 → ¬f 116 → ¬f 120 → ¬f 123 → f 126 → False) := fun u0 u1 u2 u3 u4 u5 => p2488281 u0 u1 u2 u3 (fun t => p2486810 t) u4 u5
  have p2488283 : (¬f 82 → ¬f 116 → ¬f 120 → ¬f 123 → f 126 → False) := fun u0 u1 u2 u3 u4 => p2488282 (fun t => p2483665 t) u0 u1 u2 u3 u4
  have p2488284 : (¬f 116 → ¬f 120 → ¬f 123 → f 126 → False) := fun u0 u1 u2 u3 => p2488283 (fun t => p2488263 t) u0 u1 u2 u3
  have p2488285 : (¬f 116 → ¬f 123 → f 126 → False) := fun u0 u1 u2 => p2488284 u0 (fun t => p2488275 t) u1 u2
  have p2488286 : (¬f 116 → f 126 → False) := fun u0 u1 => p2488285 u0 (fun t => p2488239 t) u1
  have p2488287 : (¬f 116 → False) := fun u0 => p2488272 (fun t => p2488286 u0 t)
  have p2488288 : (¬f 89 → ¬f 105 → ¬f 113 → ¬f 122 → ¬f 125 → False) := fun u0 u1 u2 u3 u4 => p4469 u0 u1 u2 u3 (fun t => p2488239 t) u4
  have p2488289 : (¬f 89 → ¬f 105 → ¬f 113 → ¬f 125 → False) := fun u0 u1 u2 u3 => p2488288 u0 u1 u2 (fun t => p2486810 t) u3
  have p2488290 : (¬f 105 → ¬f 113 → ¬f 125 → False) := fun u0 u1 u2 => p2488289 (fun t => p2488232 t) u0 u1 u2
  have p2488291 : (¬f 105 → ¬f 125 → False) := fun u0 u1 => p2488290 u0 (fun t => p2488265 t) u1
  have p2488292 : (¬f 105 → False) := fun u0 => p2488291 u0 (fun t => p2488273 t)
  have p2488293 : (¬f 63 → f 109 → ¬f 120 → ¬f 123 → ¬f 125 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 u5 => p2442044 (fun t => p2487526 t) u0 u1 u2 u3 u4 u5
  have p2488294 : (¬f 63 → f 109 → ¬f 120 → ¬f 125 → ¬f 128 → False) := fun u0 u1 u2 u3 u4 => p2488293 u0 u1 u2 (fun t => p2488239 t) u3 u4
  have p2488295 : (¬f 63 → f 109 → ¬f 125 → ¬f 128 → False) := fun u0 u1 u2 u3 => p2488294 u0 u1 (fun t => p2488275 t) u2 u3
  have p2488296 : (¬f 63 → f 109 → ¬f 128 → False) := fun u0 u1 u2 => p2488295 u0 u1 (fun t => p2488273 t) u2
  have p2488297 : (f 109 → ¬f 128 → False) := fun u0 u1 => p2488296 (fun t => p2483665 t) u0 u1
  have p2488298 : (f 109 → False) := fun u0 => p2488297 u0 (fun t => p2488278 t)
  have p2488299 : (¬f 84 → ¬f 100 → f 116 → ¬f 124 → False) := fun u0 u1 u2 u3 => p2478041 u0 u1 u2 (fun t => p2488275 t) u3
  have p2488300 : (¬f 84 → ¬f 100 → f 116 → False) := fun u0 u1 u2 => p2488299 u0 u1 u2 (fun t => p2487528 t)
  have p2488301 : (¬f 100 → f 116 → False) := fun u0 u1 => p2488300 (fun t => p2488244 t) u0 u1
  have p2488302 : (¬f 100 → False) := fun u0 => p2488287 (fun t => p2488301 u0 t)
  have p2488303 : (f 105 → ¬f 107 → ¬f 109 → False) := fun u0 u1 u2 => p2478061 (fun t => p2488254 t) u0 u1 u2
  have p2488304 : (¬f 107 → ¬f 109 → False) := fun u0 u1 => p2488292 (fun t => p2488303 t u0 u1)
  have p2488305 : (¬f 107 → False) := fun u0 => p2488304 u0 (fun t => p2488298 t)
  have p2488306 : (¬f 48 → f 90 → f 91 → f 100 → f 107 → False) := fun u0 u1 u2 u3 u4 => p2483666 (fun t => p2478410 t u0 u1 u2 u3 u4)
  have p2488307 : (¬f 48 → f 90 → f 100 → f 107 → False) := fun u0 u1 u2 u3 => p2488228 (fun t => p2488306 u0 u1 t u2 u3)
  have p2488308 : (f 90 → f 100 → f 107 → False) := fun u0 u1 u2 => p2488307 (fun t => p2487526 t) u0 u1 u2
  have p2488309 : (f 100 → f 107 → False) := fun u0 u1 => p2486809 (fun t => p2488308 t u0 u1)
  have p2488310 : (f 107 → False) := fun u0 => p2488302 (fun t => p2488309 t u0)
  have p2488311 : (False) := p2488305 (fun t => p2488310 t)
  exact p2488311
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
