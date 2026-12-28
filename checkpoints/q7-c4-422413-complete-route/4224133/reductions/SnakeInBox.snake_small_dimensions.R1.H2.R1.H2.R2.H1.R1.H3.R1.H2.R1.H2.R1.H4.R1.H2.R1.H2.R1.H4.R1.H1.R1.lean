import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,17,33,62] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 16 → f 23 → ¬f 55 → ¬f 57 → ¬f 61 → f 76 → ¬f 78 → ¬f 79 → ¬f 91 → ¬f 95 → f 96 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 113 → ¬f 115 → f 120 → ¬f 123 → f 124 → ¬f 125 → ¬f 126 → False) ∧ (¬f 7 → f 15 → ¬f 16 → ¬f 23 → ¬f 40 → ¬f 43 → f 53 → ¬f 55 → f 56 → ¬f 61 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 85 → ¬f 95 → f 97 → ¬f 99 → f 112 → ¬f 119 → ¬f 120 → False) ∧ (¬f 7 → ¬f 16 → f 23 → ¬f 40 → f 53 → ¬f 57 → ¬f 72 → ¬f 79 → ¬f 91 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 117 → ¬f 120 → ¬f 124 → ¬f 126 → False) ∧ (¬f 7 → f 15 → ¬f 23 → ¬f 40 → ¬f 67 → ¬f 69 → ¬f 72 → ¬f 73 → ¬f 79 → f 97 → ¬f 99 → ¬f 100 → ¬f 102 → f 104 → ¬f 112 → ¬f 113 → ¬f 117 → False) ∧ (¬f 16 → f 23 → ¬f 39 → ¬f 43 → ¬f 61 → ¬f 67 → ¬f 69 → ¬f 73 → f 79 → ¬f 95 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 113 → False) ∧ (¬f 7 → ¬f 16 → ¬f 55 → ¬f 59 → ¬f 61 → ¬f 72 → ¬f 79 → ¬f 91 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 115 → ¬f 126 → False) ∧ (¬f 16 → f 23 → ¬f 40 → ¬f 55 → ¬f 59 → ¬f 61 → ¬f 78 → ¬f 79 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 126 → False) ∧ (f 23 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 79 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 105 → ¬f 106 → ¬f 113 → False) ∧ (f 15 → ¬f 23 → ¬f 40 → f 61 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → ¬f 99 → ¬f 101 → ¬f 105 → ¬f 112 → False) ∧ (¬f 53 → ¬f 117 → False)
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,17,33,62] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (f 23 → ¬f 57 → f 76 → ¬f 91 → ¬f 95 → f 96 → ¬f 97 → f 103 → ¬f 112 → ¬f 125 → ¬f 126 → False) ∧ (f 23 → ¬f 39 → f 43 → ¬f 61 → ¬f 67 → ¬f 69 → f 79 → f 97 → ¬f 99 → ¬f 101 → f 103 → False) ∧ (f 15 → ¬f 16 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → f 115 → ¬f 120 → f 124 → False) ∧ (¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 115 → ¬f 120 → f 124 → False) ∧ (f 16 → ¬f 72 → ¬f 79 → ¬f 95 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → False) ∧ (¬f 57 → f 76 → ¬f 95 → f 96 → ¬f 97 → f 112 → ¬f 125 → ¬f 128 → False) ∧ (f 76 → ¬f 78 → f 79 → ¬f 95 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → False) ∧ (f 8 → f 15 → ¬f 28 → f 32 → ¬f 55 → f 56 → ¬f 59 → ¬f 61 → False) ∧ (¬f 16 → ¬f 24 → ¬f 30 → f 32 → ¬f 55 → ¬f 59 → ¬f 61 → False) ∧ (f 16 → ¬f 67 → ¬f 69 → ¬f 72 → ¬f 73 → ¬f 79 → ¬f 96 → False) ∧ (¬f 23 → f 76 → f 78 → ¬f 80 → f 96 → f 103 → f 112 → False) ∧ (f 6 → f 13 → ¬f 20 → ¬f 22 → ¬f 26 → f 30 → ¬f 62 → False) ∧ (f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 126 → False) ∧ (¬f 67 → ¬f 85 → f 97 → ¬f 101 → ¬f 103 → ¬f 105 → False) ∧ (f 61 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 117 → ¬f 126 → False) ∧ (¬f 79 → ¬f 97 → f 107 → ¬f 109 → f 115 → f 124 → False) ∧ (¬f 32 → ¬f 69 → ¬f 73 → f 91 → f 103 → ¬f 107 → False) ∧ (¬f 24 → ¬f 40 → ¬f 52 → ¬f 55 → f 56 → ¬f 184 → False) ∧ (f 7 → False)
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,17,33,62] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 24 → ¬f 40 → f 53 → f 56 → f 62 → ¬f 184 → False) ∧ (¬f 7 → f 15 → ¬f 16 → f 27 → f 43 → ¬f 143 → False) ∧ (¬f 6 → ¬f 7 → f 8 → ¬f 16 → ¬f 24 → ¬f 136 → False) ∧ (¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 119 → False) ∧ (f 40 → ¬f 72 → ¬f 103 → ¬f 112 → ¬f 120 → False) ∧ (¬f 79 → ¬f 97 → ¬f 103 → f 109 → ¬f 112 → False) ∧ (¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → f 117 → False) ∧ (¬f 23 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → False) ∧ (¬f 27 → ¬f 57 → f 97 → ¬f 105 → ¬f 113 → False) ∧ (¬f 15 → f 59 → ¬f 79 → ¬f 91 → ¬f 107 → False) ∧ (¬f 7 → ¬f 13 → f 15 → ¬f 16 → ¬f 143 → False) ∧ (f 7 → f 23 → ¬f 72 → ¬f 79 → ¬f 103 → False) ∧ (f 16 → ¬f 72 → ¬f 78 → ¬f 79 → f 97 → False) ∧ (f 78 → f 79 → f 96 → ¬f 97 → ¬f 125 → False) ∧ (f 61 → ¬f 109 → ¬f 117 → ¬f 126 → False) ∧ (f 59 → ¬f 91 → ¬f 115 → ¬f 124 → False) ∧ (¬f 53 → f 96 → ¬f 112 → ¬f 117 → False) ∧ (f 79 → ¬f 101 → ¬f 105 → f 109 → False) ∧ (f 23 → f 55 → ¬f 103 → ¬f 117 → False) ∧ (f 61 → f 97 → ¬f 109 → ¬f 117 → False) ∧ (¬f 39 → f 97 → f 112 → f 120 → False) ∧ (f 97 → f 109 → f 112 → f 126 → False) ∧ (¬f 39 → ¬f 56 → f 97 → f 112 → False) ∧ (¬f 67 → ¬f 69 → ¬f 73 → f 85 → False) ∧ (f 55 → f 97 → f 112 → ¬f 117 → False) ∧ (¬f 57 → f 96 → f 115 → f 120 → False) ∧ (¬f 23 → f 71 → f 72 → f 103 → False)
def H4 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,17,33,62] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 23 → f 79 → f 97 → f 103 → False) ∧ (f 76 → f 78 → f 96 → f 124 → False) ∧ (f 113 → ¬f 115 → ¬f 117 → False) ∧ (¬f 97 → ¬f 112 → f 126 → False) ∧ (¬f 57 → f 123 → f 124 → False) ∧ (¬f 23 → f 103 → f 119 → False) ∧ (f 96 → f 112 → f 128 → False) ∧ (¬f 23 → f 97 → f 117 → False) ∧ (f 61 → f 97 → ¬f 109 → False) ∧ (f 20 → f 28 → f 52 → False) ∧ (f 26 → f 28 → f 30 → False) ∧ (f 43 → f 57 → f 59 → False) ∧ (f 27 → f 43 → f 59 → False) ∧ (f 24 → f 32 → f 56 → False) ∧ (f 6 → f 22 → f 30 → False) ∧ (f 8 → f 12 → f 16 → False) ∧ (¬f 57 → f 125 → False) ∧ (¬f 23 → ¬f 97 → False) ∧ (¬f 76 → ¬f 97 → False) ∧ (¬f 96 → ¬f 97 → False) ∧ (¬f 15 → ¬f 79 → False) ∧ (¬f 12 → ¬f 76 → False) ∧ (¬f 27 → ¬f 91 → False) ∧ (f 97 → f 100 → False) ∧ (f 97 → f 102 → False) ∧ (f 97 → f 106 → False) ∧ (f 97 → f 101 → False) ∧ (f 97 → f 105 → False) ∧ (f 97 → f 113 → False) ∧ (f 16 → ¬f 43 → False) ∧ (¬f 23 → f 95 → False) ∧ (f 57 → ¬f 97 → False) ∧ (¬f 8 → ¬f 72 → False) ∧ (f 67 → f 97 → False) ∧ (f 69 → f 97 → False) ∧ (f 73 → f 97 → False) ∧ (f 97 → f 99 → False) ∧ (f 91 → f 96 → False) ∧ (f 79 → f 95 → False) ∧ (f 95 → f 96 → False) ∧ (f 107 → False) ∧ (f 136 → False) ∧ (f 143 → False) ∧ (f 184 → False) ∧ (f 39 → False) ∧ (f 40 → False) ∧ (f 80 → False)
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro g0 g1 g2 g3 z inj adj a b c d e len hb hc hd sh he
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  obtain ⟨p2570587,p2577907,p2570547,p2577867,p2577452,p2570649,p2570496,p2577385,p2575633,p2577751⟩ := g0 z inj adj a b c d e len hb hc hd sh he
  obtain ⟨p2573316,p2577720,p2570532,p2570095,p2570698,p2574515,p2571230,p1909557,p1908857,p1992542,p2242484,p2577990,p2570493,p2577047,p1274280,p2570515,p1428847,p1674421,p2577753⟩ := g1 z inj adj a b c d e len hb hc hd sh he
  obtain ⟨p358421,p358954,p2577946,p2232576,p1213538,p2569751,p2570234,p2241822,p2575463,p17847,p1908709,p306125,p1380845,p2404417,p630692,p10098,p2189386,p2404526,p438288,p1283625,p1603218,p1914643,p1945033,p1951305,p2317137,p2404612,p1995364⟩ := g2 z inj adj a b c d e len hb hc hd sh he
  obtain ⟨p2241669,p2404288,p106612,p2568399,p1674340,p2241589,p4497,p2404676,p2577396,p4286,p4322,p8501,p8505,p2577939,p4305,p2577941,p2404124,p2457770,p2546965,p2568065,p2577749,p2577962,p2577968,p4359,p4360,p4361,p8453,p8454,p8455,p2242575,p2404126,p2521677,p2577758,p4181,p4184,p4186,p8452,p1314898,p2404127,p2404131,p2577928,p2577936,p2577937,p2577938,p2577053,p2577757,p2578004⟩ := g3 z inj adj a b c d e len hb hc hd sh he
  have p2570494 : (f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 => p2570493 u0 u1 u2 u3 u4 (fun t => p2568399 u2 u4 t)
  have p2570548 : (¬f 7 → ¬f 16 → f 23 → ¬f 40 → f 53 → ¬f 72 → ¬f 79 → ¬f 91 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 117 → ¬f 120 → ¬f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2570547 u0 u1 u2 u3 u4 (fun t => p2521677 t u9) u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p2570549 : (¬f 7 → ¬f 16 → f 23 → ¬f 40 → f 53 → ¬f 72 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 117 → ¬f 120 → ¬f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2570548 u0 u1 u2 u3 u4 u5 u6 (fun t => p1314898 t u7) u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p2570550 : (¬f 7 → ¬f 16 → f 23 → ¬f 40 → f 53 → ¬f 72 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 117 → ¬f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2570549 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 (fun t => p2568399 u8 u11 t)
  have p2570551 : (¬f 7 → ¬f 16 → f 23 → ¬f 40 → f 53 → ¬f 72 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 117 → ¬f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2570550 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p2569751 u6 u8 u9 t u10) u10 u11 u12 u13
  have p2570552 : (¬f 7 → ¬f 16 → f 23 → ¬f 40 → ¬f 72 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 117 → ¬f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2189386 (fun t => p2570551 u0 u1 u2 u3 t u4 u5 u6 u7 u8 u9 u10 u11 u12) u6 u9 u10
  have p2570553 : (¬f 7 → ¬f 16 → f 23 → ¬f 40 → ¬f 72 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2570552 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p2570234 u5 u7 u8 u9 t) u10 u11
  have p2570554 : (¬f 7 → ¬f 16 → f 23 → ¬f 40 → ¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2568065 (fun t => p2570553 u0 u1 u2 u3 u4 u5 t u6 u7 u8 u9 u10) u6
  have p2570555 : (¬f 16 → f 23 → ¬f 40 → ¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2570554 (fun t => p306125 t u1 u3 u4 u6) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
  have p2570556 : (¬f 16 → ¬f 40 → ¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2457770 (fun t => p2570555 u0 t u1 u2 u3 u4 u5 u6 u7 u8) u4
  have p2570557 : (¬f 16 → ¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2570556 u0 (fun t => p1213538 t u1 u4 u5 u6) u1 u2 u3 u4 u5 u6 u7
  have p2570558 : (¬f 16 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 120 → ¬f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2570557 u0 (fun t => p2570494 t u1 u2 u3 u4) u1 u2 u3 u4 u5 u6
  have p2570559 : (¬f 16 → f 59 → ¬f 79 → ¬f 91 → ¬f 97 → ¬f 103 → ¬f 107 → ¬f 112 → f 115 → ¬f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p17847 (fun t => p2570532 t u0 u2 u4 u5 u7 u8 u9 u10) u1 u2 u3 u6
  have p2570560 : (¬f 16 → f 59 → ¬f 79 → ¬f 91 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → f 115 → ¬f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2570559 u0 u1 u2 u3 u4 u5 (fun t => p2570515 u2 u4 t u6 u8 u10) u7 u8 u9 u10
  have p2570561 : (¬f 16 → f 59 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → f 115 → ¬f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2570560 u0 u1 u2 (fun t => p1314898 t u3) u4 u5 u6 u7 u8 u9 u10
  have p2570562 : (¬f 16 → f 23 → ¬f 40 → ¬f 55 → ¬f 61 → ¬f 78 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → f 115 → ¬f 120 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2570496 u0 u1 u2 u3 (fun t => p2570561 u0 t u6 u7 u8 u9 u10 u11 u12 u13 u14) u4 u5 u6 u9 u10 u11 u15
  have p2570563 : (¬f 16 → f 23 → ¬f 40 → ¬f 55 → ¬f 61 → f 76 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → f 115 → ¬f 120 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2570562 u0 u1 u2 u3 u4 (fun t => p2404288 u5 t u7 u14) u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p2570564 : (¬f 16 → f 23 → ¬f 40 → ¬f 55 → ¬f 61 → f 76 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → f 115 → ¬f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2570558 u0 u6 u8 u9 u11 u13 (fun t => p2570563 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 t u14)
  have p2570565 : (¬f 16 → f 23 → ¬f 40 → ¬f 55 → ¬f 61 → f 76 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → f 115 → ¬f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2568065 (fun t => p2570564 u0 u1 u2 u3 u4 u5 u6 t u7 u8 u9 u10 u11 u12 u13) u7
  have p2570566 : (¬f 16 → f 23 → ¬f 40 → ¬f 55 → ¬f 61 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → f 115 → ¬f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2546965 (fun t => p2570565 u0 u1 u2 u3 u4 t u5 u6 u7 u8 u9 u10 u11 u12) u6
  have p2570567 : (¬f 16 → f 23 → ¬f 55 → ¬f 61 → ¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → f 115 → ¬f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2570566 u0 u1 (fun t => p1213538 t u4 u7 u9 u11) u2 u3 u5 u6 u7 u8 u9 u10 u11 u12
  have p2570568 : (¬f 16 → f 23 → ¬f 55 → ¬f 61 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → f 115 → ¬f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2570567 u0 u1 u2 u3 (fun t => p2570494 t u4 u5 u6 u8) u4 u5 u6 u7 u8 u9 u10 u11
  have p2570569 : (¬f 16 → f 23 → ¬f 55 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → f 115 → ¬f 117 → ¬f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2570568 u0 u1 u2 (fun t => p630692 t u6 u9 u11) u3 u4 u5 u6 u7 u8 u10 u11
  have p2570570 : (¬f 16 → f 23 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → f 115 → ¬f 117 → ¬f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2570569 u0 u1 (fun t => p438288 u1 t u4 u8) u2 u3 u4 u5 u6 u7 u8 u9 u10
  have p2570571 : (¬f 16 → f 23 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → f 115 → ¬f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2570570 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p2570234 u2 u3 u4 u6 t) u8 u9
  have p2570572 : (¬f 16 → f 23 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → f 115 → ¬f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2570571 u0 u1 u2 u3 u4 (fun t => p2569751 u2 u3 u4 t u5) u5 u6 u7 u8
  have p2570573 : (¬f 16 → f 23 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → f 115 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2570572 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p2568399 u3 u5 t)
  have p2570574 : (¬f 16 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → f 115 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2457770 (fun t => p2570573 u0 t u1 u2 u3 u4 u5 u6) u2
  have p2570575 : (¬f 16 → ¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2570095 u1 u2 u3 u4 u5 (fun t => p2570574 u0 u2 u3 u4 u5 t u6) u6 u7
  have p2570576 : (¬f 16 → ¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2570558 u0 u2 u3 u4 u5 u6 (fun t => p2570575 u0 u1 u2 u3 u4 u5 u6 t)
  have p2570577 : (¬f 16 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p2570576 u0 (fun t => p2570494 t u1 u2 u3 u4) u1 u2 u3 u4 u5
  have p2570588 : (¬f 16 → f 23 → ¬f 55 → ¬f 57 → ¬f 61 → f 76 → ¬f 78 → ¬f 79 → ¬f 91 → ¬f 95 → f 96 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 113 → ¬f 115 → f 120 → f 124 → ¬f 125 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p2570587 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 (fun t => p1674340 u3 t u17) u17 u18 u19
  have p2570589 : (¬f 16 → f 23 → ¬f 55 → ¬f 57 → ¬f 61 → f 76 → ¬f 79 → ¬f 91 → ¬f 95 → f 96 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 113 → ¬f 115 → f 120 → f 124 → ¬f 125 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p2570588 u0 u1 u2 u3 u4 u5 (fun t => p2404288 u5 t u9 u16) u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18
  have p2570590 : (¬f 16 → f 23 → ¬f 55 → ¬f 57 → ¬f 61 → f 76 → ¬f 79 → ¬f 91 → ¬f 95 → f 96 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 113 → ¬f 115 → f 120 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p2570589 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 (fun t => p2404124 u3 t) u17
  have p2570591 : (¬f 16 → f 23 → ¬f 55 → ¬f 57 → ¬f 61 → ¬f 79 → ¬f 91 → ¬f 95 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 113 → ¬f 115 → f 120 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p2546965 (fun t => p2570590 u0 u1 u2 u3 u4 t u5 u6 u7 u8 u10 u11 u12 u13 u14 u15 u16 u17) u9
  have p2570592 : (¬f 16 → f 23 → ¬f 55 → ¬f 57 → ¬f 61 → ¬f 79 → ¬f 91 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 113 → ¬f 115 → f 120 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2570591 u0 u1 u2 u3 u4 u5 u6 (fun t => p2404131 t u7) u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
  have p2570593 : (¬f 16 → f 23 → ¬f 55 → ¬f 57 → ¬f 61 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 113 → ¬f 115 → f 120 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2570592 u0 u1 u2 u3 u4 u5 (fun t => p1314898 t u6) u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p2570594 : (¬f 16 → f 23 → ¬f 57 → ¬f 61 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 113 → ¬f 115 → ¬f 117 → f 120 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2570593 u0 u1 (fun t => p438288 u1 t u7 u12) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u13 u14 u15
  have p2570595 : (¬f 16 → ¬f 57 → ¬f 61 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 113 → ¬f 115 → ¬f 117 → f 120 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2457770 (fun t => p2570594 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14) u5
  have p2570596 : (¬f 16 → ¬f 57 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 113 → ¬f 115 → ¬f 117 → f 120 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2570595 u0 u1 (fun t => p630692 t u6 u10 u13) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p2570597 : (¬f 16 → ¬f 57 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 113 → ¬f 115 → ¬f 117 → f 120 → f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2570596 u0 u1 u2 u3 u4 u5 (fun t => p2569751 u2 u4 u5 t u6) u6 u7 u8 u9 u10 u11 u12
  have p2570598 : (¬f 16 → ¬f 57 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 113 → ¬f 115 → ¬f 117 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2570597 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p2568399 u4 u6 t)
  have p2570599 : (¬f 16 → ¬f 57 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 115 → ¬f 117 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2570598 u0 u1 u2 u3 u4 u5 u6 (fun t => p106612 t u7 u8) u7 u8 u9 u10
  have p2570600 : (¬f 16 → ¬f 57 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 117 → f 120 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2570599 u0 u1 u2 u3 u4 u5 u6 (fun t => p2404612 u1 u3 t u8) u7 u8 u9
  have p2570601 : (¬f 16 → ¬f 57 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 117 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2570577 u0 u2 u4 u5 u6 (fun t => p2570600 u0 u1 u2 u3 u4 u5 u6 u7 t u8)
  have p2570602 : (¬f 16 → ¬f 57 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 117 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2568065 (fun t => p2570601 u0 u1 u2 t u3 u4 u5 u6 u7) u3
  have p2570603 : (¬f 16 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 117 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2570602 u0 (fun t => p2521677 t u2) u1 u2 u3 u4 u5 u6
  have p2570604 : (¬f 16 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → f 124 → False) := fun u0 u1 u2 u3 u4 u5 => p2570603 u0 u1 u2 u3 u4 (fun t => p2570234 u1 u2 u3 u4 t) u5
  have p2570650 : (¬f 7 → ¬f 16 → ¬f 55 → ¬f 61 → ¬f 72 → ¬f 79 → ¬f 91 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 115 → ¬f 124 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2570649 u0 u1 u2 (fun t => p10098 t u6 u11 u12) u3 u4 u5 u6 u7 u8 u9 u10 u11 u13
  have p2570651 : (¬f 7 → ¬f 16 → ¬f 55 → ¬f 61 → ¬f 72 → ¬f 79 → ¬f 91 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 115 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2570650 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p2570604 u1 u5 u7 u8 u10 t) u12
  have p2570652 : (¬f 7 → ¬f 16 → ¬f 55 → ¬f 57 → ¬f 61 → ¬f 72 → ¬f 79 → ¬f 91 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → f 120 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2570651 u0 u1 u2 u4 u5 u6 u7 u9 u10 u11 u12 (fun t => p2404612 u3 u8 t u13) u14
  have p2570653 : (¬f 7 → ¬f 16 → ¬f 55 → ¬f 57 → ¬f 61 → ¬f 72 → ¬f 79 → ¬f 91 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2570577 u1 u6 u9 u10 u12 (fun t => p2570652 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 t u13)
  have p2570654 : (¬f 7 → ¬f 16 → ¬f 55 → ¬f 61 → ¬f 72 → ¬f 79 → ¬f 91 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2570653 u0 u1 u2 (fun t => p2521677 t u8) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  have p2570655 : (¬f 7 → ¬f 16 → ¬f 55 → ¬f 61 → ¬f 72 → ¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2570654 u0 u1 u2 u3 u4 u5 (fun t => p1314898 t u6) u6 u7 u8 u9 u10 u11
  have p2570656 : (¬f 7 → ¬f 16 → ¬f 55 → ¬f 61 → ¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2568065 (fun t => p2570655 u0 u1 u2 u3 u4 u5 t u6 u7 u8 u9 u10) u6
  have p2570657 : (¬f 7 → ¬f 16 → f 23 → ¬f 61 → ¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 117 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2570656 u0 u1 (fun t => p438288 u2 t u7 u10) u3 u4 u5 u6 u7 u8 u9 u11
  have p2570658 : (¬f 7 → ¬f 16 → f 23 → ¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 117 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2570657 u0 u1 u2 (fun t => p630692 t u7 u9 u10) u3 u4 u5 u6 u7 u8 u9 u10
  have p2570659 : (¬f 7 → ¬f 16 → f 23 → ¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 109 → ¬f 112 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2570658 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p2570234 u4 u5 u6 u8 t) u9
  have p2570660 : (¬f 7 → ¬f 16 → f 23 → ¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2570659 u0 u1 u2 u3 u4 u5 u6 (fun t => p2569751 u4 u5 u6 t u7) u7 u8
  have p2570661 : (¬f 7 → ¬f 16 → f 23 → ¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2570660 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p2568399 u5 u7 t)
  have p2570662 : (¬f 16 → f 23 → ¬f 72 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2570661 (fun t => p306125 t u1 u2 u3 u5) u0 u1 u2 u3 u4 u5 u6
  have p2570663 : (¬f 16 → f 23 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 => p2570662 u0 u1 (fun t => p2570494 t u2 u3 u4 u5) u2 u3 u4 u5
  have p2570664 : (¬f 16 → ¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 => p2457770 (fun t => p2570663 u0 t u1 u2 u3 u4) u2
  have p2570699 : (¬f 72 → ¬f 79 → ¬f 95 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2570664 (fun t => p2570698 t u0 u1 u2 u3 u4 u5 u6) u1 u4 u5 u6
  have p2570700 : (¬f 79 → ¬f 95 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 => p2570699 (fun t => p2570494 t u0 u3 u4 u5) u0 u1 u2 u3 u4 u5
  have p2570701 : (¬f 79 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 => p2570700 u0 (fun t => p2404131 t u1) u1 u2 u3 u4
  have p2570702 : (¬f 79 → ¬f 97 → ¬f 103 → ¬f 112 → False) := fun u0 u1 u2 u3 => p2568065 (fun t => p2570701 u0 t u1 u2 u3) u1
  have p2571231 : (f 76 → f 79 → ¬f 95 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 125 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2571230 u0 (fun t => p2404417 t u1 u3 u4 u7) u1 u2 u3 u4 u5 u6
  have p2571232 : (f 76 → ¬f 95 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → ¬f 125 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2570702 (fun t => p2571231 u0 t u1 u2 u3 u4 u5 u6) u3 u4 u5
  have p2571233 : (¬f 57 → f 76 → ¬f 95 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2571232 u1 u2 u3 u4 u5 u6 (fun t => p2404124 u0 t)
  have p2571234 : (f 76 → ¬f 95 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 => p2571233 (fun t => p2521677 t u3) u0 u1 u2 u3 u4 u5
  have p2571235 : (¬f 95 → f 96 → ¬f 97 → ¬f 103 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 => p2546965 (fun t => p2571234 t u0 u1 u2 u3 u4) u2
  have p2571236 : (f 96 → ¬f 97 → ¬f 103 → ¬f 112 → False) := fun u0 u1 u2 u3 => p2571235 (fun t => p2404131 t u0) u0 u1 u2 u3
  have p2571237 : (¬f 97 → ¬f 103 → ¬f 112 → False) := fun u0 u1 u2 => p2568065 (fun t => p2571236 t u0 u1 u2) u0
  have p2573317 : (f 23 → ¬f 57 → f 76 → ¬f 91 → ¬f 95 → f 96 → ¬f 97 → ¬f 112 → ¬f 125 → ¬f 126 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2571237 u6 (fun t => p2573316 u0 u1 u2 u3 u4 u5 u6 t u7 u8 u9) u7
  have p2573318 : (f 23 → ¬f 57 → f 76 → ¬f 91 → ¬f 95 → f 96 → ¬f 97 → ¬f 112 → ¬f 125 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2573317 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p2568399 u6 u7 t)
  have p2573319 : (¬f 57 → f 76 → ¬f 91 → ¬f 95 → f 96 → ¬f 97 → ¬f 112 → ¬f 125 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2457770 (fun t => p2573318 t u0 u1 u2 u3 u4 u5 u6 u7) u5
  have p2573320 : (¬f 57 → f 76 → ¬f 91 → ¬f 95 → f 96 → ¬f 97 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2573319 u0 u1 u2 u3 u4 u5 u6 (fun t => p2404124 u0 t)
  have p2573321 : (f 76 → ¬f 91 → ¬f 95 → f 96 → ¬f 97 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 => p2573320 (fun t => p2521677 t u4) u0 u1 u2 u3 u4 u5
  have p2573322 : (¬f 91 → ¬f 95 → f 96 → ¬f 97 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 => p2546965 (fun t => p2573321 t u0 u1 u2 u3 u4) u3
  have p2573323 : (¬f 91 → f 96 → ¬f 97 → ¬f 112 → False) := fun u0 u1 u2 u3 => p2573322 u0 (fun t => p2404131 t u1) u1 u2 u3
  have p2573324 : (f 96 → ¬f 97 → ¬f 112 → False) := fun u0 u1 u2 => p2573323 (fun t => p1314898 t u0) u0 u1 u2
  have p2573325 : (¬f 97 → ¬f 112 → False) := fun u0 u1 => p2568065 (fun t => p2573324 t u0 u1) u0
  have p2574516 : (¬f 57 → f 76 → ¬f 95 → f 96 → ¬f 97 → f 112 → ¬f 125 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2574515 u0 u1 u2 u3 u4 u5 u6 (fun t => p4497 u3 u5 t)
  have p2574517 : (¬f 57 → f 76 → ¬f 95 → f 96 → ¬f 97 → ¬f 125 → False) := fun u0 u1 u2 u3 u4 u5 => p2573325 u4 (fun t => p2574516 u0 u1 u2 u3 u4 t u5)
  have p2574518 : (¬f 57 → f 76 → f 96 → ¬f 97 → ¬f 125 → False) := fun u0 u1 u2 u3 u4 => p2574517 u0 u1 (fun t => p2404131 t u2) u2 u3 u4
  have p2574519 : (¬f 57 → f 76 → ¬f 97 → ¬f 125 → False) := fun u0 u1 u2 u3 => p2568065 (fun t => p2574518 u0 u1 t u2 u3) u2
  have p2574520 : (¬f 57 → ¬f 97 → ¬f 125 → False) := fun u0 u1 u2 => p2546965 (fun t => p2574519 u0 t u1 u2) u1
  have p2574521 : (¬f 57 → ¬f 97 → False) := fun u0 u1 => p2574520 u0 u1 (fun t => p2404124 u0 t)
  have p2574522 : (¬f 97 → False) := fun u0 => p2574521 (fun t => p2521677 t u0) u0
  have p2574523 : (f 113 → False) := fun u0 => p2574522 (fun t => p8455 t u0)
  have p2574524 : (f 67 → False) := fun u0 => p2574522 (fun t => p4181 u0 t)
  have p2574525 : (f 100 → False) := fun u0 => p2574522 (fun t => p4359 t u0)
  have p2574526 : (f 105 → False) := fun u0 => p2574522 (fun t => p8454 t u0)
  have p2574527 : (f 99 → False) := fun u0 => p2574522 (fun t => p8452 t u0)
  have p2574528 : (f 106 → False) := fun u0 => p2574522 (fun t => p4361 t u0)
  have p2574529 : (f 69 → False) := fun u0 => p2574522 (fun t => p4184 u0 t)
  have p2574530 : (f 73 → False) := fun u0 => p2574522 (fun t => p4186 u0 t)
  have p2574531 : (f 101 → False) := fun u0 => p2574522 (fun t => p8453 t u0)
  have p2574532 : (f 102 → False) := fun u0 => p2574522 (fun t => p4360 t u0)
  have p2574535 : (¬f 67 → ¬f 69 → f 85 → False) := fun u0 u1 u2 => p1951305 u0 u1 (fun t => p2574530 t) u2
  have p2574536 : (¬f 69 → f 85 → False) := fun u0 u1 => p2574535 (fun t => p2574524 t) u0 u1
  have p2574537 : (f 85 → False) := fun u0 => p2574536 (fun t => p2574529 t) u0
  have p2575634 : (f 15 → ¬f 23 → ¬f 40 → f 61 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → ¬f 99 → ¬f 101 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2575633 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p2574526 t) u10
  have p2575635 : (f 15 → ¬f 23 → ¬f 40 → f 61 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → ¬f 101 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2575634 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p2574527 t) u8 u9
  have p2575636 : (f 15 → ¬f 23 → ¬f 40 → f 61 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 101 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2574522 (fun t => p2575635 u0 u1 u2 u3 u4 u5 u6 t u7 u8)
  have p2575637 : (f 15 → ¬f 23 → ¬f 40 → f 61 → ¬f 69 → ¬f 73 → ¬f 101 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2575636 u0 u1 u2 u3 (fun t => p2574524 t) u4 u5 u6 u7
  have p2575638 : (f 15 → ¬f 23 → ¬f 40 → f 61 → ¬f 69 → ¬f 101 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2575637 u0 u1 u2 u3 u4 (fun t => p2574530 t) u5 u6
  have p2575639 : (f 15 → ¬f 23 → ¬f 40 → f 61 → ¬f 101 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 => p2575638 u0 u1 u2 u3 (fun t => p2574529 t) u4 u5
  have p2575640 : (f 15 → ¬f 23 → ¬f 40 → f 61 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 => p2575639 u0 u1 u2 u3 (fun t => p2574531 t) u4
  have p2575698 : (f 61 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → f 109 → f 112 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p1274280 u0 u1 u2 u3 u7 (fun t => p1914643 u4 u5 u6 t)
  have p2576239 : (¬f 27 → f 43 → f 59 → f 97 → ¬f 105 → ¬f 113 → False) := fun u0 u1 u2 u3 u4 u5 => p2575463 u0 (fun t => p8501 u1 t u2) u3 u4 u5
  have p2576240 : (f 43 → f 59 → f 97 → ¬f 105 → ¬f 113 → False) := fun u0 u1 u2 u3 u4 => p2576239 (fun t => p8505 t u0 u1) u0 u1 u2 u3 u4
  have p2576241 : (f 43 → f 59 → ¬f 105 → ¬f 113 → False) := fun u0 u1 u2 u3 => p2574522 (fun t => p2576240 u0 u1 t u2 u3)
  have p2576242 : (f 43 → f 59 → ¬f 113 → False) := fun u0 u1 u2 => p2576241 u0 u1 (fun t => p2574526 t) u2
  have p2576243 : (f 43 → f 59 → False) := fun u0 u1 => p2576242 u0 u1 (fun t => p2574523 t)
  have p2577048 : (¬f 67 → f 97 → ¬f 101 → ¬f 103 → ¬f 105 → False) := fun u0 u1 u2 u3 u4 => p2577047 u0 (fun t => p2574537 t) u1 u2 u3 u4
  have p2577049 : (¬f 67 → ¬f 101 → ¬f 103 → ¬f 105 → False) := fun u0 u1 u2 u3 => p2574522 (fun t => p2577048 u0 t u1 u2 u3)
  have p2577050 : (¬f 101 → ¬f 103 → ¬f 105 → False) := fun u0 u1 u2 => p2577049 (fun t => p2574524 t) u0 u1 u2
  have p2577051 : (¬f 103 → ¬f 105 → False) := fun u0 u1 => p2577050 (fun t => p2574531 t) u0 u1
  have p2577052 : (¬f 103 → False) := fun u0 => p2577051 u0 (fun t => p2574526 t)
  have p2577230 : (f 61 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → f 112 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p1283625 u0 u4 (fun t => p2575698 u0 u1 u2 u3 u4 t u5 u6) u6
  have p2577231 : (f 61 → ¬f 67 → ¬f 69 → ¬f 73 → f 112 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 => p2574522 (fun t => p2577230 u0 u1 u2 u3 t u4 u5)
  have p2577232 : (f 61 → ¬f 67 → ¬f 73 → f 112 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 => p2577231 u0 u1 (fun t => p2574529 t) u2 u3 u4
  have p2577233 : (f 61 → ¬f 73 → f 112 → ¬f 117 → False) := fun u0 u1 u2 u3 => p2577232 u0 (fun t => p2574524 t) u1 u2 u3
  have p2577234 : (f 61 → f 112 → ¬f 117 → False) := fun u0 u1 u2 => p2577233 u0 (fun t => p2574530 t) u1 u2
  have p2577386 : (f 23 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 79 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 105 → ¬f 106 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2577385 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun t => p2574523 t)
  have p2577387 : (f 23 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 79 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 105 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2577386 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p2574528 t)
  have p2577388 : (f 23 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 79 → f 97 → ¬f 99 → ¬f 101 → f 103 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2577387 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p2574526 t)
  have p2577389 : (f 23 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 99 → ¬f 101 → f 103 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2574522 (fun t => p2577388 u0 u1 u2 u3 u4 t u5 u6 u7)
  have p2577390 : (f 23 → ¬f 67 → ¬f 69 → ¬f 79 → ¬f 99 → ¬f 101 → f 103 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2577389 u0 u1 u2 (fun t => p2574530 t) u3 u4 u5 u6
  have p2577391 : (f 23 → ¬f 67 → ¬f 69 → ¬f 79 → ¬f 99 → ¬f 101 → False) := fun u0 u1 u2 u3 u4 u5 => p2577052 (fun t => p2577390 u0 u1 u2 u3 u4 u5 t)
  have p2577392 : (f 23 → ¬f 69 → ¬f 79 → ¬f 99 → ¬f 101 → False) := fun u0 u1 u2 u3 u4 => p2577391 u0 (fun t => p2574524 t) u1 u2 u3 u4
  have p2577393 : (f 23 → ¬f 69 → ¬f 79 → ¬f 101 → False) := fun u0 u1 u2 u3 => p2577392 u0 u1 u2 (fun t => p2574527 t) u3
  have p2577394 : (f 23 → ¬f 69 → ¬f 79 → False) := fun u0 u1 u2 => p2577393 u0 u1 u2 (fun t => p2574531 t)
  have p2577395 : (f 23 → ¬f 79 → False) := fun u0 u1 => p2577394 u0 (fun t => p2574529 t) u1
  have p2577397 : (f 61 → ¬f 109 → False) := fun u0 u1 => p2574522 (fun t => p2577396 u0 t u1)
  have p2577453 : (f 23 → ¬f 39 → ¬f 43 → ¬f 61 → ¬f 67 → ¬f 69 → ¬f 73 → f 79 → ¬f 95 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 113 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2577452 (fun t => p2242575 t u2) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p2577454 : (f 23 → ¬f 39 → ¬f 43 → ¬f 61 → ¬f 67 → ¬f 69 → ¬f 73 → f 79 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 113 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2577453 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p2404127 u7 t) u8 u9 u10 u11 u12
  have p2577455 : (f 23 → ¬f 39 → ¬f 43 → ¬f 67 → ¬f 69 → ¬f 73 → f 79 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 109 → ¬f 113 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2577454 u0 u1 u2 (fun t => p2577397 t u11) u3 u4 u5 u6 u7 u8 u9 u10 u12
  have p2577456 : (f 23 → ¬f 39 → ¬f 43 → ¬f 67 → ¬f 69 → ¬f 73 → f 79 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 105 → ¬f 113 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2577455 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun t => p2404526 u6 u9 u11 t) u12
  have p2577457 : (f 23 → ¬f 39 → ¬f 43 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 105 → ¬f 113 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2577395 u0 (fun t => p2577456 u0 u1 u2 u3 u4 u5 t u6 u7 u8 u9 u10 u11)
  have p2577458 : (f 23 → ¬f 39 → ¬f 43 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → ¬f 99 → ¬f 101 → ¬f 105 → ¬f 113 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2577052 (fun t => p2577457 u0 u1 u2 u3 u4 u5 u6 u7 u8 t u9 u10)
  have p2577459 : (f 23 → ¬f 39 → ¬f 43 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → ¬f 101 → ¬f 105 → ¬f 113 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2577458 u0 u1 u2 u3 u4 u5 u6 (fun t => p2574527 t) u7 u8 u9
  have p2577460 : (f 23 → ¬f 39 → ¬f 43 → ¬f 67 → ¬f 69 → ¬f 73 → f 97 → ¬f 105 → ¬f 113 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2577459 u0 u1 u2 u3 u4 u5 u6 (fun t => p2574531 t) u7 u8
  have p2577461 : (f 23 → ¬f 39 → ¬f 43 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 105 → ¬f 113 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2574522 (fun t => p2577460 u0 u1 u2 u3 u4 u5 t u6 u7)
  have p2577462 : (f 23 → ¬f 39 → ¬f 43 → ¬f 69 → ¬f 73 → ¬f 105 → ¬f 113 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2577461 u0 u1 u2 (fun t => p2574524 t) u3 u4 u5 u6
  have p2577463 : (f 23 → ¬f 43 → ¬f 69 → ¬f 73 → ¬f 105 → ¬f 113 → False) := fun u0 u1 u2 u3 u4 u5 => p2577462 u0 (fun t => p2577053 t) u1 u2 u3 u4 u5
  have p2577464 : (f 23 → ¬f 43 → ¬f 69 → ¬f 73 → ¬f 105 → False) := fun u0 u1 u2 u3 u4 => p2577463 u0 u1 u2 u3 u4 (fun t => p2574523 t)
  have p2577465 : (f 23 → ¬f 43 → ¬f 69 → ¬f 105 → False) := fun u0 u1 u2 u3 => p2577464 u0 u1 u2 (fun t => p2574530 t) u3
  have p2577466 : (f 23 → ¬f 43 → ¬f 105 → False) := fun u0 u1 u2 => p2577465 u0 u1 (fun t => p2574529 t) u2
  have p2577467 : (f 23 → ¬f 43 → False) := fun u0 u1 => p2577466 u0 u1 (fun t => p2574526 t)
  have p2577721 : (f 23 → ¬f 39 → ¬f 61 → ¬f 67 → ¬f 69 → f 79 → f 97 → ¬f 99 → ¬f 101 → f 103 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2577467 u0 (fun t => p2577720 u0 u1 t u2 u3 u4 u5 u6 u7 u8 u9)
  have p2577722 : (f 23 → ¬f 39 → ¬f 67 → ¬f 69 → f 79 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 109 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2577721 u0 u1 (fun t => p2577397 t u9) u2 u3 u4 u5 u6 u7 u8
  have p2577723 : (f 23 → ¬f 39 → ¬f 67 → ¬f 69 → f 79 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 105 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2577722 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p2404526 u4 u7 u9 t)
  have p2577724 : (f 23 → ¬f 39 → ¬f 67 → ¬f 69 → f 97 → ¬f 99 → ¬f 101 → f 103 → ¬f 105 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2577395 u0 (fun t => p2577723 u0 u1 u2 u3 t u4 u5 u6 u7 u8)
  have p2577725 : (f 23 → ¬f 39 → ¬f 67 → ¬f 69 → ¬f 99 → ¬f 101 → f 103 → ¬f 105 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2574522 (fun t => p2577724 u0 u1 u2 u3 t u4 u5 u6 u7)
  have p2577726 : (f 23 → ¬f 39 → ¬f 67 → ¬f 99 → ¬f 101 → f 103 → ¬f 105 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2577725 u0 u1 u2 (fun t => p2574529 t) u3 u4 u5 u6
  have p2577727 : (f 23 → ¬f 39 → ¬f 67 → ¬f 101 → f 103 → ¬f 105 → False) := fun u0 u1 u2 u3 u4 u5 => p2577726 u0 u1 u2 (fun t => p2574527 t) u3 u4 u5
  have p2577728 : (f 23 → ¬f 39 → ¬f 67 → ¬f 101 → ¬f 105 → False) := fun u0 u1 u2 u3 u4 => p2577052 (fun t => p2577727 u0 u1 u2 u3 t u4)
  have p2577729 : (f 23 → ¬f 39 → ¬f 101 → ¬f 105 → False) := fun u0 u1 u2 u3 => p2577728 u0 u1 (fun t => p2574524 t) u2 u3
  have p2577730 : (f 23 → ¬f 39 → ¬f 105 → False) := fun u0 u1 u2 => p2577729 u0 u1 (fun t => p2574531 t) u2
  have p2577731 : (f 23 → ¬f 105 → False) := fun u0 u1 => p2577730 u0 (fun t => p2577053 t) u1
  have p2577732 : (f 23 → False) := fun u0 => p2577731 u0 (fun t => p2574526 t)
  have p2577733 : (f 95 → False) := fun u0 => p2404126 (fun t => p2577732 t) u0
  have p2577734 : (¬f 23 → f 119 → False) := fun u0 u1 => p2577052 (fun t => p2241589 u0 t u1)
  have p2577735 : (f 119 → False) := fun u0 => p2577734 (fun t => p2577732 t) u0
  have p2577736 : (¬f 23 → f 79 → f 97 → False) := fun u0 u1 u2 => p2577052 (fun t => p2241669 u0 u1 u2 t)
  have p2577737 : (¬f 23 → f 79 → False) := fun u0 u1 => p2574522 (fun t => p2577736 u0 u1 t)
  have p2577738 : (f 79 → False) := fun u0 => p2577737 (fun t => p2577732 t) u0
  have p2577739 : (¬f 23 → f 117 → False) := fun u0 u1 => p2574522 (fun t => p2404676 u0 t u1)
  have p2577740 : (f 117 → False) := fun u0 => p2577739 (fun t => p2577732 t) u0
  have p2577741 : (¬f 23 → ¬f 71 → ¬f 99 → ¬f 101 → False) := fun u0 u1 u2 u3 => p2577052 (fun t => p2241822 u0 u1 u2 u3 t)
  have p2577742 : (¬f 23 → ¬f 71 → ¬f 101 → False) := fun u0 u1 u2 => p2577741 u0 u1 (fun t => p2574527 t) u2
  have p2577743 : (¬f 23 → ¬f 71 → False) := fun u0 u1 => p2577742 u0 u1 (fun t => p2574531 t)
  have p2577744 : (¬f 71 → False) := fun u0 => p2577743 (fun t => p2577732 t) u0
  have p2577745 : (¬f 101 → f 103 → ¬f 104 → ¬f 119 → False) := fun u0 u1 u2 u3 => p2232576 (fun t => p2574527 t) u0 u1 u2 u3
  have p2577746 : (¬f 101 → ¬f 104 → ¬f 119 → False) := fun u0 u1 u2 => p2577052 (fun t => p2577745 u0 t u1 u2)
  have p2577747 : (¬f 104 → ¬f 119 → False) := fun u0 u1 => p2577746 (fun t => p2574531 t) u0 u1
  have p2577748 : (¬f 104 → False) := fun u0 => p2577747 u0 (fun t => p2577735 t)
  have p2577750 : (¬f 15 → False) := fun u0 => p2577749 u0 (fun t => p2577738 t)
  have p2577752 : (¬f 53 → False) := fun u0 => p2577751 u0 (fun t => p2577740 t)
  have p2577754 : (f 71 → f 72 → f 103 → False) := fun u0 u1 u2 => p1995364 (fun t => p2577732 t) u0 u1 u2
  have p2577755 : (f 71 → f 72 → False) := fun u0 u1 => p2577052 (fun t => p2577754 u0 u1 t)
  have p2577756 : (f 72 → False) := fun u0 => p2577744 (fun t => p2577755 t u0)
  have p2577759 : (¬f 8 → False) := fun u0 => p2577758 u0 (fun t => p2577756 t)
  have p2577760 : (f 15 → ¬f 23 → ¬f 40 → f 61 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 => p2575640 u0 u1 u2 u3 (fun t => p2577234 u3 t u4)
  have p2577761 : (f 15 → ¬f 23 → f 61 → ¬f 117 → False) := fun u0 u1 u2 u3 => p2577760 u0 u1 (fun t => p2577757 t) u2 u3
  have p2577762 : (f 15 → f 61 → ¬f 117 → False) := fun u0 u1 u2 => p2577761 u0 (fun t => p2577732 t) u1 u2
  have p2577763 : (f 61 → ¬f 117 → False) := fun u0 u1 => p2577750 (fun t => p2577762 t u0 u1)
  have p2577764 : (f 61 → False) := fun u0 => p2577763 u0 (fun t => p2577740 t)
  have p2577868 : (¬f 7 → f 15 → ¬f 23 → ¬f 67 → ¬f 69 → ¬f 72 → ¬f 73 → ¬f 79 → f 97 → ¬f 99 → ¬f 100 → ¬f 102 → f 104 → ¬f 112 → ¬f 113 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2577867 u0 u1 u2 (fun t => p2577757 t) u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15
  have p2577869 : (¬f 7 → ¬f 23 → ¬f 67 → ¬f 69 → ¬f 72 → ¬f 73 → ¬f 79 → f 97 → ¬f 99 → ¬f 100 → ¬f 102 → f 104 → ¬f 112 → ¬f 113 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2577750 (fun t => p2577868 u0 t u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14)
  have p2577870 : (¬f 23 → ¬f 67 → ¬f 69 → ¬f 72 → ¬f 73 → ¬f 79 → f 97 → ¬f 99 → ¬f 100 → ¬f 102 → f 104 → ¬f 112 → ¬f 113 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2577869 (fun t => p2577753 t) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have p2577871 : (¬f 23 → ¬f 67 → ¬f 69 → ¬f 72 → ¬f 73 → ¬f 79 → ¬f 99 → ¬f 100 → ¬f 102 → f 104 → ¬f 112 → ¬f 113 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2574522 (fun t => p2577870 u0 u1 u2 u3 u4 u5 t u6 u7 u8 u9 u10 u11 u12)
  have p2577872 : (¬f 23 → ¬f 67 → ¬f 69 → ¬f 72 → ¬f 73 → ¬f 79 → ¬f 100 → ¬f 102 → f 104 → ¬f 112 → ¬f 113 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2577871 u0 u1 u2 u3 u4 u5 (fun t => p2574527 t) u6 u7 u8 u9 u10 u11
  have p2577873 : (¬f 67 → ¬f 69 → ¬f 72 → ¬f 73 → ¬f 79 → ¬f 100 → ¬f 102 → f 104 → ¬f 112 → ¬f 113 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2577872 (fun t => p2577732 t) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10
  have p2577874 : (¬f 67 → ¬f 69 → ¬f 72 → ¬f 73 → ¬f 79 → ¬f 100 → ¬f 102 → f 104 → ¬f 112 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2577873 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p2574523 t) u9
  have p2577875 : (¬f 67 → ¬f 72 → ¬f 73 → ¬f 79 → ¬f 100 → ¬f 102 → f 104 → ¬f 112 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2577874 u0 (fun t => p2574529 t) u1 u2 u3 u4 u5 u6 u7 u8
  have p2577876 : (¬f 72 → ¬f 73 → ¬f 79 → ¬f 100 → ¬f 102 → f 104 → ¬f 112 → ¬f 117 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2577875 (fun t => p2574524 t) u0 u1 u2 u3 u4 u5 u6 u7
  have p2577877 : (¬f 72 → ¬f 73 → ¬f 79 → ¬f 100 → ¬f 102 → f 104 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2577876 u0 u1 u2 u3 u4 u5 u6 (fun t => p2577740 t)
  have p2577878 : (¬f 72 → ¬f 79 → ¬f 100 → ¬f 102 → f 104 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 u5 => p2577877 u0 (fun t => p2574530 t) u1 u2 u3 u4 u5
  have p2577879 : (¬f 79 → ¬f 100 → ¬f 102 → f 104 → ¬f 112 → False) := fun u0 u1 u2 u3 u4 => p2577878 (fun t => p2577756 t) u0 u1 u2 u3 u4
  have p2577880 : (¬f 100 → ¬f 102 → f 104 → ¬f 112 → False) := fun u0 u1 u2 u3 => p2577879 (fun t => p2577738 t) u0 u1 u2 u3
  have p2577881 : (¬f 102 → f 104 → ¬f 112 → False) := fun u0 u1 u2 => p2577880 (fun t => p2574525 t) u0 u1 u2
  have p2577882 : (f 104 → ¬f 112 → False) := fun u0 u1 => p2577881 (fun t => p2574532 t) u0 u1
  have p2577883 : (¬f 112 → False) := fun u0 => p2577748 (fun t => p2577882 t u0)
  have p2577884 : (f 97 → f 112 → f 120 → False) := fun u0 u1 u2 => p1603218 (fun t => p2577053 t) u0 u1 u2
  have p2577885 : (f 112 → f 120 → False) := fun u0 u1 => p2574522 (fun t => p2577884 t u0 u1)
  have p2577886 : (f 120 → False) := fun u0 => p2577883 (fun t => p2577885 t u0)
  have p2577887 : (¬f 39 → ¬f 56 → f 112 → False) := fun u0 u1 u2 => p2574522 (fun t => p1945033 u0 u1 t u2)
  have p2577888 : (¬f 56 → f 112 → False) := fun u0 u1 => p2577887 (fun t => p2577053 t) u0 u1
  have p2577889 : (¬f 56 → False) := fun u0 => p2577883 (fun t => p2577888 u0 t)
  have p2577890 : (f 55 → f 112 → ¬f 117 → False) := fun u0 u1 u2 => p2574522 (fun t => p2317137 u0 t u1 u2)
  have p2577891 : (f 55 → f 112 → False) := fun u0 u1 => p2577890 u0 u1 (fun t => p2577740 t)
  have p2577892 : (f 55 → False) := fun u0 => p2577883 (fun t => p2577891 u0 t)
  have p2577908 : (¬f 7 → f 15 → ¬f 23 → ¬f 40 → ¬f 43 → f 53 → ¬f 55 → f 56 → ¬f 61 → ¬f 67 → ¬f 69 → ¬f 73 → ¬f 79 → ¬f 85 → ¬f 95 → f 97 → ¬f 99 → f 112 → ¬f 119 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 => p2577907 u0 u1 (fun t => p2242575 t u4) u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19
  have p2577909 : (¬f 7 → f 15 → ¬f 23 → ¬f 40 → ¬f 43 → f 53 → ¬f 55 → f 56 → ¬f 61 → ¬f 67 → ¬f 69 → ¬f 79 → ¬f 85 → ¬f 95 → f 97 → ¬f 99 → f 112 → ¬f 119 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 => p2577908 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun t => p2574530 t) u11 u12 u13 u14 u15 u16 u17 u18
  have p2577910 : (¬f 7 → f 15 → ¬f 23 → ¬f 40 → ¬f 43 → f 53 → ¬f 55 → f 56 → ¬f 61 → ¬f 67 → ¬f 69 → ¬f 79 → ¬f 95 → f 97 → ¬f 99 → f 112 → ¬f 119 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 => p2577909 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p2574537 t) u12 u13 u14 u15 u16 u17
  have p2577911 : (¬f 7 → f 15 → ¬f 23 → ¬f 40 → ¬f 43 → f 53 → ¬f 55 → f 56 → ¬f 61 → ¬f 67 → ¬f 69 → ¬f 79 → f 97 → ¬f 99 → f 112 → ¬f 119 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 => p2577910 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 (fun t => p2577733 t) u12 u13 u14 u15 u16
  have p2577912 : (¬f 7 → f 15 → ¬f 23 → ¬f 40 → ¬f 43 → f 53 → ¬f 55 → f 56 → ¬f 61 → ¬f 67 → ¬f 79 → f 97 → ¬f 99 → f 112 → ¬f 119 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 => p2577911 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 (fun t => p2574529 t) u10 u11 u12 u13 u14 u15
  have p2577913 : (f 15 → ¬f 23 → ¬f 40 → ¬f 43 → f 53 → ¬f 55 → f 56 → ¬f 61 → ¬f 67 → ¬f 79 → f 97 → ¬f 99 → f 112 → ¬f 119 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 => p2577912 (fun t => p2577753 t) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  have p2577914 : (f 15 → ¬f 23 → ¬f 40 → ¬f 43 → f 53 → ¬f 55 → f 56 → ¬f 61 → ¬f 67 → f 97 → ¬f 99 → f 112 → ¬f 119 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 => p2577913 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p2577738 t) u9 u10 u11 u12 u13
  have p2577915 : (f 15 → ¬f 23 → ¬f 40 → ¬f 43 → f 53 → ¬f 55 → f 56 → ¬f 61 → f 97 → ¬f 99 → f 112 → ¬f 119 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 => p2577914 u0 u1 u2 u3 u4 u5 u6 u7 (fun t => p2574524 t) u8 u9 u10 u11 u12
  have p2577916 : (f 15 → ¬f 23 → ¬f 40 → ¬f 43 → f 53 → ¬f 55 → f 56 → ¬f 61 → f 97 → ¬f 99 → f 112 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 => p2577915 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 (fun t => p2577735 t) u11
  have p2577917 : (f 15 → ¬f 23 → ¬f 40 → ¬f 43 → f 53 → ¬f 55 → f 56 → ¬f 61 → f 97 → ¬f 99 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => p2577883 (fun t => p2577916 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 t u10)
  have p2577918 : (f 15 → ¬f 23 → ¬f 40 → ¬f 43 → f 53 → ¬f 55 → f 56 → ¬f 61 → f 97 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 => p2577917 u0 u1 u2 u3 u4 u5 u6 u7 u8 (fun t => p2574527 t) u9
  have p2577919 : (f 15 → ¬f 23 → ¬f 40 → ¬f 43 → f 53 → ¬f 55 → f 56 → ¬f 61 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 u8 => p2574522 (fun t => p2577918 u0 u1 u2 u3 u4 u5 u6 u7 t u8)
  have p2577920 : (f 15 → ¬f 23 → ¬f 40 → ¬f 43 → f 53 → ¬f 55 → ¬f 61 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 u7 => p2577889 (fun t => p2577919 u0 u1 u2 u3 u4 u5 t u6 u7)
  have p2577921 : (f 15 → ¬f 23 → ¬f 43 → f 53 → ¬f 55 → ¬f 61 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2577920 u0 u1 (fun t => p2577757 t) u2 u3 u4 u5 u6
  have p2577922 : (f 15 → ¬f 23 → ¬f 43 → ¬f 55 → ¬f 61 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 u5 => p2577752 (fun t => p2577921 u0 u1 u2 t u3 u4 u5)
  have p2577923 : (f 15 → ¬f 23 → ¬f 43 → ¬f 55 → ¬f 120 → False) := fun u0 u1 u2 u3 u4 => p2577922 u0 u1 u2 u3 (fun t => p2577764 t) u4
  have p2577924 : (f 15 → ¬f 23 → ¬f 43 → ¬f 120 → False) := fun u0 u1 u2 u3 => p2577923 u0 u1 u2 (fun t => p2577892 t) u3
  have p2577925 : (¬f 23 → ¬f 43 → ¬f 120 → False) := fun u0 u1 u2 => p2577750 (fun t => p2577924 t u0 u1 u2)
  have p2577926 : (¬f 43 → ¬f 120 → False) := fun u0 u1 => p2577925 (fun t => p2577732 t) u0 u1
  have p2577927 : (¬f 43 → False) := fun u0 => p2577926 u0 (fun t => p2577886 t)
  have p2577929 : (f 59 → False) := fun u0 => p2577927 (fun t => p2576243 t u0)
  have p2577940 : (f 24 → f 32 → False) := fun u0 u1 => p2577889 (fun t => p2577939 u0 u1 t)
  have p2577942 : (f 12 → f 16 → False) := fun u0 u1 => p2577759 (fun t => p2577941 t u0 u1)
  have p2577943 : (¬f 7 → ¬f 13 → ¬f 16 → ¬f 143 → False) := fun u0 u1 u2 u3 => p2577750 (fun t => p1908709 u0 u1 t u2 u3)
  have p2577944 : (¬f 7 → ¬f 13 → ¬f 16 → False) := fun u0 u1 u2 => p2577943 u0 u1 u2 (fun t => p2577937 t)
  have p2577945 : (¬f 13 → ¬f 16 → False) := fun u0 u1 => p2577944 (fun t => p2577753 t) u0 u1
  have p2577947 : (¬f 6 → f 8 → ¬f 16 → ¬f 24 → ¬f 136 → False) := fun u0 u1 u2 u3 u4 => p2577946 u0 (fun t => p2577753 t) u1 u2 u3 u4
  have p2577948 : (¬f 6 → ¬f 16 → ¬f 24 → ¬f 136 → False) := fun u0 u1 u2 u3 => p2577759 (fun t => p2577947 u0 t u1 u2 u3)
  have p2577949 : (¬f 6 → ¬f 16 → ¬f 24 → False) := fun u0 u1 u2 => p2577948 u0 u1 u2 (fun t => p2577936 t)
  have p2577950 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 55 → ¬f 184 → False) := fun u0 u1 u2 u3 u4 => p2577889 (fun t => p1674421 u0 u1 u2 u3 t u4)
  have p2577951 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 55 → False) := fun u0 u1 u2 u3 => p2577950 u0 u1 u2 u3 (fun t => p2577938 t)
  have p2577952 : (¬f 24 → ¬f 52 → ¬f 55 → False) := fun u0 u1 u2 => p2577951 u0 (fun t => p2577757 t) u1 u2
  have p2577953 : (¬f 24 → ¬f 52 → False) := fun u0 u1 => p2577952 u0 u1 (fun t => p2577892 t)
  have p2577954 : (¬f 24 → ¬f 40 → f 53 → f 62 → ¬f 184 → False) := fun u0 u1 u2 u3 u4 => p2577889 (fun t => p358421 u0 u1 u2 t u3 u4)
  have p2577955 : (¬f 24 → ¬f 40 → f 53 → f 62 → False) := fun u0 u1 u2 u3 => p2577954 u0 u1 u2 u3 (fun t => p2577938 t)
  have p2577956 : (¬f 24 → ¬f 40 → f 62 → False) := fun u0 u1 u2 => p2577752 (fun t => p2577955 u0 u1 t u2)
  have p2577957 : (¬f 24 → f 62 → False) := fun u0 u1 => p2577956 u0 (fun t => p2577757 t) u1
  have p2577958 : (¬f 7 → f 15 → ¬f 16 → f 27 → f 43 → False) := fun u0 u1 u2 u3 u4 => p358954 u0 u1 u2 u3 u4 (fun t => p2577937 t)
  have p2577959 : (f 15 → ¬f 16 → f 27 → f 43 → False) := fun u0 u1 u2 u3 => p2577958 (fun t => p2577753 t) u0 u1 u2 u3
  have p2577960 : (¬f 16 → f 27 → f 43 → False) := fun u0 u1 u2 => p2577750 (fun t => p2577959 t u0 u1 u2)
  have p2577961 : (¬f 16 → f 27 → False) := fun u0 u1 => p2577927 (fun t => p2577960 u0 u1 t)
  have p2577963 : (¬f 16 → ¬f 24 → ¬f 30 → f 32 → ¬f 55 → ¬f 59 → False) := fun u0 u1 u2 u3 u4 u5 => p1908857 u0 u1 u2 u3 u4 u5 (fun t => p2577764 t)
  have p2577964 : (¬f 16 → ¬f 24 → ¬f 30 → f 32 → ¬f 59 → False) := fun u0 u1 u2 u3 u4 => p2577963 u0 u1 u2 u3 (fun t => p2577892 t) u4
  have p2577965 : (¬f 16 → ¬f 24 → ¬f 30 → f 32 → False) := fun u0 u1 u2 u3 => p2577964 u0 u1 u2 u3 (fun t => p2577929 t)
  have p2577969 : (f 16 → ¬f 72 → ¬f 78 → f 97 → False) := fun u0 u1 u2 u3 => p1380845 u0 u1 u2 (fun t => p2577738 t) u3
  have p2577970 : (f 16 → ¬f 72 → ¬f 78 → False) := fun u0 u1 u2 => p2574522 (fun t => p2577969 u0 u1 u2 t)
  have p2577971 : (f 16 → ¬f 78 → False) := fun u0 u1 => p2577970 u0 (fun t => p2577756 t) u1
  have p2577972 : (¬f 32 → ¬f 69 → ¬f 73 → f 91 → ¬f 107 → False) := fun u0 u1 u2 u3 u4 => p2577052 (fun t => p1428847 u0 u1 u2 u3 t u4)
  have p2577973 : (¬f 32 → ¬f 73 → f 91 → ¬f 107 → False) := fun u0 u1 u2 u3 => p2577972 u0 (fun t => p2574529 t) u1 u2 u3
  have p2577974 : (¬f 32 → f 91 → ¬f 107 → False) := fun u0 u1 u2 => p2577973 u0 (fun t => p2574530 t) u1 u2
  have p2577975 : (¬f 32 → f 91 → False) := fun u0 u1 => p2577974 u0 u1 (fun t => p2577928 t)
  have p2577976 : (f 8 → ¬f 28 → f 32 → ¬f 55 → f 56 → ¬f 59 → ¬f 61 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2577750 (fun t => p1909557 u0 t u1 u2 u3 u4 u5 u6)
  have p2577977 : (f 8 → ¬f 28 → f 32 → ¬f 55 → f 56 → ¬f 59 → False) := fun u0 u1 u2 u3 u4 u5 => p2577976 u0 u1 u2 u3 u4 u5 (fun t => p2577764 t)
  have p2577978 : (f 8 → ¬f 28 → f 32 → ¬f 55 → ¬f 59 → False) := fun u0 u1 u2 u3 u4 => p2577889 (fun t => p2577977 u0 u1 u2 u3 t u4)
  have p2577979 : (f 8 → ¬f 28 → f 32 → ¬f 55 → False) := fun u0 u1 u2 u3 => p2577978 u0 u1 u2 u3 (fun t => p2577929 t)
  have p2577980 : (f 8 → ¬f 28 → f 32 → False) := fun u0 u1 u2 => p2577979 u0 u1 u2 (fun t => p2577892 t)
  have p2577981 : (¬f 28 → f 32 → False) := fun u0 u1 => p2577759 (fun t => p2577980 t u0 u1)
  have p2577982 : (f 16 → ¬f 67 → ¬f 69 → ¬f 72 → ¬f 79 → ¬f 96 → False) := fun u0 u1 u2 u3 u4 u5 => p1992542 u0 u1 u2 u3 (fun t => p2574530 t) u4 u5
  have p2577983 : (f 16 → ¬f 67 → ¬f 69 → ¬f 72 → ¬f 96 → False) := fun u0 u1 u2 u3 u4 => p2577982 u0 u1 u2 u3 (fun t => p2577738 t) u4
  have p2577984 : (f 16 → ¬f 67 → ¬f 69 → ¬f 96 → False) := fun u0 u1 u2 u3 => p2577983 u0 u1 u2 (fun t => p2577756 t) u3
  have p2577985 : (f 16 → ¬f 67 → ¬f 96 → False) := fun u0 u1 u2 => p2577984 u0 u1 (fun t => p2574529 t) u2
  have p2577986 : (f 16 → ¬f 96 → False) := fun u0 u1 => p2577985 u0 (fun t => p2574524 t) u1
  have p2577987 : (¬f 23 → f 76 → f 78 → ¬f 80 → f 96 → f 112 → False) := fun u0 u1 u2 u3 u4 u5 => p2577052 (fun t => p2242484 u0 u1 u2 u3 u4 t u5)
  have p2577988 : (¬f 23 → f 76 → f 78 → ¬f 80 → f 96 → False) := fun u0 u1 u2 u3 u4 => p2577883 (fun t => p2577987 u0 u1 u2 u3 u4 t)
  have p2577989 : (f 76 → f 78 → ¬f 80 → f 96 → False) := fun u0 u1 u2 u3 => p2577988 (fun t => p2577732 t) u0 u1 u2 u3
  have p2577991 : (f 6 → f 13 → ¬f 20 → ¬f 26 → f 30 → ¬f 62 → False) := fun u0 u1 u2 u3 u4 u5 => p2577990 u0 u1 u2 (fun t => p4305 u0 t u4) u3 u4 u5
  have p2577992 : (f 6 → f 13 → ¬f 20 → f 28 → f 30 → ¬f 62 → False) := fun u0 u1 u2 u3 u4 u5 => p2577991 u0 u1 u2 (fun t => p4322 t u3 u4) u4 u5
  have p2577993 : (f 6 → f 13 → f 28 → f 30 → f 52 → ¬f 62 → False) := fun u0 u1 u2 u3 u4 u5 => p2577992 u0 u1 (fun t => p4286 t u2 u4) u2 u3 u5
  have p2577994 : (f 13 → ¬f 16 → ¬f 24 → f 28 → f 30 → f 52 → ¬f 62 → False) := fun u0 u1 u2 u3 u4 u5 u6 => p2577949 (fun t => p2577993 t u0 u3 u4 u5 u6) u1 u2
  have p2577995 : (f 13 → ¬f 16 → ¬f 24 → f 28 → f 30 → f 52 → False) := fun u0 u1 u2 u3 u4 u5 => p2577994 u0 u1 u2 u3 u4 u5 (fun t => p2577957 u2 t)
  have p2577996 : (f 13 → ¬f 16 → ¬f 24 → f 28 → f 30 → False) := fun u0 u1 u2 u3 u4 => p2577953 u2 (fun t => p2577995 u0 u1 u2 u3 u4 t)
  have p2577997 : (f 13 → ¬f 16 → ¬f 24 → f 28 → f 32 → False) := fun u0 u1 u2 u3 u4 => p2577965 u1 u2 (fun t => p2577996 u0 u1 u2 u3 t) u4
  have p2577998 : (f 13 → ¬f 16 → ¬f 24 → f 32 → False) := fun u0 u1 u2 u3 => p2577981 (fun t => p2577997 u0 u1 u2 t u3) u3
  have p2577999 : (f 13 → ¬f 16 → f 32 → False) := fun u0 u1 u2 => p2577998 u0 u1 (fun t => p2577940 t u2) u2
  have p2578000 : (f 13 → ¬f 16 → f 91 → False) := fun u0 u1 u2 => p2577975 (fun t => p2577999 u0 u1 t) u2
  have p2578001 : (f 13 → ¬f 16 → ¬f 27 → False) := fun u0 u1 u2 => p2577968 u2 (fun t => p2578000 u0 u1 t)
  have p2578002 : (f 13 → ¬f 16 → False) := fun u0 u1 => p2578001 u0 u1 (fun t => p2577961 u1 t)
  have p2578003 : (¬f 16 → False) := fun u0 => p2577945 (fun t => p2578002 t u0) u0
  have p2578005 : (f 12 → False) := fun u0 => p2578003 (fun t => p2577942 u0 t)
  have p2578006 : (¬f 78 → False) := fun u0 => p2578003 (fun t => p2577971 t u0)
  have p2578007 : (¬f 96 → False) := fun u0 => p2578003 (fun t => p2577986 t u0)
  have p2578008 : (¬f 76 → False) := fun u0 => p2577962 (fun t => p2578005 t) u0
  have p2578009 : (f 76 → ¬f 80 → f 96 → False) := fun u0 u1 u2 => p2578006 (fun t => p2577989 u0 t u1 u2)
  have p2578010 : (f 76 → f 96 → False) := fun u0 u1 => p2578009 u0 (fun t => p2578004 t) u1
  have p2578011 : (f 96 → False) := fun u0 => p2578008 (fun t => p2578010 t u0)
  have p2578012 : (False) := p2578007 (fun t => p2578011 t)
  exact p2578012
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
