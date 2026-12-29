import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
def H1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 42, 44, 48] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 16 → f 64 → f 78 → ¬f 90 → f 118 → ¬f 124 → f 126 → ¬f 127 → False)
def H2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 42, 44, 48] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 16 → f 64 → f 78 → ¬f 90 → f 118 → f 124 → f 126 → ¬f 127 → False)
def H3 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 42, 44, 48] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 16 → f 64 → f 78 → ¬f 81 → ¬f 90 → f 118 → f 126 → f 127 → False)
def H4 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0, 42, 44, 48] : List Nat)) → 
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 16 → f 64 → f 78 → f 81 → ¬f 90 → f 118 → f 126 → f 127 → False)
section
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro g1 g2 g3 g4 z inj adj a b c d e len hb hc hd sh he
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  dsimp only
  intro h16 h64 h78 h90 h118 h126
  by_cases h127 : f 127
  · by_cases h81 : f 81
    · exact g4 z inj adj a b c d e len hb hc hd sh he h16 h64 h78 h81 h90 h118 h126 h127
    · exact g3 z inj adj a b c d e len hb hc hd sh he h16 h64 h78 h81 h90 h118 h126 h127
  · by_cases h124 : f 124
    · exact g2 z inj adj a b c d e len hb hc hd sh he h16 h64 h78 h90 h118 h124 h126 h127
    · exact g1 z inj adj a b c d e len hb hc hd sh he h16 h64 h78 h90 h118 h124 h126 h127
end
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1

set_option maxHeartbeats 8000000 in
theorem C4Bank424224423234x64 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*64)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 42, 44, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*64) ^^^ 2^(2*64)) ||| (mask x s ns ^^^ 2^(2*64+1)))
    ((((D 31 0 [27,23,63] ∧ (D 31 0 [29,23,63] ∧ D 31 0 [29,27,63])) ∧ (D 31 0 [30,23,63] ∧ (D 31 0 [30,27,63] ∧ D 31 0 [30,29,63]))) ∧ ((D 47 0 [45,39,63] ∧ (D 55 0 [51,63,23] ∧ D 55 0 [51,63,39])) ∧ ((D 55 0 [54,51,63] ∧ D 55 0 [54,63,23]) ∧ (D 55 0 [54,63,39] ∧ D 55 0 [63,39,23])))) ∧ (((D 59 0 [57,63,27] ∧ (D 59 0 [57,63,51] ∧ D 59 0 [58,63,51])) ∧ ((D 59 0 [63,51,27] ∧ D 62 0 [63,54,30]) ∧ (D 62 0 [63,58,54] ∧ D 62 0 [63,60,54]))) ∧ ((D 63 0 [55,47,31] ∧ (D 63 0 [59,47,31] ∧ D 63 0 [59,55,31])) ∧ ((D 63 0 [59,55,47] ∧ D 63 0 [62,47,31]) ∧ (D 63 0 [62,55,31] ∧ D 63 0 [62,55,47]))))) := by
  exact ⟨⟨⟨⟨resolve unit (up 31 0 [27,23,63] (by decide)) 64,⟨resolve unit (up 31 0 [29,23,63] (by decide)) 64,resolve unit (up 31 0 [29,27,63] (by decide)) 64⟩⟩,⟨resolve unit (up 31 0 [30,23,63] (by decide)) 64,⟨resolve unit (up 31 0 [30,27,63] (by decide)) 64,resolve unit (up 31 0 [30,29,63] (by decide)) 64⟩⟩⟩,⟨⟨resolve unit (up 47 0 [45,39,63] (by decide)) 64,⟨resolve unit (up 55 0 [51,63,23] (by decide)) 64,resolve unit (up 55 0 [51,63,39] (by decide)) 64⟩⟩,⟨⟨resolve unit (up 55 0 [54,51,63] (by decide)) 64,resolve unit (up 55 0 [54,63,23] (by decide)) 64⟩,⟨resolve unit (up 55 0 [54,63,39] (by decide)) 64,resolve unit (up 55 0 [63,39,23] (by decide)) 64⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 59 0 [57,63,27] (by decide)) 64,⟨resolve unit (up 59 0 [57,63,51] (by decide)) 64,resolve unit (up 59 0 [58,63,51] (by decide)) 64⟩⟩,⟨⟨resolve unit (up 59 0 [63,51,27] (by decide)) 64,resolve unit (up 62 0 [63,54,30] (by decide)) 64⟩,⟨resolve unit (up 62 0 [63,58,54] (by decide)) 64,resolve unit (up 62 0 [63,60,54] (by decide)) 64⟩⟩⟩,⟨⟨resolve unit (up 63 0 [55,47,31] (by decide)) 64,⟨resolve unit (up 63 0 [59,47,31] (by decide)) 64,resolve unit (up 63 0 [59,55,31] (by decide)) 64⟩⟩,⟨⟨resolve unit (up 63 0 [59,55,47] (by decide)) 64,resolve unit (up 63 0 [62,47,31] (by decide)) 64⟩,⟨resolve unit (up 63 0 [62,55,31] (by decide)) 64,resolve unit (up 63 0 [62,55,47] (by decide)) 64⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224423234x78 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*78)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 42, 44, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*78) ^^^ 2^(2*78)) ||| (mask x s ns ^^^ 2^(2*78+1)))
    (((((D 12 1 [13,14,44] ∧ D 12 1 [13,28,44]) ∧ (D 12 1 [13,4,44] ∧ (D 12 1 [13,8,44] ∧ D 13 1 [12,15,29]))) ∧ ((D 13 1 [12,15,5] ∧ (D 13 1 [12,15,9] ∧ D 13 1 [12,5,29])) ∧ (D 13 1 [12,9,29] ∧ (D 13 1 [12,9,5] ∧ D 13 1 [15,5,29])))) ∧ (((D 13 1 [15,9,29] ∧ D 13 1 [15,9,5]) ∧ (D 13 1 [9,5,29] ∧ (D 15 1 [13,11,31] ∧ D 15 1 [13,11,47]))) ∧ ((D 15 1 [13,11,7] ∧ (D 15 1 [13,31,47] ∧ D 15 1 [13,7,31])) ∧ (D 15 1 [13,7,47] ∧ (D 15 1 [14,13,11] ∧ D 15 1 [14,13,31]))))) ∧ ((((D 15 1 [14,13,47] ∧ D 15 1 [14,13,7]) ∧ (D 29 1 [21,13,61] ∧ (D 29 1 [28,13,61] ∧ D 29 1 [28,21,13]))) ∧ ((D 29 1 [28,31,13] ∧ (D 29 1 [31,13,61] ∧ D 29 1 [31,21,13])) ∧ (D 5 1 [1,13,21] ∧ (D 5 1 [1,13,37] ∧ D 5 1 [13,21,37])))) ∧ (((D 5 1 [4,13,21] ∧ D 5 1 [4,13,37]) ∧ (D 5 1 [4,7,13] ∧ (D 5 1 [7,1,13] ∧ D 5 1 [7,13,21]))) ∧ ((D 5 1 [7,13,37] ∧ (D 9 1 [11,13,1] ∧ D 9 1 [11,13,41])) ∧ (D 9 1 [13,1,41] ∧ (D 9 1 [8,11,13] ∧ D 9 1 [8,13,41])))))) := by
  exact ⟨⟨⟨⟨⟨resolve unit (up 12 1 [13,14,44] (by decide)) 78,resolve unit (up 12 1 [13,28,44] (by decide)) 78⟩,⟨resolve unit (up 12 1 [13,4,44] (by decide)) 78,⟨resolve unit (up 12 1 [13,8,44] (by decide)) 78,resolve unit (up 13 1 [12,15,29] (by decide)) 78⟩⟩⟩,⟨⟨resolve unit (up 13 1 [12,15,5] (by decide)) 78,⟨resolve unit (up 13 1 [12,15,9] (by decide)) 78,resolve unit (up 13 1 [12,5,29] (by decide)) 78⟩⟩,⟨resolve unit (up 13 1 [12,9,29] (by decide)) 78,⟨resolve unit (up 13 1 [12,9,5] (by decide)) 78,resolve unit (up 13 1 [15,5,29] (by decide)) 78⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 13 1 [15,9,29] (by decide)) 78,resolve unit (up 13 1 [15,9,5] (by decide)) 78⟩,⟨resolve unit (up 13 1 [9,5,29] (by decide)) 78,⟨resolve unit (up 15 1 [13,11,31] (by decide)) 78,resolve unit (up 15 1 [13,11,47] (by decide)) 78⟩⟩⟩,⟨⟨resolve unit (up 15 1 [13,11,7] (by decide)) 78,⟨resolve unit (up 15 1 [13,31,47] (by decide)) 78,resolve unit (up 15 1 [13,7,31] (by decide)) 78⟩⟩,⟨resolve unit (up 15 1 [13,7,47] (by decide)) 78,⟨resolve unit (up 15 1 [14,13,11] (by decide)) 78,resolve unit (up 15 1 [14,13,31] (by decide)) 78⟩⟩⟩⟩⟩,⟨⟨⟨⟨resolve unit (up 15 1 [14,13,47] (by decide)) 78,resolve unit (up 15 1 [14,13,7] (by decide)) 78⟩,⟨resolve unit (up 29 1 [21,13,61] (by decide)) 78,⟨resolve unit (up 29 1 [28,13,61] (by decide)) 78,resolve unit (up 29 1 [28,21,13] (by decide)) 78⟩⟩⟩,⟨⟨resolve unit (up 29 1 [28,31,13] (by decide)) 78,⟨resolve unit (up 29 1 [31,13,61] (by decide)) 78,resolve unit (up 29 1 [31,21,13] (by decide)) 78⟩⟩,⟨resolve unit (up 5 1 [1,13,21] (by decide)) 78,⟨resolve unit (up 5 1 [1,13,37] (by decide)) 78,resolve unit (up 5 1 [13,21,37] (by decide)) 78⟩⟩⟩⟩,⟨⟨⟨resolve unit (up 5 1 [4,13,21] (by decide)) 78,resolve unit (up 5 1 [4,13,37] (by decide)) 78⟩,⟨resolve unit (up 5 1 [4,7,13] (by decide)) 78,⟨resolve unit (up 5 1 [7,1,13] (by decide)) 78,resolve unit (up 5 1 [7,13,21] (by decide)) 78⟩⟩⟩,⟨⟨resolve unit (up 5 1 [7,13,37] (by decide)) 78,⟨resolve unit (up 9 1 [11,13,1] (by decide)) 78,resolve unit (up 9 1 [11,13,41] (by decide)) 78⟩⟩,⟨resolve unit (up 9 1 [13,1,41] (by decide)) 78,⟨resolve unit (up 9 1 [8,11,13] (by decide)) 78,resolve unit (up 9 1 [8,13,41] (by decide)) 78⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 8000000 in
theorem C4Bank424224423234x126 (P : Nat → Prop) (mask : Nat → Nat → List Nat → Nat)
    (unit : P (2^(2*126)))
    (resolve : ∀ {a b : Nat}, P a → P b → (i : Nat) → P ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))))
    (up : ∀ (x s : Nat) (ns : List Nat), x < 64 ∧ s < 2 ∧
      (ns.Nodup ∧ ∀ y ∈ ns, [1,2,4,8,16,32].contains (x ^^^ y) = true) ∧
      ns.length = (if [0, 42, 44, 48].contains x then 2 else 3) → P (mask x s ns)) :
    let D := fun x s ns => P ((2^(2*126) ^^^ 2^(2*126)) ||| (mask x s ns ^^^ 2^(2*126+1)))
    ((D 29 1 [28,21,61] ∧ D 29 1 [28,31,61]) ∧ (D 29 1 [31,21,61] ∧ (D 57 1 [56,61,41] ∧ D 57 1 [61,49,41]))) := by
  exact ⟨⟨resolve unit (up 29 1 [28,21,61] (by decide)) 126,resolve unit (up 29 1 [28,31,61] (by decide)) 126⟩,⟨resolve unit (up 29 1 [31,21,61] (by decide)) 126,⟨resolve unit (up 57 1 [56,61,41] (by decide)) 126,resolve unit (up 57 1 [61,49,41] (by decide)) 126⟩⟩⟩
