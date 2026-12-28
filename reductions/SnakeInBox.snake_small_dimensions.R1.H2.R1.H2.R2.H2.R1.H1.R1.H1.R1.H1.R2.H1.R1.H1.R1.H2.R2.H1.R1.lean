import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2
import Mathlib

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ z : Fin 52 → Fin 128,
  Function.Injective z →
  (∀ i j, (let x := (z i).val; let y := (z j).val;
    (x/64=y/64 ∧ (x%64 ^^^ y%64) ∈ [1,2,4,8,16,32]) ∨ (x/64≠y/64 ∧ x%64=y%64)) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
  (z 0).val < 64 →
  64 ≤ (z 51).val →
  (∀ x < 64, ((∃ i, (z i).val=x) ∧ (∃ j, (z j).val=x+64)) ↔ x ∈ [0,40,48,33,34]) →
  (∀ x ∈ [1,2,4,8,16,32], (∃ i, (z i).val=x+64) → ∃ y ∈ [1,2,4,8,16,32], y<x ∧ ∃ i,(z i).val=y) →
  let hit := fun n : Nat => ∃ i, (z i).val+1=n
  let seen := fun x : Nat => ∃ i, (z i).val%64=x
  let rk := fun n : Nat => if h : hit n then (Classical.choose h).val else 0
  let en := fun l : Nat => (z (if l=0 then 0 else 51)).val%64
  let A := fun n : Nat =>
    if n≤128 then hit n else if n≤256 then en ((n-129)/64)=(n-129)%64
    else if n≤280 then ∃ l i : Nat,l<2 ∧ i<6 ∧ 257+12*l+2*i+((en l).testBit i).toNat=n
    else if n≤344 then n-281∈[0,40,48,33,34]
    else if n≤408 then ¬seen (n-345)
    else if n≤1578 then (n-409)%18+1≤((List.range ((n-409)/18)).filter fun x => !decide (seen x)).length
    else if n≤1706 then rk (n-1578)/2%2=1
    else if n≤2090 then hit ((n-1707)%128+1) ∧ rk ((n-1707)%128+1)%3=(n-1707)/128
    else hit ((n-2091)%128+1) ∧ rk ((n-2091)%128+1)%5=(n-2091)/128
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  ∀ f : Nat → Bool, (∀ n, 0<n → (f n = true ↔ A n)) →
  ∀ j : Nat, 0 ≤ j → j < 1280 → ∃ k, (dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j) : Nat).testBit k ∧ f (k/2) = (k%2 == 0)

def H2 : Prop :=
  ∀ z : Fin 52 → Fin 128,
  Function.Injective z →
  (∀ i j, (let x := (z i).val; let y := (z j).val;
    (x/64=y/64 ∧ (x%64 ^^^ y%64) ∈ [1,2,4,8,16,32]) ∨ (x/64≠y/64 ∧ x%64=y%64)) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
  (z 0).val < 64 →
  64 ≤ (z 51).val →
  (∀ x < 64, ((∃ i, (z i).val=x) ∧ (∃ j, (z j).val=x+64)) ↔ x ∈ [0,40,48,33,34]) →
  (∀ x ∈ [1,2,4,8,16,32], (∃ i, (z i).val=x+64) → ∃ y ∈ [1,2,4,8,16,32], y<x ∧ ∃ i,(z i).val=y) →
  let hit := fun n : Nat => ∃ i, (z i).val+1=n
  let seen := fun x : Nat => ∃ i, (z i).val%64=x
  let rk := fun n : Nat => if h : hit n then (Classical.choose h).val else 0
  let en := fun l : Nat => (z (if l=0 then 0 else 51)).val%64
  let A := fun n : Nat =>
    if n≤128 then hit n else if n≤256 then en ((n-129)/64)=(n-129)%64
    else if n≤280 then ∃ l i : Nat,l<2 ∧ i<6 ∧ 257+12*l+2*i+((en l).testBit i).toNat=n
    else if n≤344 then n-281∈[0,40,48,33,34]
    else if n≤408 then ¬seen (n-345)
    else if n≤1578 then (n-409)%18+1≤((List.range ((n-409)/18)).filter fun x => !decide (seen x)).length
    else if n≤1706 then rk (n-1578)/2%2=1
    else if n≤2090 then hit ((n-1707)%128+1) ∧ rk ((n-1707)%128+1)%3=(n-1707)/128
    else hit ((n-2091)%128+1) ∧ rk ((n-2091)%128+1)%5=(n-2091)/128
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  ∀ f : Nat → Bool, (∀ n, 0<n → (f n = true ↔ A n)) →
  ∀ j : Nat, 1280 ≤ j → j < 2560 → ∃ k, (dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j) : Nat).testBit k ∧ f (k/2) = (k%2 == 0)

def H3 : Prop :=
  ∀ z : Fin 52 → Fin 128,
  Function.Injective z →
  (∀ i j, (let x := (z i).val; let y := (z j).val;
    (x/64=y/64 ∧ (x%64 ^^^ y%64) ∈ [1,2,4,8,16,32]) ∨ (x/64≠y/64 ∧ x%64=y%64)) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
  (z 0).val < 64 →
  64 ≤ (z 51).val →
  (∀ x < 64, ((∃ i, (z i).val=x) ∧ (∃ j, (z j).val=x+64)) ↔ x ∈ [0,40,48,33,34]) →
  (∀ x ∈ [1,2,4,8,16,32], (∃ i, (z i).val=x+64) → ∃ y ∈ [1,2,4,8,16,32], y<x ∧ ∃ i,(z i).val=y) →
  let hit := fun n : Nat => ∃ i, (z i).val+1=n
  let seen := fun x : Nat => ∃ i, (z i).val%64=x
  let rk := fun n : Nat => if h : hit n then (Classical.choose h).val else 0
  let en := fun l : Nat => (z (if l=0 then 0 else 51)).val%64
  let A := fun n : Nat =>
    if n≤128 then hit n else if n≤256 then en ((n-129)/64)=(n-129)%64
    else if n≤280 then ∃ l i : Nat,l<2 ∧ i<6 ∧ 257+12*l+2*i+((en l).testBit i).toNat=n
    else if n≤344 then n-281∈[0,40,48,33,34]
    else if n≤408 then ¬seen (n-345)
    else if n≤1578 then (n-409)%18+1≤((List.range ((n-409)/18)).filter fun x => !decide (seen x)).length
    else if n≤1706 then rk (n-1578)/2%2=1
    else if n≤2090 then hit ((n-1707)%128+1) ∧ rk ((n-1707)%128+1)%3=(n-1707)/128
    else hit ((n-2091)%128+1) ∧ rk ((n-2091)%128+1)%5=(n-2091)/128
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  ∀ f : Nat → Bool, (∀ n, 0<n → (f n = true ↔ A n)) →
  ∀ j : Nat, 2560 ≤ j → j < 3840 → ∃ k, (dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j) : Nat).testBit k ∧ f (k/2) = (k%2 == 0)

def H4 : Prop :=
  ∀ z : Fin 52 → Fin 128,
  Function.Injective z →
  (∀ i j, (let x := (z i).val; let y := (z j).val;
    (x/64=y/64 ∧ (x%64 ^^^ y%64) ∈ [1,2,4,8,16,32]) ∨ (x/64≠y/64 ∧ x%64=y%64)) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
  (z 0).val < 64 →
  64 ≤ (z 51).val →
  (∀ x < 64, ((∃ i, (z i).val=x) ∧ (∃ j, (z j).val=x+64)) ↔ x ∈ [0,40,48,33,34]) →
  (∀ x ∈ [1,2,4,8,16,32], (∃ i, (z i).val=x+64) → ∃ y ∈ [1,2,4,8,16,32], y<x ∧ ∃ i,(z i).val=y) →
  let hit := fun n : Nat => ∃ i, (z i).val+1=n
  let seen := fun x : Nat => ∃ i, (z i).val%64=x
  let rk := fun n : Nat => if h : hit n then (Classical.choose h).val else 0
  let en := fun l : Nat => (z (if l=0 then 0 else 51)).val%64
  let A := fun n : Nat =>
    if n≤128 then hit n else if n≤256 then en ((n-129)/64)=(n-129)%64
    else if n≤280 then ∃ l i : Nat,l<2 ∧ i<6 ∧ 257+12*l+2*i+((en l).testBit i).toNat=n
    else if n≤344 then n-281∈[0,40,48,33,34]
    else if n≤408 then ¬seen (n-345)
    else if n≤1578 then (n-409)%18+1≤((List.range ((n-409)/18)).filter fun x => !decide (seen x)).length
    else if n≤1706 then rk (n-1578)/2%2=1
    else if n≤2090 then hit ((n-1707)%128+1) ∧ rk ((n-1707)%128+1)%3=(n-1707)/128
    else hit ((n-2091)%128+1) ∧ rk ((n-2091)%128+1)%5=(n-2091)/128
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  ∀ f : Nat → Bool, (∀ n, 0<n → (f n = true ↔ A n)) →
  ∀ j : Nat, 3840 ≤ j → j < 5054 → ∃ k, (dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j) : Nat).testBit k ∧ f (k/2) = (k%2 == 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.H1
  intro z zi za z0 z1 zp zo hit seen rk en A dec f hf j hj
  by_cases e1 : j < 1280
  · exact h1 z zi za z0 z1 zp zo f hf j (by omega) e1
  by_cases e2 : j < 2560
  · exact h2 z zi za z0 z1 zp zo f hf j (by omega) e2
  by_cases e3 : j < 3840
  · exact h3 z zi za z0 z1 zp zo f hf j (by omega) e3
  exact h4 z zi za z0 z1 zp zo f hf j (by omega) hj
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H1_R1
