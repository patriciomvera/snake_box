import Transfer
import Orbit001247
namespace Batch.R001247
theorem donor (B : Nat → Prop) : Excluded [0, 36, 40, 48] B := by
  intro p a b c d e len ord sh hb hc hd _ eq
  exact Q7.Orbit001247.ordered_excluded p a b c d e len ord sh hb hc hd eq
theorem entry0 (B : Nat → Prop) : Excluded [0, 36, 48, 40] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,4,3,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,4,3,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (donor B)
  decide +revert
#print axioms entry0
theorem entry1 (B : Nat → Prop) : Excluded [0, 40, 36, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,3,2,4,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,3,2,4,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (donor B)
  decide +revert
#print axioms entry1
theorem entry2 (B : Nat → Prop) : Excluded [0, 40, 48, 36] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,3,4,2,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,4,2,3,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (donor B)
  decide +revert
#print axioms entry2
theorem entry3 (B : Nat → Prop) : Excluded [0, 48, 36, 40] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,4,2,3,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,3,4,2,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (donor B)
  decide +revert
#print axioms entry3
theorem entry4 (B : Nat → Prop) : Excluded [0, 48, 40, 36] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,4,3,2,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,4,3,2,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (donor B)
  decide +revert
#print axioms entry4
theorem entry5 (B : Nat → Prop) : Excluded [36, 0, 40, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,5,3,4,2] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,5,3,4,2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 36 false _ (donor B)
  decide +revert
#print axioms entry5
theorem entry6 (B : Nat → Prop) : Excluded [36, 0, 48, 40] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,5,4,3,2] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,5,4,3,2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 36 false _ (donor B)
  decide +revert
#print axioms entry6
theorem entry7 (B : Nat → Prop) : Excluded [36, 40, 0, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,3,5,4,2] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,5,2,4,3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 40 false _ (donor B)
  decide +revert
#print axioms entry7
theorem entry8 (B : Nat → Prop) : Excluded [36, 40, 48, 0] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,3,4,5,2] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,5,2,3,4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 false _ (donor B)
  decide +revert
#print axioms entry8
theorem entry9 (B : Nat → Prop) : Excluded [36, 48, 0, 40] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,4,5,3,2] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,5,4,2,3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 40 false _ (donor B)
  decide +revert
#print axioms entry9
theorem entry10 (B : Nat → Prop) : Excluded [36, 48, 40, 0] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,4,3,5,2] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,5,3,2,4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 false _ (donor B)
  decide +revert
#print axioms entry10
theorem entry11 (B : Nat → Prop) : Excluded [40, 0, 36, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,5,2,4,3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,3,5,4,2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 36 false _ (donor B)
  decide +revert
#print axioms entry11
theorem entry12 (B : Nat → Prop) : Excluded [40, 0, 48, 36] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,5,4,2,3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,4,5,3,2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 36 false _ (donor B)
  decide +revert
#print axioms entry12
theorem entry13 (B : Nat → Prop) : Excluded [40, 36, 0, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,5,4,3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,5,4,3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 40 false _ (donor B)
  decide +revert
#print axioms entry13
theorem entry14 (B : Nat → Prop) : Excluded [40, 36, 48, 0] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,4,5,3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,5,3,4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 false _ (donor B)
  decide +revert
#print axioms entry14
theorem entry15 (B : Nat → Prop) : Excluded [40, 48, 0, 36] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,4,5,2,3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,4,5,2,3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 40 false _ (donor B)
  decide +revert
#print axioms entry15
theorem entry16 (B : Nat → Prop) : Excluded [40, 48, 36, 0] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,4,2,5,3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,3,5,2,4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 false _ (donor B)
  decide +revert
#print axioms entry16
theorem entry17 (B : Nat → Prop) : Excluded [48, 0, 36, 40] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,5,2,3,4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,3,4,5,2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 36 false _ (donor B)
  decide +revert
#print axioms entry17
theorem entry18 (B : Nat → Prop) : Excluded [48, 0, 40, 36] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,5,3,2,4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,4,3,5,2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 36 false _ (donor B)
  decide +revert
#print axioms entry18
theorem entry19 (B : Nat → Prop) : Excluded [48, 36, 0, 40] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,5,3,4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,4,5,3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 40 false _ (donor B)
  decide +revert
#print axioms entry19
theorem entry20 (B : Nat → Prop) : Excluded [48, 36, 40, 0] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,5,4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,5,4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 false _ (donor B)
  decide +revert
#print axioms entry20
theorem entry21 (B : Nat → Prop) : Excluded [48, 40, 0, 36] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,3,5,2,4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,4,2,5,3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 40 false _ (donor B)
  decide +revert
#print axioms entry21
theorem entry22 (B : Nat → Prop) : Excluded [48, 40, 36, 0] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,3,2,5,4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,3,2,5,4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 false _ (donor B)
  decide +revert
#print axioms entry22
theorem entry23 (B : Nat → Prop) : Excluded [0, 24, 20, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,4,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,4,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 true _ (donor B)
  decide +revert
#print axioms entry23
end Batch.R001247
