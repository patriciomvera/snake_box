import Transfer
import Z12347Exclusion
namespace Batch.R012347
theorem donor (B : Nat → Prop) : Excluded [0, 42, 44, 48] B := by
  intro p a b c d e len ord sh hb hc hd _ eq
  exact Q7.Orbit012347.ordered_excluded p a b c d e len ord sh hb hc hd eq
theorem entry0 (B : Nat → Prop) : Excluded [0, 44, 42, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,2,1,3,4,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,2,1,3,4,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (donor B)
  decide +revert
#print axioms entry0
theorem entry1 (B : Nat → Prop) : Excluded [42, 0, 48, 44] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,5,4,3,2,1] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,5,4,3,2,1] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 42 false _ (donor B)
  decide +revert
#print axioms entry1
theorem entry2 (B : Nat → Prop) : Excluded [42, 48, 0, 44] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,4,5,3,2,1] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,5,4,3,1,2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 44 false _ (donor B)
  decide +revert
#print axioms entry2
theorem entry3 (B : Nat → Prop) : Excluded [44, 0, 48, 42] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,5,4,3,1,2] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,4,5,3,2,1] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 42 false _ (donor B)
  decide +revert
#print axioms entry3
theorem entry4 (B : Nat → Prop) : Excluded [44, 48, 0, 42] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,4,5,3,1,2] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,4,5,3,1,2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 44 false _ (donor B)
  decide +revert
#print axioms entry4
theorem entry5 (B : Nat → Prop) : Excluded [48, 42, 44, 0] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,5,4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,5,4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 false _ (donor B)
  decide +revert
#print axioms entry5
theorem entry6 (B : Nat → Prop) : Excluded [48, 44, 42, 0] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,2,1,3,5,4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,2,1,3,5,4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 false _ (donor B)
  decide +revert
#print axioms entry6
theorem entry7 (B : Nat → Prop) : Excluded [0, 28, 26, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,4,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,4,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 true _ (donor B)
  decide +revert
#print axioms entry7
end Batch.R012347
