import Z333356Transfer
import Z333356Exclusion
namespace Batch333356.R333356
theorem donor (B : Nat → Prop) : Excluded [0, 31, 47, 48] B := by
  intro p a b c d e len ord sh hb hc hd _ eq
  exact Q7.Orbit333356.ordered_excluded p a b c d e len ord sh hb hc hd eq
theorem entry0 (B : Nat → Prop) : Excluded [0, 47, 31, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,5,4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,5,4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (donor B)
  decide +revert
#print axioms entry0
theorem entry1 (B : Nat → Prop) : Excluded [31, 0, 48, 47] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,4,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,4,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 31 false _ (donor B)
  decide +revert
#print axioms entry1
theorem entry2 (B : Nat → Prop) : Excluded [31, 48, 0, 47] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,5,4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,5,4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 47 false _ (donor B)
  decide +revert
#print axioms entry2
theorem entry3 (B : Nat → Prop) : Excluded [47, 0, 48, 31] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,5,4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,5,4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 31 false _ (donor B)
  decide +revert
#print axioms entry3
theorem entry4 (B : Nat → Prop) : Excluded [47, 48, 0, 31] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,4,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,4,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 47 false _ (donor B)
  decide +revert
#print axioms entry4
theorem entry5 (B : Nat → Prop) : Excluded [48, 31, 47, 0] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,5,4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,5,4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 false _ (donor B)
  decide +revert
#print axioms entry5
theorem entry6 (B : Nat → Prop) : Excluded [48, 47, 31, 0] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,4,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,4,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 false _ (donor B)
  decide +revert
#print axioms entry6
end Batch333356.R333356
