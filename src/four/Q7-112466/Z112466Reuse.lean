import Z112466Transfer
import Z112466Exclusion
namespace Batch112466.R112466
theorem donor (B : Nat → Prop) : Excluded [0, 3, 52, 56] B := by
  intro p a b c d e len ord sh hb hc hd _ eq
  exact Q7.Orbit112466.ordered_excluded p a b c d e len ord sh hb hc hd eq
theorem entry0 (B : Nat → Prop) : Excluded [0, 3, 56, 52] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,3,2,4,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,3,2,4,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 false _ (donor B)
  decide +revert
#print axioms entry0
theorem entry1 (B : Nat → Prop) : Excluded [52, 56, 3, 0] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,3,2,4,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,3,2,4,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 true _ (donor B)
  decide +revert
#print axioms entry1
theorem entry2 (B : Nat → Prop) : Excluded [56, 52, 3, 0] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,4,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,4,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 0 true _ (donor B)
  decide +revert
#print axioms entry2
theorem entry3 (B : Nat → Prop) : Excluded [0, 12, 59, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,4,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,4,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (donor B)
  decide +revert
#print axioms entry3
end Batch112466.R112466
