import Z123555Transfer
import Z123555Exclusion
namespace Batch123555.R123555
theorem donor (B : Nat → Prop) : Excluded [0, 61, 6, 56] B := by
  intro p a b c d e len ord sh hb hc hd _ eq
  exact Q7.Orbit123555.ordered_excluded p a b c d e len ord sh hb hc hd eq
theorem entry0 (B : Nat → Prop) : Excluded [56, 6, 61, 0] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1,0,2,3,4,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1,0,2,3,4,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 false _ (donor B)
  decide +revert
#print axioms entry0
theorem entry1 (B : Nat → Prop) : Excluded [0, 62, 5, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,4,5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0,1,2,3,4,5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (donor B)
  decide +revert
#print axioms entry1
end Batch123555.R123555
