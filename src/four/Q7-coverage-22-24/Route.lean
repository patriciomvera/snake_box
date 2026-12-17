import CensusFacing
namespace Census
open Batch
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
def canonical : List (List Nat) := [[0, 24, 40, 48], [0, 36, 40, 48], [0, 20, 40, 48], [0, 12, 40, 48], [0, 40, 12, 48], [0, 60, 12, 48], [0, 28, 44, 48], [0, 12, 60, 48], [0, 28, 36, 56], [0, 12, 52, 56], [0, 40, 48, 60], [0, 12, 48, 60], [0, 42, 44, 48], [0, 26, 44, 48], [0, 50, 36, 56], [0, 34, 52, 56], [0, 26, 36, 56], [0, 10, 52, 56], [0, 14, 44, 48], [0, 22, 36, 56], [0, 6, 52, 56], [0, 44, 14, 48], [0, 52, 6, 56], [0, 20, 38, 56], [0, 62, 14, 48], [0, 14, 62, 48], [0, 62, 6, 56], [0, 30, 38, 56], [0, 14, 54, 56], [0, 6, 62, 56], [0, 42, 50, 60], [0, 14, 50, 60], [0, 44, 48, 62], [0, 36, 56, 62], [0, 14, 48, 62], [0, 6, 56, 62], [0, 35, 44, 48], [0, 19, 44, 48], [0, 11, 44, 48], [0, 35, 36, 56], [0, 19, 36, 56], [0, 3, 52, 56], [0, 7, 36, 56], [0, 41, 14, 48], [0, 33, 38, 56], [0, 49, 6, 56], [0, 17, 38, 56], [0, 13, 14, 48], [0, 61, 14, 48], [0, 13, 62, 48], [0, 37, 6, 56], [0, 5, 38, 56], [0, 53, 38, 56], [0, 37, 54, 56], [0, 61, 6, 56], [0, 29, 38, 56], [0, 13, 54, 56], [0, 5, 62, 56], [0, 49, 50, 60], [0, 41, 50, 60], [0, 13, 50, 60], [0, 47, 14, 48], [0, 55, 6, 56], [0, 23, 38, 56], [0, 7, 54, 56], [0, 35, 50, 60], [0, 11, 50, 60], [0, 41, 48, 62], [0, 33, 56, 62], [0, 13, 48, 62], [0, 5, 56, 62], [0, 44, 47, 48], [0, 28, 47, 48], [0, 36, 7, 56], [0, 52, 39, 56], [0, 36, 55, 56], [0, 28, 39, 56], [0, 12, 55, 56], [0, 14, 47, 48], [0, 54, 7, 56], [0, 22, 39, 56], [0, 6, 55, 56], [0, 50, 35, 60], [0, 26, 35, 60], [0, 56, 33, 62], [0, 40, 49, 62], [0, 28, 33, 62], [0, 12, 49, 62], [0, 31, 47, 48], [0, 63, 7, 56], [0, 31, 39, 56], [0, 15, 55, 56], [0, 7, 63, 56], [0, 19, 35, 60], [0, 59, 35, 60], [0, 35, 59, 60], [0, 31, 35, 60], [0, 7, 59, 60], [0, 25, 33, 62], [0, 9, 49, 62], [0, 61, 33, 62], [0, 45, 49, 62], [0, 37, 57, 62], [0, 33, 61, 62], [0, 31, 33, 62], [0, 15, 49, 62], [0, 7, 57, 62], [0, 3, 61, 62], [0, 52, 56, 63], [0, 38, 56, 63], [0, 7, 56, 63]]
def residual : List (List Nat) := [[0, 24, 40, 48], [0, 20, 40, 48], [0, 12, 40, 48], [0, 40, 12, 48], [0, 60, 12, 48], [0, 12, 60, 48], [0, 40, 48, 60], [0, 12, 48, 60], [0, 26, 44, 48], [0, 22, 36, 56], [0, 20, 38, 56], [0, 30, 38, 56], [0, 14, 54, 56], [0, 42, 50, 60], [0, 14, 50, 60], [0, 35, 44, 48], [0, 19, 44, 48], [0, 11, 44, 48], [0, 35, 36, 56], [0, 19, 36, 56], [0, 7, 36, 56], [0, 41, 14, 48], [0, 33, 38, 56], [0, 17, 38, 56], [0, 61, 14, 48], [0, 13, 62, 48], [0, 37, 6, 56], [0, 5, 38, 56], [0, 53, 38, 56], [0, 37, 54, 56], [0, 29, 38, 56], [0, 13, 54, 56], [0, 49, 50, 60], [0, 41, 50, 60], [0, 13, 50, 60], [0, 55, 6, 56], [0, 23, 38, 56], [0, 7, 54, 56], [0, 35, 50, 60], [0, 11, 50, 60], [0, 41, 48, 62], [0, 13, 48, 62], [0, 28, 47, 48], [0, 36, 7, 56], [0, 52, 39, 56], [0, 36, 55, 56], [0, 28, 39, 56], [0, 12, 55, 56], [0, 54, 7, 56], [0, 22, 39, 56], [0, 6, 55, 56], [0, 50, 35, 60], [0, 26, 35, 60], [0, 40, 49, 62], [0, 12, 49, 62], [0, 63, 7, 56], [0, 31, 39, 56], [0, 15, 55, 56], [0, 7, 63, 56], [0, 19, 35, 60], [0, 59, 35, 60], [0, 35, 59, 60], [0, 31, 35, 60], [0, 7, 59, 60], [0, 25, 33, 62], [0, 9, 49, 62], [0, 45, 49, 62], [0, 37, 57, 62], [0, 15, 49, 62], [0, 7, 57, 62], [0, 52, 56, 63], [0, 38, 56, 63], [0, 7, 56, 63]]
def sealed : List (List Nat) := [[0, 36, 40, 48], [0, 28, 44, 48], [0, 28, 36, 56], [0, 12, 52, 56], [0, 42, 44, 48], [0, 50, 36, 56], [0, 34, 52, 56], [0, 26, 36, 56], [0, 10, 52, 56], [0, 14, 44, 48], [0, 62, 44, 48], [0, 6, 52, 56], [0, 62, 36, 56], [0, 44, 14, 48], [0, 44, 62, 48], [0, 52, 6, 56], [0, 36, 62, 56], [0, 62, 14, 48], [0, 14, 62, 48], [0, 62, 6, 56], [0, 6, 62, 56], [0, 44, 48, 62], [0, 36, 56, 62], [0, 14, 48, 62], [0, 6, 56, 62], [0, 3, 52, 56], [0, 59, 36, 56], [0, 47, 44, 48], [0, 49, 6, 56], [0, 33, 62, 56], [0, 13, 14, 48], [0, 61, 62, 48], [0, 61, 6, 56], [0, 5, 62, 56], [0, 47, 14, 48], [0, 47, 62, 48], [0, 33, 56, 62], [0, 61, 48, 62], [0, 5, 56, 62], [0, 47, 48, 62], [0, 44, 47, 48], [0, 14, 47, 48], [0, 62, 47, 48], [0, 56, 33, 62], [0, 28, 33, 62], [0, 48, 61, 62], [0, 34, 61, 62], [0, 31, 47, 48], [0, 61, 33, 62], [0, 33, 61, 62], [0, 31, 33, 62], [0, 3, 61, 62]]
def redirects : List (List Nat) := [[0, 60, 40, 48], [0, 40, 60, 48], [0, 62, 44, 48], [0, 62, 36, 56], [0, 46, 52, 56], [0, 44, 62, 48], [0, 44, 54, 56], [0, 36, 62, 56], [0, 59, 44, 48], [0, 51, 52, 56], [0, 59, 36, 56], [0, 43, 52, 56], [0, 47, 44, 48], [0, 31, 44, 48], [0, 55, 36, 56], [0, 39, 52, 56], [0, 31, 36, 56], [0, 15, 52, 56], [0, 63, 52, 56], [0, 41, 62, 48], [0, 49, 54, 56], [0, 41, 54, 56], [0, 33, 62, 56], [0, 61, 62, 48], [0, 61, 54, 56], [0, 53, 62, 56], [0, 47, 62, 48], [0, 63, 38, 56], [0, 47, 54, 56], [0, 39, 62, 56], [0, 59, 50, 60], [0, 47, 50, 60], [0, 61, 48, 62], [0, 53, 56, 62], [0, 47, 48, 62], [0, 39, 56, 62], [0, 52, 63, 56], [0, 62, 47, 48], [0, 62, 39, 56], [0, 46, 55, 56], [0, 38, 63, 56], [0, 50, 59, 60], [0, 38, 59, 60], [0, 52, 57, 62], [0, 48, 61, 62], [0, 38, 57, 62], [0, 34, 61, 62], [0, 55, 59, 60], [0, 55, 57, 62], [0, 51, 61, 62]]

theorem ledger :
    (retained.filter (fun u => !redirects.contains u) = canonical) ∧
    (canonical.filter (fun u => !sealed.contains u) = residual) ∧
    (retained.filter (fun u => sealed.contains u) = sealed) ∧
    (retained.filter (fun u => redirects.contains u) = redirects) ∧
    canonical.length = 111 ∧ sealed.length = 52 ∧
    (canonical.filter sealed.contains).length = 38 ∧ residual.length = 73 ∧
    residual.Nodup := by decide +kernel

theorem consAll {P : List Nat → Prop} {x : List Nat} {xs : List (List Nat)}
    (a : P x) (b : ∀ u ∈ xs, P u) : ∀ u ∈ x :: xs, P u := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|g
  · exact a
  · exact b _ g

theorem rev0_60_40_48 (B : Nat → Prop) (h0 : Excluded [0, 40, 12, 48] B) : Excluded [0, 60, 40, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 true _ (h0)
  decide +revert
theorem go0_60_40_48 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 60, 40, 48] B :=
  rev0_60_40_48 B (h _ (by decide))
theorem rev0_40_60_48 (B : Nat → Prop) (h0 : Excluded [0, 12, 40, 48] B) : Excluded [0, 40, 60, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 true _ (h0)
  decide +revert
theorem go0_40_60_48 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 40, 60, 48] B :=
  rev0_40_60_48 B (h _ (by decide))
theorem rev0_62_44_48 (B : Nat → Prop) (h0 : Excluded [0, 44, 14, 48] B) : Excluded [0, 62, 44, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 true _ (h0)
  decide +revert
theorem go0_62_44_48 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 62, 44, 48] B :=
  rev0_62_44_48 B (h _ (by decide))
theorem rev0_62_36_56 (B : Nat → Prop) (h0 : Excluded [0, 52, 6, 56] B) : Excluded [0, 62, 36, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_62_36_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 62, 36, 56] B :=
  rev0_62_36_56 B (h _ (by decide))
theorem rev0_46_52_56 (B : Nat → Prop) (h0 : Excluded [0, 20, 38, 56] B) : Excluded [0, 46, 52, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_46_52_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 46, 52, 56] B :=
  rev0_46_52_56 B (h _ (by decide))
theorem rev0_44_62_48 (B : Nat → Prop) (h0 : Excluded [0, 14, 44, 48] B) : Excluded [0, 44, 62, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 true _ (h0)
  decide +revert
theorem go0_44_62_48 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 44, 62, 48] B :=
  rev0_44_62_48 B (h _ (by decide))
theorem rev0_44_54_56 (B : Nat → Prop) (h0 : Excluded [0, 22, 36, 56] B) : Excluded [0, 44, 54, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_44_54_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 44, 54, 56] B :=
  rev0_44_54_56 B (h _ (by decide))
theorem rev0_36_62_56 (B : Nat → Prop) (h0 : Excluded [0, 6, 52, 56] B) : Excluded [0, 36, 62, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_36_62_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 36, 62, 56] B :=
  rev0_36_62_56 B (h _ (by decide))
theorem rev0_59_44_48 (B : Nat → Prop) (h0 : Excluded [0, 41, 14, 48] B) : Excluded [0, 59, 44, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([2, 0, 1, 3, 5, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 2, 0, 3, 5, 4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 true _ (h0)
  decide +revert
theorem go0_59_44_48 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 59, 44, 48] B :=
  rev0_59_44_48 B (h _ (by decide))
theorem rev0_51_52_56 (B : Nat → Prop) (h0 : Excluded [0, 33, 38, 56] B) : Excluded [0, 51, 52, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_51_52_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 51, 52, 56] B :=
  rev0_51_52_56 B (h _ (by decide))
theorem rev0_59_36_56 (B : Nat → Prop) (h0 : Excluded [0, 49, 6, 56] B) : Excluded [0, 59, 36, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 2, 0, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_59_36_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 59, 36, 56] B :=
  rev0_59_36_56 B (h _ (by decide))
theorem rev0_43_52_56 (B : Nat → Prop) (h0 : Excluded [0, 17, 38, 56] B) : Excluded [0, 43, 52, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 2, 0, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_43_52_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 43, 52, 56] B :=
  rev0_43_52_56 B (h _ (by decide))
theorem rev0_47_44_48 (B : Nat → Prop) (h0 : Excluded [0, 44, 47, 48] B) : Excluded [0, 47, 44, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 true _ (h0)
  decide +revert
theorem go0_47_44_48 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 47, 44, 48] B :=
  rev0_47_44_48 B (h _ (by decide))
theorem rev0_31_44_48 (B : Nat → Prop) (h0 : Excluded [0, 28, 47, 48] B) : Excluded [0, 31, 44, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 true _ (h0)
  decide +revert
theorem go0_31_44_48 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 31, 44, 48] B :=
  rev0_31_44_48 B (h _ (by decide))
theorem rev0_55_36_56 (B : Nat → Prop) (h0 : Excluded [0, 52, 39, 56] B) : Excluded [0, 55, 36, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_55_36_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 55, 36, 56] B :=
  rev0_55_36_56 B (h _ (by decide))
theorem rev0_39_52_56 (B : Nat → Prop) (h0 : Excluded [0, 36, 55, 56] B) : Excluded [0, 39, 52, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 4, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_39_52_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 39, 52, 56] B :=
  rev0_39_52_56 B (h _ (by decide))
theorem rev0_31_36_56 (B : Nat → Prop) (h0 : Excluded [0, 28, 39, 56] B) : Excluded [0, 31, 36, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_31_36_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 31, 36, 56] B :=
  rev0_31_36_56 B (h _ (by decide))
theorem rev0_15_52_56 (B : Nat → Prop) (h0 : Excluded [0, 12, 55, 56] B) : Excluded [0, 15, 52, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 4, 5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_15_52_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 15, 52, 56] B :=
  rev0_15_52_56 B (h _ (by decide))
theorem rev0_63_52_56 (B : Nat → Prop) (h0 : Excluded [0, 36, 7, 56] B) : Excluded [0, 63, 52, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_63_52_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 63, 52, 56] B :=
  rev0_63_52_56 B (h _ (by decide))
theorem rev0_41_62_48 (B : Nat → Prop) (h0 : Excluded [0, 11, 44, 48] B) : Excluded [0, 41, 62, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 2, 0, 3, 5, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([2, 0, 1, 3, 5, 4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 true _ (h0)
  decide +revert
theorem go0_41_62_48 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 41, 62, 48] B :=
  rev0_41_62_48 B (h _ (by decide))
theorem rev0_49_54_56 (B : Nat → Prop) (h0 : Excluded [0, 35, 36, 56] B) : Excluded [0, 49, 54, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 2, 0, 4, 5, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([2, 0, 1, 5, 3, 4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_49_54_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 49, 54, 56] B :=
  rev0_49_54_56 B (h _ (by decide))
theorem rev0_41_54_56 (B : Nat → Prop) (h0 : Excluded [0, 19, 36, 56] B) : Excluded [0, 41, 54, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_41_54_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 41, 54, 56] B :=
  rev0_41_54_56 B (h _ (by decide))
theorem rev0_33_62_56 (B : Nat → Prop) (h0 : Excluded [0, 3, 52, 56] B) : Excluded [0, 33, 62, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 2, 0, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([2, 0, 1, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_33_62_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 33, 62, 56] B :=
  rev0_33_62_56 B (h _ (by decide))
theorem rev0_61_62_48 (B : Nat → Prop) (h0 : Excluded [0, 13, 14, 48] B) : Excluded [0, 61, 62, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 0, 2, 3, 4, 5] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 true _ (h0)
  decide +revert
theorem go0_61_62_48 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 61, 62, 48] B :=
  rev0_61_62_48 B (h _ (by decide))
theorem rev0_61_54_56 (B : Nat → Prop) (h0 : Excluded [0, 37, 6, 56] B) : Excluded [0, 61, 54, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 0, 2, 4, 5, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_61_54_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 61, 54, 56] B :=
  rev0_61_54_56 B (h _ (by decide))
theorem rev0_53_62_56 (B : Nat → Prop) (h0 : Excluded [0, 5, 38, 56] B) : Excluded [0, 53, 62, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 0, 2, 4, 5, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([1, 0, 2, 5, 3, 4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_53_62_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 53, 62, 56] B :=
  rev0_53_62_56 B (h _ (by decide))
theorem rev0_47_62_48 (B : Nat → Prop) (h0 : Excluded [0, 14, 47, 48] B) : Excluded [0, 47, 62, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 true _ (h0)
  decide +revert
theorem go0_47_62_48 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 47, 62, 48] B :=
  rev0_47_62_48 B (h _ (by decide))
theorem rev0_63_38_56 (B : Nat → Prop) (h0 : Excluded [0, 54, 7, 56] B) : Excluded [0, 63, 38, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_63_38_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 63, 38, 56] B :=
  rev0_63_38_56 B (h _ (by decide))
theorem rev0_47_54_56 (B : Nat → Prop) (h0 : Excluded [0, 22, 39, 56] B) : Excluded [0, 47, 54, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_47_54_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 47, 54, 56] B :=
  rev0_47_54_56 B (h _ (by decide))
theorem rev0_39_62_56 (B : Nat → Prop) (h0 : Excluded [0, 6, 55, 56] B) : Excluded [0, 39, 62, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_39_62_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 39, 62, 56] B :=
  rev0_39_62_56 B (h _ (by decide))
theorem rev0_59_50_60 (B : Nat → Prop) (h0 : Excluded [0, 50, 35, 60] B) : Excluded [0, 59, 50, 60] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 4, 5, 3, 2] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 5, 4, 2, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 60 true _ (h0)
  decide +revert
theorem go0_59_50_60 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 59, 50, 60] B :=
  rev0_59_50_60 B (h _ (by decide))
theorem rev0_47_50_60 (B : Nat → Prop) (h0 : Excluded [0, 26, 35, 60] B) : Excluded [0, 47, 50, 60] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 5, 2, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 3, 4, 5, 2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 60 true _ (h0)
  decide +revert
theorem go0_47_50_60 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 47, 50, 60] B :=
  rev0_47_50_60 B (h _ (by decide))
theorem rev0_61_48_62 (B : Nat → Prop) (h0 : Excluded [0, 56, 33, 62] B) : Excluded [0, 61, 48, 62] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 4, 5, 2, 3, 1] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 5, 3, 4, 1, 2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 62 true _ (h0)
  decide +revert
theorem go0_61_48_62 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 61, 48, 62] B :=
  rev0_61_48_62 B (h _ (by decide))
theorem rev0_53_56_62 (B : Nat → Prop) (h0 : Excluded [0, 40, 49, 62] B) : Excluded [0, 53, 56, 62] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 4, 5, 2, 3, 1] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 5, 3, 4, 1, 2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 62 true _ (h0)
  decide +revert
theorem go0_53_56_62 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 53, 56, 62] B :=
  rev0_53_56_62 B (h _ (by decide))
theorem rev0_47_48_62 (B : Nat → Prop) (h0 : Excluded [0, 28, 33, 62] B) : Excluded [0, 47, 48, 62] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 5, 1, 2, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 2, 3, 4, 5, 1] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 62 true _ (h0)
  decide +revert
theorem go0_47_48_62 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 47, 48, 62] B :=
  rev0_47_48_62 B (h _ (by decide))
theorem rev0_39_56_62 (B : Nat → Prop) (h0 : Excluded [0, 12, 49, 62] B) : Excluded [0, 39, 56, 62] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 5, 1, 2, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 2, 3, 4, 5, 1] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 62 true _ (h0)
  decide +revert
theorem go0_39_56_62 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 39, 56, 62] B :=
  rev0_39_56_62 B (h _ (by decide))
theorem rev0_52_63_56 (B : Nat → Prop) (h0 : Excluded [0, 7, 36, 56] B) : Excluded [0, 52, 63, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_52_63_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 52, 63, 56] B :=
  rev0_52_63_56 B (h _ (by decide))
theorem rev0_62_47_48 (B : Nat → Prop) (h0 : Excluded [0, 47, 14, 48] B) : Excluded [0, 62, 47, 48] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 3, 5, 4] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 48 true _ (h0)
  decide +revert
theorem go0_62_47_48 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 62, 47, 48] B :=
  rev0_62_47_48 B (h _ (by decide))
theorem rev0_62_39_56 (B : Nat → Prop) (h0 : Excluded [0, 55, 6, 56] B) : Excluded [0, 62, 39, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_62_39_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 62, 39, 56] B :=
  rev0_62_39_56 B (h _ (by decide))
theorem rev0_46_55_56 (B : Nat → Prop) (h0 : Excluded [0, 23, 38, 56] B) : Excluded [0, 46, 55, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_46_55_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 46, 55, 56] B :=
  rev0_46_55_56 B (h _ (by decide))
theorem rev0_38_63_56 (B : Nat → Prop) (h0 : Excluded [0, 7, 54, 56] B) : Excluded [0, 38, 63, 56] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 5, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 2, 4, 5, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 56 true _ (h0)
  decide +revert
theorem go0_38_63_56 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 38, 63, 56] B :=
  rev0_38_63_56 B (h _ (by decide))
theorem rev0_50_59_60 (B : Nat → Prop) (h0 : Excluded [0, 35, 50, 60] B) : Excluded [0, 50, 59, 60] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 4, 5, 3, 2] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 5, 4, 2, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 60 true _ (h0)
  decide +revert
theorem go0_50_59_60 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 50, 59, 60] B :=
  rev0_50_59_60 B (h _ (by decide))
theorem rev0_38_59_60 (B : Nat → Prop) (h0 : Excluded [0, 11, 50, 60] B) : Excluded [0, 38, 59, 60] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 5, 2, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 3, 4, 5, 2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 60 true _ (h0)
  decide +revert
theorem go0_38_59_60 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 38, 59, 60] B :=
  rev0_38_59_60 B (h _ (by decide))
theorem rev0_52_57_62 (B : Nat → Prop) (h0 : Excluded [0, 41, 48, 62] B) : Excluded [0, 52, 57, 62] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 4, 5, 2, 3, 1] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 5, 3, 4, 1, 2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 62 true _ (h0)
  decide +revert
theorem go0_52_57_62 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 52, 57, 62] B :=
  rev0_52_57_62 B (h _ (by decide))
theorem rev0_48_61_62 (B : Nat → Prop) (h0 : Excluded [0, 33, 56, 62] B) : Excluded [0, 48, 61, 62] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 4, 5, 2, 3, 1] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 5, 3, 4, 1, 2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 62 true _ (h0)
  decide +revert
theorem go0_48_61_62 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 48, 61, 62] B :=
  rev0_48_61_62 B (h _ (by decide))
theorem rev0_38_57_62 (B : Nat → Prop) (h0 : Excluded [0, 13, 48, 62] B) : Excluded [0, 38, 57, 62] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 5, 1, 2, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 2, 3, 4, 5, 1] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 62 true _ (h0)
  decide +revert
theorem go0_38_57_62 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 38, 57, 62] B :=
  rev0_38_57_62 B (h _ (by decide))
theorem rev0_34_61_62 (B : Nat → Prop) (h0 : Excluded [0, 5, 56, 62] B) : Excluded [0, 34, 61, 62] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 5, 1, 2, 3, 4] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 2, 3, 4, 5, 1] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 62 true _ (h0)
  decide +revert
theorem go0_34_61_62 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 34, 61, 62] B :=
  rev0_34_61_62 B (h _ (by decide))
theorem rev0_55_59_60 (B : Nat → Prop) (h0 : Excluded [0, 19, 35, 60] B) : Excluded [0, 55, 59, 60] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 1, 4, 5, 2, 3] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 60 true _ (h0)
  decide +revert
theorem go0_55_59_60 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 55, 59, 60] B :=
  rev0_55_59_60 B (h _ (by decide))
theorem rev0_55_57_62 (B : Nat → Prop) (h0 : Excluded [0, 25, 33, 62] B) : Excluded [0, 55, 57, 62] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 3, 4, 5, 1, 2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 62 true _ (h0)
  decide +revert
theorem go0_55_57_62 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 55, 57, 62] B :=
  rev0_55_57_62 B (h _ (by decide))
theorem rev0_51_61_62 (B : Nat → Prop) (h0 : Excluded [0, 9, 49, 62] B) : Excluded [0, 51, 61, 62] B := by
  let p : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 4, 5, 1, 2, 3] : List (Fin 6))[i.val]!)
  let q : Fin 6 → Fin 6 := (fun i : Fin 6 => ([0, 3, 4, 5, 1, 2] : List (Fin 6))[i.val]!)
  have h : ∀ i, q (p i) = i := by decide +revert
  have k : ∀ i, p (q i) = i := by decide +revert
  apply Batch.transfer p (fun i j e => by rw [←h i,←h j,e]) (fun i => ⟨q i,k i⟩) 62 true _ (h0)
  decide +revert
theorem go0_51_61_62 (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) : Excluded [0, 51, 61, 62] B :=
  rev0_51_61_62 B (h _ (by decide))
theorem redirect (B : Nat → Prop) (h : ∀ v ∈ canonical, Excluded v B) :
    ∀ u ∈ redirects, Excluded u B := by
  exact (consAll (go0_60_40_48 B h) (consAll (go0_40_60_48 B h) (consAll (go0_62_44_48 B h) (consAll (go0_62_36_56 B h) (consAll (go0_46_52_56 B h) (consAll (go0_44_62_48 B h) (consAll (go0_44_54_56 B h) (consAll (go0_36_62_56 B h) (consAll (go0_59_44_48 B h) (consAll (go0_51_52_56 B h) (consAll (go0_59_36_56 B h) (consAll (go0_43_52_56 B h) (consAll (go0_47_44_48 B h) (consAll (go0_31_44_48 B h) (consAll (go0_55_36_56 B h) (consAll (go0_39_52_56 B h) (consAll (go0_31_36_56 B h) (consAll (go0_15_52_56 B h) (consAll (go0_63_52_56 B h) (consAll (go0_41_62_48 B h) (consAll (go0_49_54_56 B h) (consAll (go0_41_54_56 B h) (consAll (go0_33_62_56 B h) (consAll (go0_61_62_48 B h) (consAll (go0_61_54_56 B h) (consAll (go0_53_62_56 B h) (consAll (go0_47_62_48 B h) (consAll (go0_63_38_56 B h) (consAll (go0_47_54_56 B h) (consAll (go0_39_62_56 B h) (consAll (go0_59_50_60 B h) (consAll (go0_47_50_60 B h) (consAll (go0_61_48_62 B h) (consAll (go0_53_56_62 B h) (consAll (go0_47_48_62 B h) (consAll (go0_39_56_62 B h) (consAll (go0_52_63_56 B h) (consAll (go0_62_47_48 B h) (consAll (go0_62_39_56 B h) (consAll (go0_46_55_56 B h) (consAll (go0_38_63_56 B h) (consAll (go0_50_59_60 B h) (consAll (go0_38_59_60 B h) (consAll (go0_52_57_62 B h) (consAll (go0_48_61_62 B h) (consAll (go0_38_57_62 B h) (consAll (go0_34_61_62 B h) (consAll (go0_55_59_60 B h) (consAll (go0_55_57_62 B h) (consAll (go0_51_61_62 B h) (by simp)))))))))))))))))))))))))))))))))))))))))))))))))))
theorem route (B : Nat → Prop) (s : ∀ u ∈ sealed, Excluded u B)
    (h : ∀ v ∈ residual, Excluded v B) : ∀ u ∈ retained, Excluded u B := by
  have c : ∀ v ∈ canonical, Excluded v B := by
    intro v hv
    by_cases hit : v ∈ sealed
    · exact s _ hit
    apply h
    rw [←ledger.2.1,List.mem_filter]
    simp [hv,hit]
  intro u hu
  by_cases hit : u ∈ redirects
  · exact redirect B c _ hit
  apply c
  rw [←ledger.1,List.mem_filter]
  simp [hu,hit]
#print axioms ledger
#print axioms route
