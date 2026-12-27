import R21RRRProof
namespace Bridge21
open Q7.Orbit001247 Higher.Glued Higher.Six CertR21
set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 8192
theorem linkRootsLL {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 12, 48, 21] ⊆ d) : RootsLL (model p d w) := ⟨linkRootsLLL h c sub, linkRootsLLR h c sub⟩
theorem linkRootsLR {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 12, 48, 21] ⊆ d) : RootsLR (model p d w) := ⟨linkRootsLRL h c sub, linkRootsLRR h c sub⟩
theorem linkRootsL {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 12, 48, 21] ⊆ d) : RootsL (model p d w) := ⟨linkRootsLL h c sub, linkRootsLR h c sub⟩
theorem linkRootsRL {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 12, 48, 21] ⊆ d) : RootsRL (model p d w) := ⟨linkRootsRLL h c sub, linkRootsRLR h c sub⟩
theorem linkRootsRR {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 12, 48, 21] ⊆ d) : RootsRR (model p d w) := ⟨linkRootsRRL h c sub, linkRootsRRR h c sub⟩
theorem linkRootsR {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 12, 48, 21] ⊆ d) : RootsR (model p d w) := ⟨linkRootsRL h c sub, linkRootsRR h c sub⟩
theorem linkRoots {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 12, 48, 21] ⊆ d) : Roots (model p d w) := ⟨linkRootsL h c sub, linkRootsR h c sub⟩
theorem witness {p : Path} (g : Good p) (e : Higher.crossings p = 6)
    (dbl : ∀ x ∈ [0, 12, 48, 21], Double p x) : ∃ f, Roots f := by
  obtain ⟨w,d,h⟩ := Higher.sheetOf g
  rw [e] at h
  have sub : [0, 12, 48, 21] ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  exact ⟨_,linkRoots h e sub⟩
theorem of_refutation (refutes : ∀ f, Roots f → False) : Higher.Banned 6 [0, 12, 48, 21] := by
  intro p g e dbl
  obtain ⟨f,h⟩ := witness g e dbl
  exact refutes f h
#print axioms linkRoots
#print axioms witness
#print axioms of_refutation
