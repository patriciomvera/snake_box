import G7RRRProof
namespace FortyBridge7
open Q7.Orbit001247 Higher.Glued Higher.Six CertG7 Higher.Forty
set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 8192
theorem linkRootsLL {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 7] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)] d) : RootsLL (model p d w) := ⟨linkRootsLLL h c sub fit, linkRootsLLR h c sub fit⟩
theorem linkRootsLR {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 7] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)] d) : RootsLR (model p d w) := ⟨linkRootsLRL h c sub fit, linkRootsLRR h c sub fit⟩
theorem linkRootsL {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 7] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)] d) : RootsL (model p d w) := ⟨linkRootsLL h c sub fit, linkRootsLR h c sub fit⟩
theorem linkRootsRL {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 7] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)] d) : RootsRL (model p d w) := ⟨linkRootsRLL h c sub fit, linkRootsRLR h c sub fit⟩
theorem linkRootsRR {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 7] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)] d) : RootsRR (model p d w) := ⟨linkRootsRRL h c sub fit, linkRootsRRR h c sub fit⟩
theorem linkRootsR {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 7] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)] d) : RootsR (model p d w) := ⟨linkRootsRL h c sub fit, linkRootsRR h c sub fit⟩
theorem linkRoots {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 7] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)] d) : Roots (model p d w) := ⟨linkRootsL h c sub fit, linkRootsR h c sub fit⟩
theorem of_refutation (refutes : ∀ f, Roots f → False) :
    Higher.Family.Done [0, 40, 48, 7] [(11, 13), (11, 19), (11, 24), (11, 31), (11, 33), (11, 35), (11, 36), (11, 47), (24, 31), (24, 59), (25, 31), (25, 33), (25, 34), (31, 33), (31, 47), (31, 59), (33, 34), (33, 38), (33, 62), (35, 37), (47, 55)] := by
  apply Higher.Family.doneOf (by decide +kernel) rfl
  intro p d w h e sub fit
  exact refutes _ (linkRoots h e sub fit)
#print axioms linkRoots
#print axioms of_refutation
