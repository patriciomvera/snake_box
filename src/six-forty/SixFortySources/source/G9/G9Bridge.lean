import G9RRProof
namespace FortyBridge9
open Q7.Orbit001247 Higher.Glued Higher.Six CertG9 Higher.Forty
set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 8192
theorem linkRootsL {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 9] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)] d) : RootsL (model p d w) := ⟨linkRootsLL h c sub fit, linkRootsLR h c sub fit⟩
theorem linkRootsR {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 9] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)] d) : RootsR (model p d w) := ⟨linkRootsRL h c sub fit, linkRootsRR h c sub fit⟩
theorem linkRoots {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 9] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)] d) : Roots (model p d w) := ⟨linkRootsL h c sub fit, linkRootsR h c sub fit⟩
theorem of_refutation (refutes : ∀ f, Roots f → False) :
    Higher.Family.Done [0, 40, 48, 9] [(17, 24), (17, 57), (24, 55), (31, 55)] := by
  apply Higher.Family.doneOf (by decide +kernel) rfl
  intro p d w h e sub fit
  exact refutes _ (linkRoots h e sub fit)
#print axioms linkRoots
#print axioms of_refutation
