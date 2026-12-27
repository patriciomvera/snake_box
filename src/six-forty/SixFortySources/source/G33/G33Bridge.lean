import G33RRRProof
namespace FortyBridge33
open Q7.Orbit001247 Higher.Glued Higher.Six CertG33 Higher.Forty
set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 8192
theorem linkRootsLL {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 33] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)] d) : RootsLL (model p d w) := ⟨linkRootsLLL h c sub fit, linkRootsLLR h c sub fit⟩
theorem linkRootsLR {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 33] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)] d) : RootsLR (model p d w) := ⟨linkRootsLRL h c sub fit, linkRootsLRR h c sub fit⟩
theorem linkRootsL {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 33] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)] d) : RootsL (model p d w) := ⟨linkRootsLL h c sub fit, linkRootsLR h c sub fit⟩
theorem linkRootsRL {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 33] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)] d) : RootsRL (model p d w) := ⟨linkRootsRLL h c sub fit, linkRootsRLR h c sub fit⟩
theorem linkRootsRR {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 33] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)] d) : RootsRR (model p d w) := ⟨linkRootsRRL h c sub fit, linkRootsRRR h c sub fit⟩
theorem linkRootsR {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 33] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)] d) : RootsR (model p d w) := ⟨linkRootsRL h c sub fit, linkRootsRR h c sub fit⟩
theorem linkRoots {p : Path} {d w : List Nat} (h : Higher.Sheet p 6 w d) (c : Higher.crossings p = 6) (sub : [0, 40, 48, 33] ⊆ d) (fit : Higher.Family.Fits [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)] d) : Roots (model p d w) := ⟨linkRootsL h c sub fit, linkRootsR h c sub fit⟩
theorem of_refutation (refutes : ∀ f, Roots f → False) :
    Higher.Family.Done [0, 40, 48, 33] [(31, 34), (31, 38), (34, 36)] := by
  apply Higher.Family.doneOf (by decide +kernel) rfl
  intro p d w h e sub fit
  exact refutes _ (linkRoots h e sub fit)
#print axioms linkRoots
#print axioms of_refutation
