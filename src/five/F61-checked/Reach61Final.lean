import Reach61Link
import Reach61Refutation
open Q7.FiveReach Higher
theorem Higher.banFive61 : Higher.Banned 5 [0,12,48,61] := by
  intro p g e dbl
  obtain ⟨t,d,q⟩ := sheetOf g
  rw [e] at q
  have sub : [0,12,48,61] ⊆ d := fun x hx => (q.ports x).mpr (dbl x hx)
  have sub3 : CertFive.ports ⊆ [0,12,48,61] := by decide
  have h : Physical d t p := ⟨g,q,e,fun x hx => dbl x (sub3 hx)⟩
  exact CertFive.refutes (Q7.FiveReach.total t p d) (linkRoots h sub)
#check Higher.banFive61
#print axioms Higher.banFive61
