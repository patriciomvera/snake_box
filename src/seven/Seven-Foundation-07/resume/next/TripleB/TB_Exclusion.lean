import TB_Link
import TB_ZH7Refutation
open TBCertH7 Q7.TBOrbitH7 Higher
theorem Higher.banTightB : Higher.Banned 7 [0,3,63] := by
  intro p g e dbl
  obtain ⟨t,d,q⟩ := sheetOf g
  rw [e] at q
  have sub : ports ⊆ [0,3,63] := by intro x hx; exact hx
  have h : Physical d t p := ⟨g,q,e,fun x hx => dbl x (sub hx)⟩
  exact refutes (ext p d) (linkRoots h)
#check Higher.banTightB
#print axioms Higher.banTightB
