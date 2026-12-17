import Link
import ZH7Refutation
open CertH7 Q7.OrbitH7 Higher
theorem Higher.banTightTriple : Higher.Banned 7 [6,40,48] := by
  intro p g e dbl
  obtain ⟨t,d,q⟩ := sheetOf g
  rw [e] at q
  have sub : ports ⊆ [6,40,48] := by intro x hx; exact hx
  have h : Physical d t p := ⟨g,q,e,fun x hx => dbl x (sub hx)⟩
  exact refutes (ext p d) (linkRoots h)
#check Higher.banTightTriple
#print axioms Higher.banTightTriple
