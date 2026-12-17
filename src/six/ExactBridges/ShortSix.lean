import Squeeze6
namespace Higher
def fiveSix := reduced6.take 5
theorem coverAfterPair (r21 : Banned 6 [0,12,48,21]) (r7 : Banned 6 [0,12,48,7])
    (rest : Left 6 fiveSix [0,31,11,40,12,48]) :
    Left 6 reduced6 [0,31,11,40,12,48] := by
  rintro d c ⟨r,hr,sub⟩ old
  have eq : reduced6 = fiveSix ++ [[0,12,48,7],[0,12,48,21]] := rfl
  rw [eq,List.mem_append,List.mem_cons,List.mem_singleton] at hr
  rcases hr with a | (rfl | rfl)
  · exact rest d c ⟨r,a,sub⟩ old
  · exact fun p g e dbl => r7 p g e (fun x hx => dbl x (sub hx))
  · exact fun p g e dbl => r21 p g e (fun x hx => dbl x (sub hx))
theorem open6AfterPair (r21 : Banned 6 [0,12,48,21]) (r7 : Banned 6 [0,12,48,7])
    (donor : Banned 6 [0,31,11,40,12,48]) (rest : Left 6 fiveSix [0,31,11,40,12,48]) :
    open6 := squeeze6 donor (coverAfterPair r21 r7 rest)
#print axioms open6AfterPair
