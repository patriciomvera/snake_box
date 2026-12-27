import Reach61Final
import Squeeze5
namespace Higher

def nine := reduced5.take 9
theorem nineLength : nine.length = 9 ∧ nine.Nodup ∧
    reduced5 = nine ++ [[0,12,48,61]] := by decide

theorem restore5 (r : Left 5 nine [0,12,31,47,48]) : Left 5 reduced5 [0,12,31,47,48] := by
  intro d c has notOld
  obtain ⟨s,hs,sub⟩ := has
  rw [nineLength.2.2,List.mem_append,List.mem_singleton] at hs
  rcases hs with a|rfl
  · exact r d c ⟨s,a,sub⟩ notOld
  intro p g e dbl
  exact banFive61 p g e (fun x hx => dbl x (sub hx))

theorem after61 (base : Banned 5 [0,12,31,47,48]) (r : Left 5 nine [0,12,31,47,48]) :
    ¬ SnakeAllCrossings.CaseWitness 5 :=
  reduce5 base (squeeze5 base (restore5 r))
#print axioms nineLength
#print axioms restore5
#print axioms after61
