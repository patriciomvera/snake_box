import G9J0025
import G9RootProof
namespace Q7Direct.G9
open Q7Rup Wedge Higher Higher.Six Higher.Slack Higher.Glued Higher.Forty Q7Direct.G9Config
theorem refutes {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : crossings p=6) (sub : root ⊆ d)
    (fit : Higher.Family.Fits root pairs d) : False := by
  have good := Q7Direct.G9RootProof.sound h c sub fit
  have z := Q7Direct.G9A00408.sound good 0 (by decide)
  exact Q7Rup.refute z
theorem done : Higher.Family.Done root pairs := Higher.Family.doneOf (by decide) rfl refutes
end Q7Direct.G9
#print axioms Q7Direct.G9.done
