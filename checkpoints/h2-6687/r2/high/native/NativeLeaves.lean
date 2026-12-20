import AxisAdapter
import Children
open SnakeAllCrossings

namespace Modular
theorem five (ex : ¬ CaseWitness 5) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H1 := by
  rintro ⟨p, ordered, _, _, e⟩
  exact ex ((portable_cases 5).mpr ⟨0, p, ordered, e⟩)
theorem six (ex : ¬ CaseWitness 6) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H2 := by
  rintro ⟨p, ordered, _, _, e⟩
  exact ex ((portable_cases 6).mpr ⟨0, p, ordered, e⟩)
theorem seven (ex : ¬ CaseWitness 7) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H3 := by
  rintro ⟨p, ordered, _, _, e, _⟩
  exact ex ((portable_cases 7).mpr ⟨0, p, ordered, e⟩)
theorem combine (x : ¬ CaseWitness 5) (y : ¬ CaseWitness 6) (z : ¬ CaseWitness 7) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H2 :=
  OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.main (five x) (six y) (seven z)
theorem same (x : ¬ CaseWitness 5) (y : ¬ CaseWitness 6) (z : ¬ CaseWitness 7) :
    combine x y z = AxisAdapter.high x y z := rfl
end Modular

#print axioms Modular.five
#print axioms Modular.six
#print axioms Modular.seven
#print axioms Modular.combine
#print axioms Modular.same
