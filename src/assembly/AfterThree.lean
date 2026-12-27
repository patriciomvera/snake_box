import BoardTarget
import ThreeClosed

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1
open SnakeAllCrossings

theorem H2_of_other_cases (two : ¬ CaseWitness 2) (four : ¬ CaseWitness 4)
    (five : ¬ CaseWitness 5) (six : ¬ CaseWitness 6) (seven : ¬ CaseWitness 7) : H2 :=
  H2_of_exclusions two Q7Extend.three_crossings_impossible four five six seven

#check H2_of_other_cases
#print axioms H2_of_other_cases
end OMA.R_SnakeInBox_snake_small_dimensions_R1
