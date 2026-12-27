import Join56

open SnakeAllCrossings

/- In either normalized profile the excess is on axes 1 and/or 2.
   Axis zero therefore has seven changes in both surviving subcases. -/
theorem ofSeven (ex : ¬ CaseWitness 7) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H2 ∧
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1.H2 := by
  constructor <;> rintro ⟨p, ordered, _, counts, _, _⟩ <;>
    exact ex ((portable_cases 7).mpr ⟨0, p, ordered, counts 0⟩)

theorem allSixFromBanks (five : ¬ CaseWitness 5) (six : ¬ CaseWitness 6)
    (seven : ¬ CaseWitness 7) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H2 :=
  highWithForks (ofFive five).1 (ofFive five).2 (ofSix six).1 (ofSix six).2
    (ofSeven seven).1 (ofSeven seven).2

#check ofSeven
#print axioms ofSeven
#check allSixFromBanks
#print axioms allSixFromBanks
