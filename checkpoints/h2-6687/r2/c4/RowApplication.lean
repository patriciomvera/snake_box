import RowCut
import Group
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.H1 := Q7.Orbit123457.projected_three_rows
#oma_guard proof OMA.solution OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.H1
#print axioms OMA.solution
theorem reducedFour (rest : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.H2) : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1.H3 := OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1.main OMA.solution rest
#check reducedFour
#print axioms reducedFour
