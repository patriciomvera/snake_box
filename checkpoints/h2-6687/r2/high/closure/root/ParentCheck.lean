module
public import PublicSlice
import ApiParent

public theorem fromMinimumClasses
    (lo : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H1)
    (hi : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H2) :
    OMA.R_SnakeInBox_snake_small_dimensions_R1.H2 :=
  parentFromMinimum lo hi
#oma_guard reduction fromMinimumClasses OMA.R_SnakeInBox_snake_small_dimensions_R1.H2 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H1 OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H2
#print axioms fromMinimumClasses
