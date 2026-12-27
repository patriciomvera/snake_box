module
public import Residual
import BatchJoin
import BatchA
import BatchB1
import BatchB2
import BatchC
import BatchD
import BatchE1
import BatchE2
import BatchF1
import BatchF2
import BatchG

public theorem fiveTriangle : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 :=
  apply_fiveTriangle port1231 port1221 port127 port409 port40331 port40332 port40333 port40334 port40251 port40252 port40351 port40352 port40353 port40111 port40112 port407
#oma_guard proof fiveTriangle OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1
#print axioms fiveTriangle

public theorem fiveFork : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H2 :=
  apply_fiveFork port1231 port1221 port127 port409 port40331 port40332 port40333 port40334 port40251 port40252 port40351 port40352 port40353 port40111 port40112 port407
#oma_guard proof fiveFork OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H2
#print axioms fiveFork

public theorem fiveMinimum : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H1 :=
  OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.main fiveTriangle fiveFork fiveNoFork
#oma_guard proof fiveMinimum OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H1
#print axioms fiveMinimum
