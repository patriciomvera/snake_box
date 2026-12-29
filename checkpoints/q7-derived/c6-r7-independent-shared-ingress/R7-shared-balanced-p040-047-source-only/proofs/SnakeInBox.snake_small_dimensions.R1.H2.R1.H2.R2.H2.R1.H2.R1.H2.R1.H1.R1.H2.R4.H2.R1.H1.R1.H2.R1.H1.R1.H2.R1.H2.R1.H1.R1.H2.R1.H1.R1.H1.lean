import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f h i hi
  by_cases he : i < 7817
  · exact h i he
  · have eqi : i = 7817 := by omega
    subst i
    have hua := h 4297 (by decide)
    have hvb := h 7530 (by decide)
    have ea : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (4297) = 0x100100000000000000000000000000001001000000000000000000 := by rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]; decide +kernel
    have eb : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (7530) = 0x2002110001a20101004002004010012102400202001001000020000000400080 := by rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]; decide +kernel
    rw [ea] at hua
    rw [eb] at hvb
    have zz := OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6Resolve f 0x100100000000000000000000000000001001000000000000000000 0x2002110001a20101004002004010012102400202001001000020000000400080 106 hua hvb
    have ew : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (7817) = ((0x100100000000000000000000000000001001000000000000000000 : Nat) ^^^ 2^(2*106)) ||| ((0x2002110001a20101004002004010012102400202001001000020000000400080 : Nat) ^^^ 2^(2*106+1)) := by rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]; decide +kernel
    rw [ew]
    exact zz
