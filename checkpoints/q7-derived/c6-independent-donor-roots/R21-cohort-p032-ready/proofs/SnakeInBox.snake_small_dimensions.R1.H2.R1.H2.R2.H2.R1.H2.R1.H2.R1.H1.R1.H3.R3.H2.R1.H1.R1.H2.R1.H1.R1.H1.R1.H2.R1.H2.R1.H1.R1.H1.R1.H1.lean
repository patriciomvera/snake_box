import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro f h i hi
  by_cases he : i < 7681
  · exact h i he
  · have eqi : i = 7681 := by omega
    subst i
    have hua := h 7369 (by decide)
    have hvb := h 4999 (by decide)
    have ea : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (7369) = 0x1000000000000000000000000000001a102100010200102110100000000005112020102010000000020000000000000 := by rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]; decide +kernel
    have eb : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (4999) = 0x2200100010200002000000000000000010000000000000000000000000000000 := by rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]; decide +kernel
    rw [ea] at hua
    rw [eb] at hvb
    have zz := OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6Resolve f 0x1000000000000000000000000000001a102100010200102110100000000005112020102010000000020000000000000 0x2200100010200002000000000000000010000000000000000000000000000000 124 hua hvb
    have ew : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (7681) = ((0x1000000000000000000000000000001a102100010200102110100000000005112020102010000000020000000000000 : Nat) ^^^ 2^(2*124)) ||| ((0x2200100010200002000000000000000010000000000000000000000000000000 : Nat) ^^^ 2^(2*124+1)) := by rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]; decide +kernel
    rw [ew]
    exact zz
