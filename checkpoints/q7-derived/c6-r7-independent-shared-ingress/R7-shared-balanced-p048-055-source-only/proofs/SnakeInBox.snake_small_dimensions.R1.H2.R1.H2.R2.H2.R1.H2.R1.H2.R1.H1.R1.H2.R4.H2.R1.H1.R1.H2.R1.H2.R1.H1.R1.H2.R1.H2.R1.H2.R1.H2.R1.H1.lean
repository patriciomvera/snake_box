import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  by_cases he : i < 7754
  · exact h i he
  · have eqi : i = 7754 := by omega
    subst i
    have hua := h 4150 (by decide)
    have hvb := h 7560 (by decide)
    have ea : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (4150) = 0x1000000000000000000000000080000010000000000000000000000000000 := by rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]; decide +kernel
    have eb : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (7560) = 0x2000200000101000000000000080001010000020000000000010000000080 := by rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]; decide +kernel
    rw [ea] at hua
    rw [eb] at hvb
    have zz := OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4.c6Resolve f 0x1000000000000000000000000080000010000000000000000000000000000 0x2000200000101000000000000080001010000020000000000010000000080 120 hua hvb
    have ew : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (7754) = ((0x1000000000000000000000000080000010000000000000000000000000000 : Nat) ^^^ 2^(2*120)) ||| ((0x2000200000101000000000000080001010000020000000000010000000080 : Nat) ^^^ 2^(2*120+1)) := by rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]; decide +kernel
    rw [ew]
    exact zz
