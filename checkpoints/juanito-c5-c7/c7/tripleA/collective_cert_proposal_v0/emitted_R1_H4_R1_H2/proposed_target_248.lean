/-
  PROPOSED — NOT ACCEPTED — DO NOT SUBMIT WITHOUT KAI COORDINATION
  Per-target projection proof for: SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2
  Projects exact clause 0x1000000000000000000000000000000010000000000000 (2 literals) from ancestor coll_entails_valid via kernel `List.Mem` (`by decide`).
  Zero repeated preamble, zero base-clause link proofs, zero ReplayFast program.
-/
import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5
  obtain ⟨b, hb, htb, hsat⟩ :=
    OMA.R_PROPOSED_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.coll_entails_valid
      z inj adj ends l holes seen dbl 0x1000000000000000000000000000000010000000000000 (by decide)
  have hbits : ∀ k < 258, Nat.testBit 0x1000000000000000000000000000000010000000000000 k = true → k = 52 ∨ k = 180 := by decide
  rcases hbits b hb htb with rfl | rfl
  · -- bit 52: pos var 26 (col 25, side 0), falsified by j2
    obtain ⟨i, hi, hs⟩ := hsat
    exact j2.mp ⟨i, hi, by simpa using hs⟩
  · -- bit 180: pos var 90 (col 25, side 1), falsified by j5
    obtain ⟨i, hi, hs⟩ := hsat
    exact j5.mp ⟨i, hi, by simpa using hs⟩
