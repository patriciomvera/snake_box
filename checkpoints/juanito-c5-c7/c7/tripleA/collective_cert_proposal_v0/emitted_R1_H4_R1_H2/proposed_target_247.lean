/-
  PROPOSED — NOT ACCEPTED — DO NOT SUBMIT WITHOUT KAI COORDINATION
  Per-target projection proof for: SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1
  Projects exact clause 0x200000000000000010020000000000000210000000000000 (5 literals) from ancestor coll_entails_valid via kernel `List.Mem` (`by decide`).
  Zero repeated preamble, zero base-clause link proofs, zero ReplayFast program.
-/
import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4
  obtain ⟨b, hb, htb, hsat⟩ :=
    OMA.R_PROPOSED_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.coll_entails_valid
      z inj adj ends l holes seen dbl 0x200000000000000010020000000000000210000000000000 (by decide)
  have hbits : ∀ k < 258, Nat.testBit 0x200000000000000010020000000000000210000000000000 k = true → k = 52 ∨ k = 57 ∨ k = 113 ∨ k = 124 ∨ k = 189 := by decide
  rcases hbits b hb htb with rfl | rfl | rfl | rfl | rfl
  · -- bit 52: pos var 26 (col 25, side 0), falsified by j2
    obtain ⟨i, hi, hs⟩ := hsat
    exact j2.mp ⟨i, hi, by simpa using hs⟩
  · -- bit 57: neg var 28 (col 27, side 0), falsified by j1
    obtain ⟨i, hi, hs⟩ := j1.mpr trivial
    exact hsat ⟨i, hi, by simp [hs]⟩
  · -- bit 113: neg var 56 (col 55, side 0), falsified by j0
    obtain ⟨i, hi, hs⟩ := j0.mpr trivial
    exact hsat ⟨i, hi, by simp [hs]⟩
  · -- bit 124: pos var 62 (col 61, side 0), falsified by j4
    obtain ⟨i, hi, hs⟩ := hsat
    exact j4.mp ⟨i, hi, by simpa using hs⟩
  · -- bit 189: neg var 94 (col 29, side 1), falsified by j3
    obtain ⟨i, hi, hs⟩ := j3.mpr trivial
    exact hsat ⟨i, hi, by simp [hs]⟩
