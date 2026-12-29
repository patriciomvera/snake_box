import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

namespace C6NextOld
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
noncomputable def rootMask (i : Nat) : Nat := if i<7712 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x5000000000000001000000020000000000000000000000010000000250024001a0048080820440065400
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg96 : ∀ i : Fin 64, outRef (6144+i.val)%2=0 → outRef (6144+i.val)/2<7713 ∧ wantedMask (6144+i.val)=rootMask (outRef (6144+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg97 : ∀ i : Fin 64, outRef (6208+i.val)%2=0 → outRef (6208+i.val)/2<7713 ∧ wantedMask (6208+i.val)=rootMask (outRef (6208+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg98 : ∀ i : Fin 64, outRef (6272+i.val)%2=0 → outRef (6272+i.val)/2<7713 ∧ wantedMask (6272+i.val)=rootMask (outRef (6272+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg99 : ∀ i : Fin 64, outRef (6336+i.val)%2=0 → outRef (6336+i.val)/2<7713 ∧ wantedMask (6336+i.val)=rootMask (outRef (6336+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg100 : ∀ i : Fin 64, outRef (6400+i.val)%2=0 → outRef (6400+i.val)/2<7713 ∧ wantedMask (6400+i.val)=rootMask (outRef (6400+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg101 : ∀ i : Fin 64, outRef (6464+i.val)%2=0 → outRef (6464+i.val)/2<7713 ∧ wantedMask (6464+i.val)=rootMask (outRef (6464+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg102 : ∀ i : Fin 64, outRef (6528+i.val)%2=0 → outRef (6528+i.val)/2<7713 ∧ wantedMask (6528+i.val)=rootMask (outRef (6528+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg103 : ∀ i : Fin 64, outRef (6592+i.val)%2=0 → outRef (6592+i.val)/2<7713 ∧ wantedMask (6592+i.val)=rootMask (outRef (6592+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldRoute (i : Nat) (hl : 6144 ≤ i) (hi : i<6656) : outRef i%2=0 → outRef i/2<7713 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases hs96_104 : i<6400
  · by_cases hs96_100 : i<6272
    · by_cases hs96_98 : i<6208
      · have h := oldPg96 ⟨i-6144,by omega⟩
        rw [show 6144+(i-6144)=i by omega] at h
        exact h
      · have h := oldPg97 ⟨i-6208,by omega⟩
        rw [show 6208+(i-6208)=i by omega] at h
        exact h
    · by_cases hs98_100 : i<6336
      · have h := oldPg98 ⟨i-6272,by omega⟩
        rw [show 6272+(i-6272)=i by omega] at h
        exact h
      · have h := oldPg99 ⟨i-6336,by omega⟩
        rw [show 6336+(i-6336)=i by omega] at h
        exact h
  · by_cases hs100_104 : i<6528
    · by_cases hs100_102 : i<6464
      · have h := oldPg100 ⟨i-6400,by omega⟩
        rw [show 6400+(i-6400)=i by omega] at h
        exact h
      · have h := oldPg101 ⟨i-6464,by omega⟩
        rw [show 6464+(i-6464)=i by omega] at h
        exact h
    · by_cases hs102_104 : i<6592
      · have h := oldPg102 ⟨i-6528,by omega⟩
        rw [show 6528+(i-6528)=i by omega] at h
        exact h
      · have h := oldPg103 ⟨i-6592,by omega⟩
        rw [show 6592+(i-6592)=i by omega] at h
        exact h

end C6NextOld
open C6NextOld
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro f h i hl hi e
  have rr := oldRoute i hl hi e
  change ∃ k, (wantedMask i).testBit k ∧ f (k/2)=(k%2==0)
  rw [rr.2]
  exact h _ rr.1
