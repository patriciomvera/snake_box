import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

namespace C6NextOld
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
noncomputable def rootMask (i : Nat) : Nat := if i<11374 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x8001400000010100000000000000400000010000000000800000000000000080
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg138 : ∀ i : Fin 64, outRef (8832+i.val)%2=0 → outRef (8832+i.val)/2<11375 ∧ wantedMask (8832+i.val)=rootMask (outRef (8832+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg139 : ∀ i : Fin 64, outRef (8896+i.val)%2=0 → outRef (8896+i.val)/2<11375 ∧ wantedMask (8896+i.val)=rootMask (outRef (8896+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg140 : ∀ i : Fin 64, outRef (8960+i.val)%2=0 → outRef (8960+i.val)/2<11375 ∧ wantedMask (8960+i.val)=rootMask (outRef (8960+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg141 : ∀ i : Fin 64, outRef (9024+i.val)%2=0 → outRef (9024+i.val)/2<11375 ∧ wantedMask (9024+i.val)=rootMask (outRef (9024+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg142 : ∀ i : Fin 64, outRef (9088+i.val)%2=0 → outRef (9088+i.val)/2<11375 ∧ wantedMask (9088+i.val)=rootMask (outRef (9088+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg143 : ∀ i : Fin 64, outRef (9152+i.val)%2=0 → outRef (9152+i.val)/2<11375 ∧ wantedMask (9152+i.val)=rootMask (outRef (9152+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg144 : ∀ i : Fin 64, outRef (9216+i.val)%2=0 → outRef (9216+i.val)/2<11375 ∧ wantedMask (9216+i.val)=rootMask (outRef (9216+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg145 : ∀ i : Fin 64, outRef (9280+i.val)%2=0 → outRef (9280+i.val)/2<11375 ∧ wantedMask (9280+i.val)=rootMask (outRef (9280+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg146 : ∀ i : Fin 64, outRef (9344+i.val)%2=0 → outRef (9344+i.val)/2<11375 ∧ wantedMask (9344+i.val)=rootMask (outRef (9344+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg147 : ∀ i : Fin 64, outRef (9408+i.val)%2=0 → outRef (9408+i.val)/2<11375 ∧ wantedMask (9408+i.val)=rootMask (outRef (9408+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg148 : ∀ i : Fin 64, outRef (9472+i.val)%2=0 → outRef (9472+i.val)/2<11375 ∧ wantedMask (9472+i.val)=rootMask (outRef (9472+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldRoute (i : Nat) (hl : 8832 ≤ i) (hi : i<9536) : outRef i%2=0 → outRef i/2<11375 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases hs138_149 : i<9152
  · by_cases hs138_143 : i<8960
    · by_cases hs138_140 : i<8896
      · have h := oldPg138 ⟨i-8832,by omega⟩
        rw [show 8832+(i-8832)=i by omega] at h
        exact h
      · have h := oldPg139 ⟨i-8896,by omega⟩
        rw [show 8896+(i-8896)=i by omega] at h
        exact h
    · by_cases hs140_143 : i<9024
      · have h := oldPg140 ⟨i-8960,by omega⟩
        rw [show 8960+(i-8960)=i by omega] at h
        exact h
      · by_cases hs141_143 : i<9088
        · have h := oldPg141 ⟨i-9024,by omega⟩
          rw [show 9024+(i-9024)=i by omega] at h
          exact h
        · have h := oldPg142 ⟨i-9088,by omega⟩
          rw [show 9088+(i-9088)=i by omega] at h
          exact h
  · by_cases hs143_149 : i<9344
    · by_cases hs143_146 : i<9216
      · have h := oldPg143 ⟨i-9152,by omega⟩
        rw [show 9152+(i-9152)=i by omega] at h
        exact h
      · by_cases hs144_146 : i<9280
        · have h := oldPg144 ⟨i-9216,by omega⟩
          rw [show 9216+(i-9216)=i by omega] at h
          exact h
        · have h := oldPg145 ⟨i-9280,by omega⟩
          rw [show 9280+(i-9280)=i by omega] at h
          exact h
    · by_cases hs146_149 : i<9408
      · have h := oldPg146 ⟨i-9344,by omega⟩
        rw [show 9344+(i-9344)=i by omega] at h
        exact h
      · by_cases hs147_149 : i<9472
        · have h := oldPg147 ⟨i-9408,by omega⟩
          rw [show 9408+(i-9408)=i by omega] at h
          exact h
        · have h := oldPg148 ⟨i-9472,by omega⟩
          rw [show 9472+(i-9472)=i by omega] at h
          exact h

end C6NextOld
open C6NextOld
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro f h i hl hi e
  have rr := oldRoute i hl hi e
  change ∃ k, (wantedMask i).testBit k ∧ f (k/2)=(k%2==0)
  rw [rr.2]
  exact h _ rr.1
