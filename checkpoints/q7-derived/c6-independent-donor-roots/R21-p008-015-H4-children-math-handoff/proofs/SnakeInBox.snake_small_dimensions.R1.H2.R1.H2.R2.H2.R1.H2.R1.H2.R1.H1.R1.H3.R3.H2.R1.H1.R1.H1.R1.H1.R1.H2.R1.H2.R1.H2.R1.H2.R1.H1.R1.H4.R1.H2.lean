import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

namespace C6NextOld
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
noncomputable def rootMask (i : Nat) : Nat := if i<13082 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x200000000000000000000000000018200000201000001001202000200000101000001000000021020000000080000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg169 : ∀ i : Fin 64, outRef (10816+i.val)%2=0 → outRef (10816+i.val)/2<13083 ∧ wantedMask (10816+i.val)=rootMask (outRef (10816+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg170 : ∀ i : Fin 64, outRef (10880+i.val)%2=0 → outRef (10880+i.val)/2<13083 ∧ wantedMask (10880+i.val)=rootMask (outRef (10880+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg171 : ∀ i : Fin 64, outRef (10944+i.val)%2=0 → outRef (10944+i.val)/2<13083 ∧ wantedMask (10944+i.val)=rootMask (outRef (10944+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg172 : ∀ i : Fin 64, outRef (11008+i.val)%2=0 → outRef (11008+i.val)/2<13083 ∧ wantedMask (11008+i.val)=rootMask (outRef (11008+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg173 : ∀ i : Fin 64, outRef (11072+i.val)%2=0 → outRef (11072+i.val)/2<13083 ∧ wantedMask (11072+i.val)=rootMask (outRef (11072+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg174 : ∀ i : Fin 64, outRef (11136+i.val)%2=0 → outRef (11136+i.val)/2<13083 ∧ wantedMask (11136+i.val)=rootMask (outRef (11136+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg175 : ∀ i : Fin 64, outRef (11200+i.val)%2=0 → outRef (11200+i.val)/2<13083 ∧ wantedMask (11200+i.val)=rootMask (outRef (11200+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg176 : ∀ i : Fin 64, outRef (11264+i.val)%2=0 → outRef (11264+i.val)/2<13083 ∧ wantedMask (11264+i.val)=rootMask (outRef (11264+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg177 : ∀ i : Fin 64, outRef (11328+i.val)%2=0 → outRef (11328+i.val)/2<13083 ∧ wantedMask (11328+i.val)=rootMask (outRef (11328+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg178 : ∀ i : Fin 64, outRef (11392+i.val)%2=0 → outRef (11392+i.val)/2<13083 ∧ wantedMask (11392+i.val)=rootMask (outRef (11392+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg179 : ∀ i : Fin 64, outRef (11456+i.val)%2=0 → outRef (11456+i.val)/2<13083 ∧ wantedMask (11456+i.val)=rootMask (outRef (11456+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg180 : ∀ i : Fin 64, outRef (11520+i.val)%2=0 → outRef (11520+i.val)/2<13083 ∧ wantedMask (11520+i.val)=rootMask (outRef (11520+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg181 : ∀ i : Fin 64, outRef (11584+i.val)%2=0 → outRef (11584+i.val)/2<13083 ∧ wantedMask (11584+i.val)=rootMask (outRef (11584+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldRoute (i : Nat) (hl : 10816 ≤ i) (hi : i<11648) : outRef i%2=0 → outRef i/2<13083 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases hs169_182 : i<11200
  · by_cases hs169_175 : i<11008
    · by_cases hs169_172 : i<10880
      · have h := oldPg169 ⟨i-10816,by omega⟩
        rw [show 10816+(i-10816)=i by omega] at h
        exact h
      · by_cases hs170_172 : i<10944
        · have h := oldPg170 ⟨i-10880,by omega⟩
          rw [show 10880+(i-10880)=i by omega] at h
          exact h
        · have h := oldPg171 ⟨i-10944,by omega⟩
          rw [show 10944+(i-10944)=i by omega] at h
          exact h
    · by_cases hs172_175 : i<11072
      · have h := oldPg172 ⟨i-11008,by omega⟩
        rw [show 11008+(i-11008)=i by omega] at h
        exact h
      · by_cases hs173_175 : i<11136
        · have h := oldPg173 ⟨i-11072,by omega⟩
          rw [show 11072+(i-11072)=i by omega] at h
          exact h
        · have h := oldPg174 ⟨i-11136,by omega⟩
          rw [show 11136+(i-11136)=i by omega] at h
          exact h
  · by_cases hs175_182 : i<11392
    · by_cases hs175_178 : i<11264
      · have h := oldPg175 ⟨i-11200,by omega⟩
        rw [show 11200+(i-11200)=i by omega] at h
        exact h
      · by_cases hs176_178 : i<11328
        · have h := oldPg176 ⟨i-11264,by omega⟩
          rw [show 11264+(i-11264)=i by omega] at h
          exact h
        · have h := oldPg177 ⟨i-11328,by omega⟩
          rw [show 11328+(i-11328)=i by omega] at h
          exact h
    · by_cases hs178_182 : i<11520
      · by_cases hs178_180 : i<11456
        · have h := oldPg178 ⟨i-11392,by omega⟩
          rw [show 11392+(i-11392)=i by omega] at h
          exact h
        · have h := oldPg179 ⟨i-11456,by omega⟩
          rw [show 11456+(i-11456)=i by omega] at h
          exact h
      · by_cases hs180_182 : i<11584
        · have h := oldPg180 ⟨i-11520,by omega⟩
          rw [show 11520+(i-11520)=i by omega] at h
          exact h
        · have h := oldPg181 ⟨i-11584,by omega⟩
          rw [show 11584+(i-11584)=i by omega] at h
          exact h

end C6NextOld
open C6NextOld
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro f h i hl hi e
  have rr := oldRoute i hl hi e
  change ∃ k, (wantedMask i).testBit k ∧ f (k/2)=(k%2==0)
  rw [rr.2]
  exact h _ rr.1
