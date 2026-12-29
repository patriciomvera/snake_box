import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

namespace C6NextOld
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
noncomputable def rootMask (i : Nat) : Nat := if i<12376 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x10000000000000000000200000201400104012100050206050000000100000102000000000001090000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg162 : ∀ i : Fin 64, outRef (10368+i.val)%2=0 → outRef (10368+i.val)/2<12377 ∧ wantedMask (10368+i.val)=rootMask (outRef (10368+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg163 : ∀ i : Fin 64, outRef (10432+i.val)%2=0 → outRef (10432+i.val)/2<12377 ∧ wantedMask (10432+i.val)=rootMask (outRef (10432+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg164 : ∀ i : Fin 64, outRef (10496+i.val)%2=0 → outRef (10496+i.val)/2<12377 ∧ wantedMask (10496+i.val)=rootMask (outRef (10496+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg165 : ∀ i : Fin 64, outRef (10560+i.val)%2=0 → outRef (10560+i.val)/2<12377 ∧ wantedMask (10560+i.val)=rootMask (outRef (10560+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg166 : ∀ i : Fin 64, outRef (10624+i.val)%2=0 → outRef (10624+i.val)/2<12377 ∧ wantedMask (10624+i.val)=rootMask (outRef (10624+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg167 : ∀ i : Fin 64, outRef (10688+i.val)%2=0 → outRef (10688+i.val)/2<12377 ∧ wantedMask (10688+i.val)=rootMask (outRef (10688+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg168 : ∀ i : Fin 64, outRef (10752+i.val)%2=0 → outRef (10752+i.val)/2<12377 ∧ wantedMask (10752+i.val)=rootMask (outRef (10752+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg169 : ∀ i : Fin 64, outRef (10816+i.val)%2=0 → outRef (10816+i.val)/2<12377 ∧ wantedMask (10816+i.val)=rootMask (outRef (10816+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg170 : ∀ i : Fin 64, outRef (10880+i.val)%2=0 → outRef (10880+i.val)/2<12377 ∧ wantedMask (10880+i.val)=rootMask (outRef (10880+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg171 : ∀ i : Fin 64, outRef (10944+i.val)%2=0 → outRef (10944+i.val)/2<12377 ∧ wantedMask (10944+i.val)=rootMask (outRef (10944+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg172 : ∀ i : Fin 64, outRef (11008+i.val)%2=0 → outRef (11008+i.val)/2<12377 ∧ wantedMask (11008+i.val)=rootMask (outRef (11008+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg173 : ∀ i : Fin 64, outRef (11072+i.val)%2=0 → outRef (11072+i.val)/2<12377 ∧ wantedMask (11072+i.val)=rootMask (outRef (11072+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldPg174 : ∀ i : Fin 64, outRef (11136+i.val)%2=0 → outRef (11136+i.val)/2<12377 ∧ wantedMask (11136+i.val)=rootMask (outRef (11136+i.val)/2) := by
  unfold outRef wantedMask rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem oldRoute (i : Nat) (hl : 10368 ≤ i) (hi : i<11200) : outRef i%2=0 → outRef i/2<12377 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases hs162_175 : i<10752
  · by_cases hs162_168 : i<10560
    · by_cases hs162_165 : i<10432
      · have h := oldPg162 ⟨i-10368,by omega⟩
        rw [show 10368+(i-10368)=i by omega] at h
        exact h
      · by_cases hs163_165 : i<10496
        · have h := oldPg163 ⟨i-10432,by omega⟩
          rw [show 10432+(i-10432)=i by omega] at h
          exact h
        · have h := oldPg164 ⟨i-10496,by omega⟩
          rw [show 10496+(i-10496)=i by omega] at h
          exact h
    · by_cases hs165_168 : i<10624
      · have h := oldPg165 ⟨i-10560,by omega⟩
        rw [show 10560+(i-10560)=i by omega] at h
        exact h
      · by_cases hs166_168 : i<10688
        · have h := oldPg166 ⟨i-10624,by omega⟩
          rw [show 10624+(i-10624)=i by omega] at h
          exact h
        · have h := oldPg167 ⟨i-10688,by omega⟩
          rw [show 10688+(i-10688)=i by omega] at h
          exact h
  · by_cases hs168_175 : i<10944
    · by_cases hs168_171 : i<10816
      · have h := oldPg168 ⟨i-10752,by omega⟩
        rw [show 10752+(i-10752)=i by omega] at h
        exact h
      · by_cases hs169_171 : i<10880
        · have h := oldPg169 ⟨i-10816,by omega⟩
          rw [show 10816+(i-10816)=i by omega] at h
          exact h
        · have h := oldPg170 ⟨i-10880,by omega⟩
          rw [show 10880+(i-10880)=i by omega] at h
          exact h
    · by_cases hs171_175 : i<11072
      · by_cases hs171_173 : i<11008
        · have h := oldPg171 ⟨i-10944,by omega⟩
          rw [show 10944+(i-10944)=i by omega] at h
          exact h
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

end C6NextOld
open C6NextOld
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro f h i hl hi e
  have rr := oldRoute i hl hi e
  change ∃ k, (wantedMask i).testBit k ∧ f (k/2)=(k%2==0)
  rw [rr.2]
  exact h _ rr.1
