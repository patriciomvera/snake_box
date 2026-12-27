import FExtra
import Wide
namespace Q6TwoAxis.Pair26
open Area
namespace Extra
set_option maxHeartbeats 50000000 in
theorem case105 (f : N → ℤ) (h : Wide.Shape 4 105 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    ∃ l ∈ family 105, ∀ i, i ∈ l ↔ f i = 1 := by
  have r0 := h.bit 0
  have r1 := h.bit 1
  have r2 := h.bit 2
  have r3 := h.bit 3
  have r4 := h.bit 4
  have r5 := h.bit 5
  have r6 := h.bit 6
  have r7 := h.bit 7
  have r8 := h.bit 8
  have r9 := h.bit 9
  have r10 := h.bit 10
  have r11 := h.bit 11
  have r12 := h.bit 12
  have r13 := h.bit 13
  have r14 := h.bit 14
  have r15 := h.bit 15
  have r16 := h.bit 16
  have r17 := h.bit 17
  have r18 := h.bit 18
  have r19 := h.bit 19
  have r20 := h.bit 20
  have r21 := h.bit 21
  have r22 := h.bit 22
  have r23 := h.bit 23
  have r24 := h.bit 24
  have r25 := h.bit 25
  have r26 := h.bit 26
  have r27 := h.bit 27
  have r28 := h.bit 28
  have r29 := h.bit 29
  have r30 := h.bit 30
  have r31 := h.bit 31
  obtain ⟨e0,t0⟩ := h.port 0 (by decide)
  rw [show neighbors 0 = [1,2,4,8,16] from by decide +kernel] at t0
  obtain ⟨e3,t3⟩ := h.port 3 (by decide)
  rw [show neighbors 3 = [1,2,7,11,19] from by decide +kernel] at t3
  obtain ⟨e5,t5⟩ := h.port 5 (by decide)
  rw [show neighbors 5 = [1,4,7,13,21] from by decide +kernel] at t5
  obtain ⟨e6,t6⟩ := h.port 6 (by decide)
  rw [show neighbors 6 = [2,4,7,14,22] from by decide +kernel] at t6
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t0 t3 t5 t6
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 4 = 1 ∧ f 7 = 1 ∧ score f [8,11,13,14,16,19,21,22,25,26,28,31] = (1 : Nat) ∧ score f [9,10,12,15,17,18,20,23,24,27,29,30] = (3 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 5 = 0 ∧ f 6 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b4,b7,s0,s1,z0,z3,z5,z6⟩ := core
  have p0 := pick f h.bit [8,11,13,14,16,19,21,22,25,26,28,31] 1 s0
  have p1 := pick f h.bit [9,10,12,15,17,18,20,23,24,27,29,30] 3 s1
  let yes : List N := [1,2,4,7]
  let no : List N := [0,3,5,6]
  let extra : List N := [8,11,13,14,16,19,21,22,25,26,28,31] ++ [9,10,12,15,17,18,20,23,24,27,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2,b4,b7⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z5,z6⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket105
  unfold bucket105
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
set_option maxHeartbeats 50000000 in
theorem case278 (f : N → ℤ) (h : Wide.Shape 4 278 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    ∃ l ∈ family 278, ∀ i, i ∈ l ↔ f i = 1 := by
  have r0 := h.bit 0
  have r1 := h.bit 1
  have r2 := h.bit 2
  have r3 := h.bit 3
  have r4 := h.bit 4
  have r5 := h.bit 5
  have r6 := h.bit 6
  have r7 := h.bit 7
  have r8 := h.bit 8
  have r9 := h.bit 9
  have r10 := h.bit 10
  have r11 := h.bit 11
  have r12 := h.bit 12
  have r13 := h.bit 13
  have r14 := h.bit 14
  have r15 := h.bit 15
  have r16 := h.bit 16
  have r17 := h.bit 17
  have r18 := h.bit 18
  have r19 := h.bit 19
  have r20 := h.bit 20
  have r21 := h.bit 21
  have r22 := h.bit 22
  have r23 := h.bit 23
  have r24 := h.bit 24
  have r25 := h.bit 25
  have r26 := h.bit 26
  have r27 := h.bit 27
  have r28 := h.bit 28
  have r29 := h.bit 29
  have r30 := h.bit 30
  have r31 := h.bit 31
  obtain ⟨e1,t1⟩ := h.port 1 (by decide)
  rw [show neighbors 1 = [0,3,5,9,17] from by decide +kernel] at t1
  obtain ⟨e2,t2⟩ := h.port 2 (by decide)
  rw [show neighbors 2 = [0,3,6,10,18] from by decide +kernel] at t2
  obtain ⟨e4,t4⟩ := h.port 4 (by decide)
  rw [show neighbors 4 = [0,5,6,12,20] from by decide +kernel] at t4
  obtain ⟨e8,t8⟩ := h.port 8 (by decide)
  rw [show neighbors 8 = [0,9,10,12,24] from by decide +kernel] at t8
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t1 t2 t4 t8
  have choice : (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 10 = 1 ∧ f 12 = 1) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ f 9 = 1 ∧ f 12 = 1) ∨ (f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ f 9 = 1 ∧ f 10 = 1) := by omega
  rcases choice with c|c|c
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 10 = 1 ∧ f 12 = 1 ∧ score f [7,11,13,14,16,19,21,22,25,26,28,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 6 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,b10,b12,s0,z1,z2,z4,z6,z8,z9,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
    have p0 := pick f h.bit [7,11,13,14,16,19,21,22,25,26,28,31] 3 s0
    let yes : List N := [0,3,5,10,12]
    let no : List N := [1,2,4,6,8,9,15,17,18,20,23,24,27,29,30]
    let extra : List N := [7,11,13,14,16,19,21,22,25,26,28,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b10,b12⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z6,z8,z9,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket278
    unfold bucket278
    apply List.mem_append_left
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨_,p0,?_⟩
    rfl
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ f 9 = 1 ∧ f 12 = 1 ∧ score f [7,11,13,14,16,19,21,22,25,26,28,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 8 = 0 ∧ f 10 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b6,b9,b12,s0,z1,z2,z4,z5,z8,z10,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
    have p0 := pick f h.bit [7,11,13,14,16,19,21,22,25,26,28,31] 3 s0
    let yes : List N := [0,3,6,9,12]
    let no : List N := [1,2,4,5,8,10,15,17,18,20,23,24,27,29,30]
    let extra : List N := [7,11,13,14,16,19,21,22,25,26,28,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b6,b9,b12⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z5,z8,z10,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket278
    unfold bucket278
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨_,p0,?_⟩
    rfl
  · have core : f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ f 9 = 1 ∧ f 10 = 1 ∧ score f [7,11,13,14,16,19,21,22,25,26,28,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 8 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b5,b6,b9,b10,s0,z1,z2,z3,z4,z8,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
    have p0 := pick f h.bit [7,11,13,14,16,19,21,22,25,26,28,31] 3 s0
    let yes : List N := [0,5,6,9,10]
    let no : List N := [1,2,3,4,8,12,15,17,18,20,23,24,27,29,30]
    let extra : List N := [7,11,13,14,16,19,21,22,25,26,28,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b5,b6,b9,b10⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z3,z4,z8,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket278
    unfold bucket278
    apply List.mem_append_right
    refine List.mem_map.mpr ⟨_,p0,?_⟩
    rfl
set_option maxHeartbeats 50000000 in
theorem case32790 (f : N → ℤ) (h : Wide.Shape 4 32790 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    ∃ l ∈ family 32790, ∀ i, i ∈ l ↔ f i = 1 := by
  have r0 := h.bit 0
  have r1 := h.bit 1
  have r2 := h.bit 2
  have r3 := h.bit 3
  have r4 := h.bit 4
  have r5 := h.bit 5
  have r6 := h.bit 6
  have r7 := h.bit 7
  have r8 := h.bit 8
  have r9 := h.bit 9
  have r10 := h.bit 10
  have r11 := h.bit 11
  have r12 := h.bit 12
  have r13 := h.bit 13
  have r14 := h.bit 14
  have r15 := h.bit 15
  have r16 := h.bit 16
  have r17 := h.bit 17
  have r18 := h.bit 18
  have r19 := h.bit 19
  have r20 := h.bit 20
  have r21 := h.bit 21
  have r22 := h.bit 22
  have r23 := h.bit 23
  have r24 := h.bit 24
  have r25 := h.bit 25
  have r26 := h.bit 26
  have r27 := h.bit 27
  have r28 := h.bit 28
  have r29 := h.bit 29
  have r30 := h.bit 30
  have r31 := h.bit 31
  obtain ⟨e1,t1⟩ := h.port 1 (by decide)
  rw [show neighbors 1 = [0,3,5,9,17] from by decide +kernel] at t1
  obtain ⟨e2,t2⟩ := h.port 2 (by decide)
  rw [show neighbors 2 = [0,3,6,10,18] from by decide +kernel] at t2
  obtain ⟨e4,t4⟩ := h.port 4 (by decide)
  rw [show neighbors 4 = [0,5,6,12,20] from by decide +kernel] at t4
  obtain ⟨e15,t15⟩ := h.port 15 (by decide)
  rw [show neighbors 15 = [7,11,13,14,31] from by decide +kernel] at t15
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t1 t2 t4 t15
  have choice : (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1) ∨ (f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ f 3 = 0) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ f 5 = 0) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 0) := by omega
  rcases choice with c|c|c|c
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [9,10,12,17,18,20,23,24,27,29,30] = (1 : Nat) ∧ score f [7,11,13,14,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 8 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,b6,s0,s1,z1,z2,z4,z8,z15,z16,z19,z21,z22,z25,z26,z28⟩ := core
    have p0 := pick f h.bit [9,10,12,17,18,20,23,24,27,29,30] 1 s0
    have p1 := pick f h.bit [7,11,13,14,31] 3 s1
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,8,15,16,19,21,22,25,26,28]
    let extra : List N := [9,10,12,17,18,20,23,24,27,29,30] ++ [7,11,13,14,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z8,z15,z16,z19,z21,z22,z25,z26,z28⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [9,17] = (1 : Nat) ∧ score f [10,18] = (1 : Nat) ∧ score f [7,11,13,14,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 8 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b5,b6,s0,s1,s2,z1,z2,z3,z4,z8,z12,z15,z16,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [9,17] 1 s0
    have p1 := pick f h.bit [10,18] 1 s1
    have p2 := pick f h.bit [7,11,13,14,31] 3 s2
    let yes : List N := [0,5,6]
    let no : List N := [1,2,3,4,8,12,15,16,19,20,21,22,23,24,25,26,27,28,29,30]
    let extra : List N := [9,17] ++ [10,18] ++ [7,11,13,14,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z3,z4,z8,z12,z15,z16,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ score f [9,17] = (1 : Nat) ∧ score f [12,20] = (1 : Nat) ∧ score f [7,11,13,14,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 8 = 0 ∧ f 10 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b6,s0,s1,s2,z1,z2,z4,z5,z8,z10,z15,z16,z18,z19,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [9,17] 1 s0
    have p1 := pick f h.bit [12,20] 1 s1
    have p2 := pick f h.bit [7,11,13,14,31] 3 s2
    let yes : List N := [0,3,6]
    let no : List N := [1,2,4,5,8,10,15,16,18,19,21,22,23,24,25,26,27,28,29,30]
    let extra : List N := [9,17] ++ [12,20] ++ [7,11,13,14,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z5,z8,z10,z15,z16,z18,z19,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ score f [10,18] = (1 : Nat) ∧ score f [12,20] = (1 : Nat) ∧ score f [7,11,13,14,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 6 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 17 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,s0,s1,s2,z1,z2,z4,z6,z8,z9,z15,z16,z17,z19,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [10,18] 1 s0
    have p1 := pick f h.bit [12,20] 1 s1
    have p2 := pick f h.bit [7,11,13,14,31] 3 s2
    let yes : List N := [0,3,5]
    let no : List N := [1,2,4,6,8,9,15,16,17,19,21,22,23,24,25,26,27,28,29,30]
    let extra : List N := [10,18] ++ [12,20] ++ [7,11,13,14,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z6,z8,z9,z15,z16,z17,z19,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
set_option maxHeartbeats 50000000 in
theorem case16777238 (f : N → ℤ) (h : Wide.Shape 4 16777238 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    ∃ l ∈ family 16777238, ∀ i, i ∈ l ↔ f i = 1 := by
  have r0 := h.bit 0
  have r1 := h.bit 1
  have r2 := h.bit 2
  have r3 := h.bit 3
  have r4 := h.bit 4
  have r5 := h.bit 5
  have r6 := h.bit 6
  have r7 := h.bit 7
  have r8 := h.bit 8
  have r9 := h.bit 9
  have r10 := h.bit 10
  have r11 := h.bit 11
  have r12 := h.bit 12
  have r13 := h.bit 13
  have r14 := h.bit 14
  have r15 := h.bit 15
  have r16 := h.bit 16
  have r17 := h.bit 17
  have r18 := h.bit 18
  have r19 := h.bit 19
  have r20 := h.bit 20
  have r21 := h.bit 21
  have r22 := h.bit 22
  have r23 := h.bit 23
  have r24 := h.bit 24
  have r25 := h.bit 25
  have r26 := h.bit 26
  have r27 := h.bit 27
  have r28 := h.bit 28
  have r29 := h.bit 29
  have r30 := h.bit 30
  have r31 := h.bit 31
  obtain ⟨e1,t1⟩ := h.port 1 (by decide)
  rw [show neighbors 1 = [0,3,5,9,17] from by decide +kernel] at t1
  obtain ⟨e2,t2⟩ := h.port 2 (by decide)
  rw [show neighbors 2 = [0,3,6,10,18] from by decide +kernel] at t2
  obtain ⟨e4,t4⟩ := h.port 4 (by decide)
  rw [show neighbors 4 = [0,5,6,12,20] from by decide +kernel] at t4
  obtain ⟨e24,t24⟩ := h.port 24 (by decide)
  rw [show neighbors 24 = [8,16,25,26,28] from by decide +kernel] at t24
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t1 t2 t4 t24
  have choice : (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1) ∨ (f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ f 3 = 0) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ f 5 = 0) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 0) := by omega
  rcases choice with c|c|c|c
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [9,10,12,15,17,18,20,23,27,29,30] = (1 : Nat) ∧ score f [8,16,25,26,28] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 7 = 0 ∧ f 11 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 24 = 0 ∧ f 31 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,b6,s0,s1,z1,z2,z4,z7,z11,z13,z14,z19,z21,z22,z24,z31⟩ := core
    have p0 := pick f h.bit [9,10,12,15,17,18,20,23,27,29,30] 1 s0
    have p1 := pick f h.bit [8,16,25,26,28] 3 s1
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,7,11,13,14,19,21,22,24,31]
    let extra : List N := [9,10,12,15,17,18,20,23,27,29,30] ++ [8,16,25,26,28]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z7,z11,z13,z14,z19,z21,z22,z24,z31⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket16777238
    unfold bucket16777238
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [9,17] = (1 : Nat) ∧ score f [10,18] = (1 : Nat) ∧ score f [8,16,25,26,28] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 7 = 0 ∧ f 11 = 0 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b5,b6,s0,s1,s2,z1,z2,z3,z4,z7,z11,z12,z13,z14,z15,z19,z20,z21,z22,z23,z24,z27,z29,z30,z31⟩ := core
    have p0 := pick f h.bit [9,17] 1 s0
    have p1 := pick f h.bit [10,18] 1 s1
    have p2 := pick f h.bit [8,16,25,26,28] 3 s2
    let yes : List N := [0,5,6]
    let no : List N := [1,2,3,4,7,11,12,13,14,15,19,20,21,22,23,24,27,29,30,31]
    let extra : List N := [9,17] ++ [10,18] ++ [8,16,25,26,28]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z3,z4,z7,z11,z12,z13,z14,z15,z19,z20,z21,z22,z23,z24,z27,z29,z30,z31⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket16777238
    unfold bucket16777238
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ score f [9,17] = (1 : Nat) ∧ score f [12,20] = (1 : Nat) ∧ score f [8,16,25,26,28] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 7 = 0 ∧ f 10 = 0 ∧ f 11 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b6,s0,s1,s2,z1,z2,z4,z5,z7,z10,z11,z13,z14,z15,z18,z19,z21,z22,z23,z24,z27,z29,z30,z31⟩ := core
    have p0 := pick f h.bit [9,17] 1 s0
    have p1 := pick f h.bit [12,20] 1 s1
    have p2 := pick f h.bit [8,16,25,26,28] 3 s2
    let yes : List N := [0,3,6]
    let no : List N := [1,2,4,5,7,10,11,13,14,15,18,19,21,22,23,24,27,29,30,31]
    let extra : List N := [9,17] ++ [12,20] ++ [8,16,25,26,28]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z5,z7,z10,z11,z13,z14,z15,z18,z19,z21,z22,z23,z24,z27,z29,z30,z31⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket16777238
    unfold bucket16777238
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ score f [10,18] = (1 : Nat) ∧ score f [12,20] = (1 : Nat) ∧ score f [8,16,25,26,28] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 6 = 0 ∧ f 7 = 0 ∧ f 9 = 0 ∧ f 11 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,s0,s1,s2,z1,z2,z4,z6,z7,z9,z11,z13,z14,z15,z17,z19,z21,z22,z23,z24,z27,z29,z30,z31⟩ := core
    have p0 := pick f h.bit [10,18] 1 s0
    have p1 := pick f h.bit [12,20] 1 s1
    have p2 := pick f h.bit [8,16,25,26,28] 3 s2
    let yes : List N := [0,3,5]
    let no : List N := [1,2,4,6,7,9,11,13,14,15,17,19,21,22,23,24,27,29,30,31]
    let extra : List N := [10,18] ++ [12,20] ++ [8,16,25,26,28]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z6,z7,z9,z11,z13,z14,z15,z17,z19,z21,z22,z23,z24,z27,z29,z30,z31⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket16777238
    unfold bucket16777238
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
set_option maxHeartbeats 50000000 in
theorem case134217750 (f : N → ℤ) (h : Wide.Shape 4 134217750 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    ∃ l ∈ family 134217750, ∀ i, i ∈ l ↔ f i = 1 := by
  have r0 := h.bit 0
  have r1 := h.bit 1
  have r2 := h.bit 2
  have r3 := h.bit 3
  have r4 := h.bit 4
  have r5 := h.bit 5
  have r6 := h.bit 6
  have r7 := h.bit 7
  have r8 := h.bit 8
  have r9 := h.bit 9
  have r10 := h.bit 10
  have r11 := h.bit 11
  have r12 := h.bit 12
  have r13 := h.bit 13
  have r14 := h.bit 14
  have r15 := h.bit 15
  have r16 := h.bit 16
  have r17 := h.bit 17
  have r18 := h.bit 18
  have r19 := h.bit 19
  have r20 := h.bit 20
  have r21 := h.bit 21
  have r22 := h.bit 22
  have r23 := h.bit 23
  have r24 := h.bit 24
  have r25 := h.bit 25
  have r26 := h.bit 26
  have r27 := h.bit 27
  have r28 := h.bit 28
  have r29 := h.bit 29
  have r30 := h.bit 30
  have r31 := h.bit 31
  obtain ⟨e1,t1⟩ := h.port 1 (by decide)
  rw [show neighbors 1 = [0,3,5,9,17] from by decide +kernel] at t1
  obtain ⟨e2,t2⟩ := h.port 2 (by decide)
  rw [show neighbors 2 = [0,3,6,10,18] from by decide +kernel] at t2
  obtain ⟨e4,t4⟩ := h.port 4 (by decide)
  rw [show neighbors 4 = [0,5,6,12,20] from by decide +kernel] at t4
  obtain ⟨e27,t27⟩ := h.port 27 (by decide)
  rw [show neighbors 27 = [11,19,25,26,31] from by decide +kernel] at t27
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t1 t2 t4 t27
  have choice : (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1) ∨ (f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ f 3 = 0) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ f 5 = 0) ∨ (f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 0) := by omega
  rcases choice with c|c|c|c
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [9,10,12,15,17,18,20,23,24,29,30] = (1 : Nat) ∧ score f [11,19,25,26,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 7 = 0 ∧ f 8 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 16 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 27 = 0 ∧ f 28 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,b6,s0,s1,z1,z2,z4,z7,z8,z13,z14,z16,z21,z22,z27,z28⟩ := core
    have p0 := pick f h.bit [9,10,12,15,17,18,20,23,24,29,30] 1 s0
    have p1 := pick f h.bit [11,19,25,26,31] 3 s1
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,7,8,13,14,16,21,22,27,28]
    let extra : List N := [9,10,12,15,17,18,20,23,24,29,30] ++ [11,19,25,26,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z7,z8,z13,z14,z16,z21,z22,z27,z28⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket134217750
    unfold bucket134217750
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [9,17] = (1 : Nat) ∧ score f [10,18] = (1 : Nat) ∧ score f [11,19,25,26,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 7 = 0 ∧ f 8 = 0 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b5,b6,s0,s1,s2,z1,z2,z3,z4,z7,z8,z12,z13,z14,z15,z16,z20,z21,z22,z23,z24,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [9,17] 1 s0
    have p1 := pick f h.bit [10,18] 1 s1
    have p2 := pick f h.bit [11,19,25,26,31] 3 s2
    let yes : List N := [0,5,6]
    let no : List N := [1,2,3,4,7,8,12,13,14,15,16,20,21,22,23,24,27,28,29,30]
    let extra : List N := [9,17] ++ [10,18] ++ [11,19,25,26,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z3,z4,z7,z8,z12,z13,z14,z15,z16,z20,z21,z22,z23,z24,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket134217750
    unfold bucket134217750
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 6 = 1 ∧ score f [9,17] = (1 : Nat) ∧ score f [12,20] = (1 : Nat) ∧ score f [11,19,25,26,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 7 = 0 ∧ f 8 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 18 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b6,s0,s1,s2,z1,z2,z4,z5,z7,z8,z10,z13,z14,z15,z16,z18,z21,z22,z23,z24,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [9,17] 1 s0
    have p1 := pick f h.bit [12,20] 1 s1
    have p2 := pick f h.bit [11,19,25,26,31] 3 s2
    let yes : List N := [0,3,6]
    let no : List N := [1,2,4,5,7,8,10,13,14,15,16,18,21,22,23,24,27,28,29,30]
    let extra : List N := [9,17] ++ [12,20] ++ [11,19,25,26,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z5,z7,z8,z10,z13,z14,z15,z16,z18,z21,z22,z23,z24,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket134217750
    unfold bucket134217750
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ score f [10,18] = (1 : Nat) ∧ score f [12,20] = (1 : Nat) ∧ score f [11,19,25,26,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 6 = 0 ∧ f 7 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 17 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    obtain ⟨b0,b3,b5,s0,s1,s2,z1,z2,z4,z6,z7,z8,z9,z13,z14,z15,z16,z17,z21,z22,z23,z24,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [10,18] 1 s0
    have p1 := pick f h.bit [12,20] 1 s1
    have p2 := pick f h.bit [11,19,25,26,31] 3 s2
    let yes : List N := [0,3,5]
    let no : List N := [1,2,4,6,7,8,9,13,14,15,16,17,21,22,23,24,27,28,29,30]
    let extra : List N := [10,18] ++ [12,20] ++ [11,19,25,26,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z6,z7,z8,z9,z13,z14,z15,z16,z17,z21,z22,z23,z24,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket134217750
    unfold bucket134217750
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]
set_option maxHeartbeats 50000000 in
theorem case24585 (f : N → ℤ) (h : Wide.Shape 4 24585 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    False := by
  have r0 := h.bit 0
  have r1 := h.bit 1
  have r2 := h.bit 2
  have r3 := h.bit 3
  have r4 := h.bit 4
  have r5 := h.bit 5
  have r6 := h.bit 6
  have r7 := h.bit 7
  have r8 := h.bit 8
  have r9 := h.bit 9
  have r10 := h.bit 10
  have r11 := h.bit 11
  have r12 := h.bit 12
  have r13 := h.bit 13
  have r14 := h.bit 14
  have r15 := h.bit 15
  have r16 := h.bit 16
  have r17 := h.bit 17
  have r18 := h.bit 18
  have r19 := h.bit 19
  have r20 := h.bit 20
  have r21 := h.bit 21
  have r22 := h.bit 22
  have r23 := h.bit 23
  have r24 := h.bit 24
  have r25 := h.bit 25
  have r26 := h.bit 26
  have r27 := h.bit 27
  have r28 := h.bit 28
  have r29 := h.bit 29
  have r30 := h.bit 30
  have r31 := h.bit 31
  obtain ⟨e0,t0⟩ := h.port 0 (by decide)
  rw [show neighbors 0 = [1,2,4,8,16] from by decide +kernel] at t0
  obtain ⟨e3,t3⟩ := h.port 3 (by decide)
  rw [show neighbors 3 = [1,2,7,11,19] from by decide +kernel] at t3
  obtain ⟨e13,t13⟩ := h.port 13 (by decide)
  rw [show neighbors 13 = [5,9,12,15,29] from by decide +kernel] at t13
  obtain ⟨e14,t14⟩ := h.port 14 (by decide)
  rw [show neighbors 14 = [6,10,12,15,30] from by decide +kernel] at t14
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t0 t3 t13 t14
  omega
set_option maxHeartbeats 50000000 in
theorem case2105353 (f : N → ℤ) (h : Wide.Shape 4 2105353 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    False := by
  have r0 := h.bit 0
  have r1 := h.bit 1
  have r2 := h.bit 2
  have r3 := h.bit 3
  have r4 := h.bit 4
  have r5 := h.bit 5
  have r6 := h.bit 6
  have r7 := h.bit 7
  have r8 := h.bit 8
  have r9 := h.bit 9
  have r10 := h.bit 10
  have r11 := h.bit 11
  have r12 := h.bit 12
  have r13 := h.bit 13
  have r14 := h.bit 14
  have r15 := h.bit 15
  have r16 := h.bit 16
  have r17 := h.bit 17
  have r18 := h.bit 18
  have r19 := h.bit 19
  have r20 := h.bit 20
  have r21 := h.bit 21
  have r22 := h.bit 22
  have r23 := h.bit 23
  have r24 := h.bit 24
  have r25 := h.bit 25
  have r26 := h.bit 26
  have r27 := h.bit 27
  have r28 := h.bit 28
  have r29 := h.bit 29
  have r30 := h.bit 30
  have r31 := h.bit 31
  obtain ⟨e0,t0⟩ := h.port 0 (by decide)
  rw [show neighbors 0 = [1,2,4,8,16] from by decide +kernel] at t0
  obtain ⟨e3,t3⟩ := h.port 3 (by decide)
  rw [show neighbors 3 = [1,2,7,11,19] from by decide +kernel] at t3
  obtain ⟨e13,t13⟩ := h.port 13 (by decide)
  rw [show neighbors 13 = [5,9,12,15,29] from by decide +kernel] at t13
  obtain ⟨e21,t21⟩ := h.port 21 (by decide)
  rw [show neighbors 21 = [5,17,20,23,29] from by decide +kernel] at t21
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t0 t3 t13 t21
  omega
set_option maxHeartbeats 50000000 in
theorem case268443657 (f : N → ℤ) (h : Wide.Shape 4 268443657 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    False := by
  have r0 := h.bit 0
  have r1 := h.bit 1
  have r2 := h.bit 2
  have r3 := h.bit 3
  have r4 := h.bit 4
  have r5 := h.bit 5
  have r6 := h.bit 6
  have r7 := h.bit 7
  have r8 := h.bit 8
  have r9 := h.bit 9
  have r10 := h.bit 10
  have r11 := h.bit 11
  have r12 := h.bit 12
  have r13 := h.bit 13
  have r14 := h.bit 14
  have r15 := h.bit 15
  have r16 := h.bit 16
  have r17 := h.bit 17
  have r18 := h.bit 18
  have r19 := h.bit 19
  have r20 := h.bit 20
  have r21 := h.bit 21
  have r22 := h.bit 22
  have r23 := h.bit 23
  have r24 := h.bit 24
  have r25 := h.bit 25
  have r26 := h.bit 26
  have r27 := h.bit 27
  have r28 := h.bit 28
  have r29 := h.bit 29
  have r30 := h.bit 30
  have r31 := h.bit 31
  obtain ⟨e0,t0⟩ := h.port 0 (by decide)
  rw [show neighbors 0 = [1,2,4,8,16] from by decide +kernel] at t0
  obtain ⟨e3,t3⟩ := h.port 3 (by decide)
  rw [show neighbors 3 = [1,2,7,11,19] from by decide +kernel] at t3
  obtain ⟨e13,t13⟩ := h.port 13 (by decide)
  rw [show neighbors 13 = [5,9,12,15,29] from by decide +kernel] at t13
  obtain ⟨e28,t28⟩ := h.port 28 (by decide)
  rw [show neighbors 28 = [12,20,24,29,30] from by decide +kernel] at t28
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t0 t3 t13 t28
  omega
set_option maxHeartbeats 50000000 in
theorem case2415919113 (f : N → ℤ) (h : Wide.Shape 4 2415919113 f) (hExcess : score f (side false) > 4 ∨ score f (side true) > 4) :
    False := by
  have r0 := h.bit 0
  have r1 := h.bit 1
  have r2 := h.bit 2
  have r3 := h.bit 3
  have r4 := h.bit 4
  have r5 := h.bit 5
  have r6 := h.bit 6
  have r7 := h.bit 7
  have r8 := h.bit 8
  have r9 := h.bit 9
  have r10 := h.bit 10
  have r11 := h.bit 11
  have r12 := h.bit 12
  have r13 := h.bit 13
  have r14 := h.bit 14
  have r15 := h.bit 15
  have r16 := h.bit 16
  have r17 := h.bit 17
  have r18 := h.bit 18
  have r19 := h.bit 19
  have r20 := h.bit 20
  have r21 := h.bit 21
  have r22 := h.bit 22
  have r23 := h.bit 23
  have r24 := h.bit 24
  have r25 := h.bit 25
  have r26 := h.bit 26
  have r27 := h.bit 27
  have r28 := h.bit 28
  have r29 := h.bit 29
  have r30 := h.bit 30
  have r31 := h.bit 31
  obtain ⟨e0,t0⟩ := h.port 0 (by decide)
  rw [show neighbors 0 = [1,2,4,8,16] from by decide +kernel] at t0
  obtain ⟨e3,t3⟩ := h.port 3 (by decide)
  rw [show neighbors 3 = [1,2,7,11,19] from by decide +kernel] at t3
  obtain ⟨e28,t28⟩ := h.port 28 (by decide)
  rw [show neighbors 28 = [12,20,24,29,30] from by decide +kernel] at t28
  obtain ⟨e31,t31⟩ := h.port 31 (by decide)
  rw [show neighbors 31 = [15,23,27,29,30] from by decide +kernel] at t31
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0 hExcess
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1 hExcess
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total hExcess t0 t3 t28 t31
  omega
end Extra
end Q6TwoAxis.Pair26
