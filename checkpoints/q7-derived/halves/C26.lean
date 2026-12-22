import F26
import I26

namespace Q6TwoAxis.Pair26
open Area

set_option maxHeartbeats 14000000 in
theorem case1 (f : N → ℤ) (h : Shape 1 1 f) :
    ∃ l ∈ family 1, ∀ i, i ∈ l ↔ f i = 1 := by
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
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 3 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0
  have core : score f [1,2,4,8,16] = (3 : Nat) ∧ score f [3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] = (2 : Nat) ∧ f 0 = 0 ∧ f 7 = 0 ∧ f 11 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨s0,s1,z0,z7,z11,z13,z14,z19,z21,z22,z25,z26,z28,z31⟩ := core
  have p0 := pick f h.bit [1,2,4,8,16] 3 s0
  have p1 := pick f h.bit [3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] 2 s1
  let yes : List N := []
  let no : List N := [0,7,11,13,14,19,21,22,25,26,28,31]
  let extra : List N := [1,2,4,8,16] ++ [3,5,6,9,10,12,15,17,18,20,23,24,27,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp [yes]) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z7,z11,z13,z14,z19,z21,z22,z25,z26,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket1
  unfold bucket1
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case9 (f : N → ℤ) (h : Shape 2 9 f) :
    ∃ l ∈ family 9, ∀ i, i ∈ l ↔ f i = 1 := by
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
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3
  have core : f 1 = 1 ∧ f 2 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [5,6,9,10,12,15,17,18,20,23,24,27,29,30] = (2 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,s0,s1,s2,z0,z3,z13,z14,z21,z22,z25,z26,z28,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [5,6,9,10,12,15,17,18,20,23,24,27,29,30] 2 s2
  let yes : List N := [1,2]
  let no : List N := [0,3,13,14,21,22,25,26,28,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [5,6,9,10,12,15,17,18,20,23,24,27,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z13,z14,z21,z22,z25,z26,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket9
  unfold bucket9
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case129 (f : N → ℤ) (h : Shape 2 129 f) :
    ∃ l ∈ family 129, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e7,t7⟩ := h.port 7 (by decide)
  rw [show neighbors 7 = [3,5,6,15,23] from by decide +kernel] at t7
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t7
  have core : score f [1,2,4,8,16] = (3 : Nat) ∧ score f [3,5,6,15,23] = (3 : Nat) ∧ f 0 = 0 ∧ f 7 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 11 = 0 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨s0,s1,z0,z7,z9,z10,z11,z12,z13,z14,z17,z18,z19,z20,z21,z22,z24,z25,z26,z27,z28,z29,z30,z31⟩ := core
  have p0 := pick f h.bit [1,2,4,8,16] 3 s0
  have p1 := pick f h.bit [3,5,6,15,23] 3 s1
  let yes : List N := []
  let no : List N := [0,7,9,10,11,12,13,14,17,18,19,20,21,22,24,25,26,27,28,29,30,31]
  let extra : List N := [1,2,4,8,16] ++ [3,5,6,15,23]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp [yes]) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z7,z9,z10,z11,z12,z13,z14,z17,z18,z19,z20,z21,z22,z24,z25,z26,z27,z28,z29,z30,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket129
  unfold bucket129
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case2147483649 (f : N → ℤ) (h : Shape 2 2147483649 f) :
    ∃ l ∈ family 2147483649, ∀ i, i ∈ l ↔ f i = 1 := by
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
  obtain ⟨e31,t31⟩ := h.port 31 (by decide)
  rw [show neighbors 31 = [15,23,27,29,30] from by decide +kernel] at t31
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t31
  have core : score f [1,2,4,8,16] = (3 : Nat) ∧ score f [15,23,27,29,30] = (3 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 7 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 11 = 0 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨s0,s1,z0,z3,z5,z6,z7,z9,z10,z11,z12,z13,z14,z17,z18,z19,z20,z21,z22,z24,z25,z26,z28,z31⟩ := core
  have p0 := pick f h.bit [1,2,4,8,16] 3 s0
  have p1 := pick f h.bit [15,23,27,29,30] 3 s1
  let yes : List N := []
  let no : List N := [0,3,5,6,7,9,10,11,12,13,14,17,18,19,20,21,22,24,25,26,28,31]
  let extra : List N := [1,2,4,8,16] ++ [15,23,27,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp [yes]) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z5,z6,z7,z9,z10,z11,z12,z13,z14,z17,z18,z19,z20,z21,z22,z24,z25,z26,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket2147483649
  unfold bucket2147483649
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case22 (f : N → ℤ) (h : Shape 3 22 f) :
    ∃ l ∈ family 22, ∀ i, i ∈ l ↔ f i = 1 := by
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
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t1 t2 t4
  have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [7,8,11,13,14,16,19,21,22,25,26,28,31] = (3 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b0,b3,b5,b6,s0,z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
  have p0 := pick f h.bit [7,8,11,13,14,16,19,21,22,25,26,28,31] 3 s0
  let yes : List N := [0,3,5,6]
  let no : List N := [1,2,4,9,10,12,15,17,18,20,23,24,27,29,30]
  let extra : List N := [7,8,11,13,14,16,19,21,22,25,26,28,31]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket22
  unfold bucket22
  refine List.mem_map.mpr ⟨_,p0,?_⟩
  rfl

set_option maxHeartbeats 14000000 in
theorem case8201 (f : N → ℤ) (h : Shape 3 8201 f) :
    ∃ l ∈ family 8201, ∀ i, i ∈ l ↔ f i = 1 := by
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
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t13
  have core : f 1 = 1 ∧ f 2 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [5,9,12,15,29] = (3 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 6 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,s0,s1,s2,z0,z3,z6,z10,z13,z14,z17,z18,z20,z21,z22,z23,z24,z25,z26,z27,z28,z30,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [5,9,12,15,29] 3 s2
  let yes : List N := [1,2]
  let no : List N := [0,3,6,10,13,14,17,18,20,21,22,23,24,25,26,27,28,30,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [5,9,12,15,29]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z6,z10,z13,z14,z17,z18,z20,z21,z22,z23,z24,z25,z26,z27,z28,z30,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket8201
  unfold bucket8201
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case268435465 (f : N → ℤ) (h : Shape 3 268435465 f) :
    ∃ l ∈ family 268435465, ∀ i, i ∈ l ↔ f i = 1 := by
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
  have cap0 := h.cap false
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t28
  have core : f 1 = 1 ∧ f 2 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [12,20,24,29,30] = (3 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,s0,s1,s2,z0,z3,z5,z6,z9,z10,z13,z14,z15,z17,z18,z21,z22,z23,z25,z26,z27,z28,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [12,20,24,29,30] 3 s2
  let yes : List N := [1,2]
  let no : List N := [0,3,5,6,9,10,13,14,15,17,18,21,22,23,25,26,27,28,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [12,20,24,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z5,z6,z9,z10,z13,z14,z15,z17,z18,z21,z22,z23,z25,z26,z27,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket268435465
  unfold bucket268435465
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_map.mpr ⟨_,p2,?_⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case105 (f : N → ℤ) (h : Shape 4 105 f) :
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
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t5 t6
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 4 = 1 ∧ f 7 = 1 ∧ score f [9,10,12,15,17,18,20,23,24,27,29,30] = (4 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 8 = 0 ∧ f 11 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 16 = 0 ∧ f 19 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b4,b7,s0,z0,z3,z5,z6,z8,z11,z13,z14,z16,z19,z21,z22,z25,z26,z28,z31⟩ := core
  have p0 := pick f h.bit [9,10,12,15,17,18,20,23,24,27,29,30] 4 s0
  let yes : List N := [1,2,4,7]
  let no : List N := [0,3,5,6,8,11,13,14,16,19,21,22,25,26,28,31]
  let extra : List N := [9,10,12,15,17,18,20,23,24,27,29,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2,b4,b7⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z5,z6,z8,z11,z13,z14,z16,z19,z21,z22,z25,z26,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket105
  unfold bucket105
  refine List.mem_map.mpr ⟨_,p0,?_⟩
  rfl

set_option maxHeartbeats 14000000 in
theorem case32790 (f : N → ℤ) (h : Shape 4 32790 f) :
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
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t1 t2 t4 t15
  by_cases branch : score f [7,11,13,14,31] = 4
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [7,11,13,14,31] = (4 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at branch
      omega
    obtain ⟨b0,b3,b5,b6,s0,z1,z2,z4,z8,z9,z10,z12,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [7,11,13,14,31] 4 s0
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,8,9,10,12,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
    let extra : List N := [7,11,13,14,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z8,z9,z10,z12,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨_,p0,?_⟩
    rfl
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [7,11,13,14,31] = (3 : Nat) ∧ score f [8,16,19,21,22,25,26,28] = (1 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at branch
      omega
    obtain ⟨b0,b3,b5,b6,s0,s1,z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
    have p0 := pick f h.bit [7,11,13,14,31] 3 s0
    have p1 := pick f h.bit [8,16,19,21,22,25,26,28] 1 s1
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,9,10,12,15,17,18,20,23,24,27,29,30]
    let extra : List N := [7,11,13,14,31] ++ [8,16,19,21,22,25,26,28]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket32790
    unfold bucket32790
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case16777238 (f : N → ℤ) (h : Shape 4 16777238 f) :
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
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t1 t2 t4 t24
  by_cases branch : score f [8,16,25,26,28] = 4
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [8,16,25,26,28] = (4 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 7 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 11 = 0 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 19 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at branch
      omega
    obtain ⟨b0,b3,b5,b6,s0,z1,z2,z4,z7,z9,z10,z11,z12,z13,z14,z15,z17,z18,z19,z20,z21,z22,z23,z24,z27,z29,z30,z31⟩ := core
    have p0 := pick f h.bit [8,16,25,26,28] 4 s0
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,27,29,30,31]
    let extra : List N := [8,16,25,26,28]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z7,z9,z10,z11,z12,z13,z14,z15,z17,z18,z19,z20,z21,z22,z23,z24,z27,z29,z30,z31⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket16777238
    unfold bucket16777238
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨_,p0,?_⟩
    rfl
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [8,16,25,26,28] = (3 : Nat) ∧ score f [7,11,13,14,19,21,22,31] = (1 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at branch
      omega
    obtain ⟨b0,b3,b5,b6,s0,s1,z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
    have p0 := pick f h.bit [8,16,25,26,28] 3 s0
    have p1 := pick f h.bit [7,11,13,14,19,21,22,31] 1 s1
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,9,10,12,15,17,18,20,23,24,27,29,30]
    let extra : List N := [8,16,25,26,28] ++ [7,11,13,14,19,21,22,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket16777238
    unfold bucket16777238
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case134217750 (f : N → ℤ) (h : Shape 4 134217750 f) :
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
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t1 t2 t4 t27
  by_cases branch : score f [11,19,25,26,31] = 4
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [11,19,25,26,31] = (4 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 7 = 0 ∧ f 8 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 15 = 0 ∧ f 16 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at branch
      omega
    obtain ⟨b0,b3,b5,b6,s0,z1,z2,z4,z7,z8,z9,z10,z12,z13,z14,z15,z16,z17,z18,z20,z21,z22,z23,z24,z27,z28,z29,z30⟩ := core
    have p0 := pick f h.bit [11,19,25,26,31] 4 s0
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,7,8,9,10,12,13,14,15,16,17,18,20,21,22,23,24,27,28,29,30]
    let extra : List N := [11,19,25,26,31]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z7,z8,z9,z10,z12,z13,z14,z15,z16,z17,z18,z20,z21,z22,z23,z24,z27,z28,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket134217750
    unfold bucket134217750
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨_,p0,?_⟩
    rfl
  · have core : f 0 = 1 ∧ f 3 = 1 ∧ f 5 = 1 ∧ f 6 = 1 ∧ score f [11,19,25,26,31] = (3 : Nat) ∧ score f [7,8,13,14,16,21,22,28] = (1 : Nat) ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 4 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 12 = 0 ∧ f 15 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 27 = 0 ∧ f 29 = 0 ∧ f 30 = 0 := by
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at branch
      omega
    obtain ⟨b0,b3,b5,b6,s0,s1,z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩ := core
    have p0 := pick f h.bit [11,19,25,26,31] 3 s0
    have p1 := pick f h.bit [7,8,13,14,16,21,22,28] 1 s1
    let yes : List N := [0,3,5,6]
    let no : List N := [1,2,4,9,10,12,15,17,18,20,23,24,27,29,30]
    let extra : List N := [11,19,25,26,31] ++ [7,8,13,14,16,21,22,28]
    have full := liftH extra yes no f (by decide +kernel) (by
        simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b0,b3,b5,b6⟩) (by
        simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z1,z2,z4,z9,z10,z12,z15,z17,z18,z20,z23,z24,z27,z29,z30⟩)
    refine ⟨yes ++ takeH f extra,?_,full⟩
    show _ ∈ bucket134217750
    unfold bucket134217750
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,p0,List.mem_map.mpr ⟨_,p1,?_⟩⟩
    simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case24585 (f : N → ℤ) (h : Shape 4 24585 f) :
    ∃ l ∈ family 24585, ∀ i, i ∈ l ↔ f i = 1 := by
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
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t13 t14
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 12 = 1 ∧ f 15 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [5,9,29] = (1 : Nat) ∧ score f [6,10,30] = (1 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 20 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b12,b15,s0,s1,s2,s3,z0,z3,z13,z14,z17,z18,z20,z21,z22,z23,z24,z25,z26,z27,z28,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [5,9,29] 1 s2
  have p3 := pick f h.bit [6,10,30] 1 s3
  let yes : List N := [1,2,12,15]
  let no : List N := [0,3,13,14,17,18,20,21,22,23,24,25,26,27,28,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [5,9,29] ++ [6,10,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2,b12,b15⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z13,z14,z17,z18,z20,z21,z22,z23,z24,z25,z26,z27,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket24585
  unfold bucket24585
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_flatMap.mpr ⟨_,p2,List.mem_map.mpr ⟨_,p3,?_⟩⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case2105353 (f : N → ℤ) (h : Shape 4 2105353 f) :
    ∃ l ∈ family 2105353, ∀ i, i ∈ l ↔ f i = 1 := by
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
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t13 t21
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 5 = 1 ∧ f 29 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [9,12,15] = (1 : Nat) ∧ score f [17,20,23] = (1 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 6 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 18 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 24 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 30 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b5,b29,s0,s1,s2,s3,z0,z3,z6,z10,z13,z14,z18,z21,z22,z24,z25,z26,z27,z28,z30,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [9,12,15] 1 s2
  have p3 := pick f h.bit [17,20,23] 1 s3
  let yes : List N := [1,2,5,29]
  let no : List N := [0,3,6,10,13,14,18,21,22,24,25,26,27,28,30,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [9,12,15] ++ [17,20,23]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2,b5,b29⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z6,z10,z13,z14,z18,z21,z22,z24,z25,z26,z27,z28,z30,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket2105353
  unfold bucket2105353
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_flatMap.mpr ⟨_,p2,List.mem_map.mpr ⟨_,p3,?_⟩⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case268443657 (f : N → ℤ) (h : Shape 4 268443657 f) :
    ∃ l ∈ family 268443657, ∀ i, i ∈ l ↔ f i = 1 := by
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
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t13 t28
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 12 = 1 ∧ f 29 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [5,9,15] = (1 : Nat) ∧ score f [20,24,30] = (1 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 6 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 23 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 27 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b12,b29,s0,s1,s2,s3,z0,z3,z6,z10,z13,z14,z17,z18,z21,z22,z23,z25,z26,z27,z28,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [5,9,15] 1 s2
  have p3 := pick f h.bit [20,24,30] 1 s3
  let yes : List N := [1,2,12,29]
  let no : List N := [0,3,6,10,13,14,17,18,21,22,23,25,26,27,28,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [5,9,15] ++ [20,24,30]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2,b12,b29⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z6,z10,z13,z14,z17,z18,z21,z22,z23,z25,z26,z27,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket268443657
  unfold bucket268443657
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_flatMap.mpr ⟨_,p2,List.mem_map.mpr ⟨_,p3,?_⟩⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

set_option maxHeartbeats 14000000 in
theorem case2415919113 (f : N → ℤ) (h : Shape 4 2415919113 f) :
    ∃ l ∈ family 2415919113, ∀ i, i ∈ l ↔ f i = 1 := by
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
  rw [show side false = [0,3,5,6,9,10,12,15,17,18,20,23,24,27,29,30] from by decide +kernel] at cap0
  have cap1 := h.cap true
  rw [show side true = [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31] from by decide +kernel] at cap1
  have total := h.total
  rw [show List.finRange 32 = ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List N) from by decide +kernel] at total
  change score f _ ≤ 4 at cap0 cap1
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap0 cap1 total t0 t3 t28 t31
  have core : f 1 = 1 ∧ f 2 = 1 ∧ f 29 = 1 ∧ f 30 = 1 ∧ score f [4,8,16] = (1 : Nat) ∧ score f [7,11,19] = (1 : Nat) ∧ score f [12,20,24] = (1 : Nat) ∧ score f [15,23,27] = (1 : Nat) ∧ f 0 = 0 ∧ f 3 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 9 = 0 ∧ f 10 = 0 ∧ f 13 = 0 ∧ f 14 = 0 ∧ f 17 = 0 ∧ f 18 = 0 ∧ f 21 = 0 ∧ f 22 = 0 ∧ f 25 = 0 ∧ f 26 = 0 ∧ f 28 = 0 ∧ f 31 = 0 := by
    simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  obtain ⟨b1,b2,b29,b30,s0,s1,s2,s3,z0,z3,z5,z6,z9,z10,z13,z14,z17,z18,z21,z22,z25,z26,z28,z31⟩ := core
  have p0 := pick f h.bit [4,8,16] 1 s0
  have p1 := pick f h.bit [7,11,19] 1 s1
  have p2 := pick f h.bit [12,20,24] 1 s2
  have p3 := pick f h.bit [15,23,27] 1 s3
  let yes : List N := [1,2,29,30]
  let no : List N := [0,3,5,6,9,10,13,14,17,18,21,22,25,26,28,31]
  let extra : List N := [4,8,16] ++ [7,11,19] ++ [12,20,24] ++ [15,23,27]
  have full := liftH extra yes no f (by decide +kernel) (by
      simp only [yes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨b1,b2,b29,b30⟩) (by
      simp only [no,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true]; exact ⟨z0,z3,z5,z6,z9,z10,z13,z14,z17,z18,z21,z22,z25,z26,z28,z31⟩)
  refine ⟨yes ++ takeH f extra,?_,full⟩
  show _ ∈ bucket2415919113
  unfold bucket2415919113
  refine List.mem_flatMap.mpr ⟨_,p0,List.mem_flatMap.mpr ⟨_,p1,List.mem_flatMap.mpr ⟨_,p2,List.mem_map.mpr ⟨_,p3,?_⟩⟩⟩⟩
  simp only [extra,yes,takeH,List.filter_append,List.nil_append,List.append_assoc]

end Q6TwoAxis.Pair26
