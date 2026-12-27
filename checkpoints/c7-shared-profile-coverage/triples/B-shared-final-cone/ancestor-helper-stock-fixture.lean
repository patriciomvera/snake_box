import Lean
-- Theorem-only helpers for insertion inside the exact namespace of a NEW genuine reduction.
-- Proof terms/tactic bodies are extracted from the already accepted V36a33 replay.
-- Expanded predicate/operation definitions below are definitionally equal to Replay.Sat/merge/res.
-- This formatting candidate is NOT yet checked as a new OMA reduction.

theorem q7_clause_resolve {f : Nat → Bool} {x y : Nat}
    (a : ∃ i, x.testBit i = true ∧ f (i/2) = (i%2 == 0))
    (b : ∃ i, y.testBit i = true ∧ f (i/2) = (i%2 == 0))
    (k : Nat) :
    ∃ i, ((x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))).testBit i = true ∧
      f (i/2) = (i%2 == 0) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [Nat.testBit_or,Nat.testBit_xor,u,h],e⟩

theorem q7_clause_or {f : Nat → Bool} {x y : Nat}
    (a : ∃ i, x.testBit i = true ∧ f (i/2) = (i%2 == 0)) :
    ∃ i, (x ||| y).testBit i = true ∧ f (i/2) = (i%2 == 0) := by
  obtain ⟨i,h,e⟩ := a
  exact ⟨i,by simp [Nat.testBit_or,h],e⟩

theorem q7_clause_empty {f : Nat → Bool}
    (h : ∃ i, (0:Nat).testBit i = true ∧ f (i/2) = (i%2 == 0)) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a

theorem q7_lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

theorem q7_mask_res_sound {f : Nat → Bool} {mask x y : Nat}
    (maskEven : ∀ k, mask.testBit k = true → k % 2 = 0)
    (a : ∃ i, x.testBit i = true ∧ f (i/2) = (i%2 == 0))
    (b : ∃ i, y.testBit i = true ∧ f (i/2) = (i%2 == 0)) :
    let m := (x &&& (y >>> 1)) &&& mask
    let r := if m != 0 then
      let p := m ^^^ (m &&& (m - 1))
      (x ^^^ p) ||| (y ^^^ (p * 2))
    else
      let m2 := ((x >>> 1) &&& y) &&& mask
      if m2 != 0 then
        let p := m2 ^^^ (m2 &&& (m2 - 1))
        (y ^^^ p) ||| (x ^^^ (p * 2))
      else x ||| y
    ∃ i, r.testBit i = true ∧ f (i/2) = (i%2 == 0) := by
  dsimp only
  split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& mask) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j,hj_bit,hj_eq⟩ := q7_lsb_pow2 _ hm0
    have hmask : mask.testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := maskEven j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq,hj2,show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact q7_clause_resolve a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& mask) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j,hj_bit,hj_eq⟩ := q7_lsb_pow2 _ hm0
      have hmask : mask.testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := maskEven j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq,hj2,show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact q7_clause_resolve b a (j / 2)
    · exact q7_clause_or a

#print axioms q7_mask_res_sound
