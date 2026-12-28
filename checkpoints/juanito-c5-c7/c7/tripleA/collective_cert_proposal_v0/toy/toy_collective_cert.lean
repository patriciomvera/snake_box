/-
  TOY SYNTHETIC EXAMPLE — NOT A SUBMISSION — PROPOSED FORMAT DEMONSTRATION ONLY
  Demonstrates the theorem-only collective certificate pattern under Lean 4.33.1:
  - Reduction declares ONLY H1..H3 (no extra def/abbrev/structure/inductive/class/instance)
    plus a single theorem `coll_valid` proving a packed List Nat of derived bitmask clauses.
  - Each individual target projects its exact clause by kernel-checked `List.Mem` (`by decide`)
    and peels its local hypotheses without repeating any base-clause or resolution proof.
  - No `native_decide`, no `sorry`, no custom axioms.
-/

namespace ToyCollectiveReduction

def H1 : Prop :=
  ∀ f : Nat → Bool,
    (f 0 = true ∨ f 1 = true) →
    (f 0 = false ∨ f 2 = true) →
    (f 1 = false ∨ f 2 = true) →
    (f 2 = false ∨ f 3 = true) →
    f 1 = false → f 2 = false → False

def H2 : Prop :=
  ∀ f : Nat → Bool,
    (f 0 = true ∨ f 1 = true) →
    (f 0 = false ∨ f 2 = true) →
    (f 1 = false ∨ f 2 = true) →
    (f 2 = false ∨ f 3 = true) →
    f 2 = false → False

def H3 : Prop :=
  ∀ f : Nat → Bool,
    (f 0 = true ∨ f 1 = true) →
    (f 0 = false ∨ f 2 = true) →
    (f 1 = false ∨ f 2 = true) →
    (f 2 = false ∨ f 3 = true) →
    f 3 = false → False

/-- Theorem-only collective certificate: ZERO top-level defs/structures/inductives.
    Proves validity of the packed List Nat of derived clauses ONCE using local `let`s. -/
theorem coll_valid (f : Nat → Bool)
    (hc0 : f 0 = true ∨ f 1 = true)
    (hc1 : f 0 = false ∨ f 2 = true)
    (hc2 : f 1 = false ∨ f 2 = true)
    (hc3 : f 2 = false ∨ f 3 = true) :
    ∀ c ∈ ([0x14, 0x10, 0x40] : List Nat),
      ∃ b < 8, c.testBit b = true ∧
        (if b % 2 = 0 then f (b / 2) = true else f (b / 2) = false) := by
  let sat : Nat → Prop := fun m =>
    ∃ b < 8, m.testBit b = true ∧
      (if b % 2 = 0 then f (b / 2) = true else f (b / 2) = false)
  let resStep : Nat → Nat → Nat → Nat := fun x y k =>
    (x ^^^ (1 <<< (2 * k))) ||| (y ^^^ (1 <<< (2 * k + 1)))
  have one_testBit_succ : ∀ m : Nat, (1 : Nat).testBit (m + 1) = false := by
    intro m
    rw [Nat.testBit_succ]
    simp
  have res_sound : ∀ x y k, k < 4 →
      x.testBit (2 * k) = true → y.testBit (2 * k + 1) = true →
      sat x → sat y → sat (resStep x y k) := by
    intro x y k hk hx hy ⟨bx, hbx, tbx, hfx⟩ ⟨by_, hby, tby, hfy⟩
    by_cases hfv : f k = true
    · have hne : by_ ≠ 2 * k + 1 := by
        intro heq; subst heq
        have hmod : (2 * k + 1) % 2 = 1 := by omega
        have hdiv : (2 * k + 1) / 2 = k := by omega
        simp [hmod, hdiv] at hfy
        rw [hfv] at hfy; cases hfy
      refine ⟨by_, hby, ?_, hfy⟩
      simp only [resStep, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft]
      by_cases hge : 2 * k + 1 ≤ by_
      · have hpos : by_ - (2 * k + 1) ≥ 1 := by omega
        have hbit : (1 : Nat).testBit (by_ - (2 * k + 1)) = false := by
          cases hd : by_ - (2 * k + 1) with
          | zero => omega
          | succ m => exact one_testBit_succ m
        simp [hge, hbit, tby]
      · simp [hge, tby]
    · have hff : f k = false := by cases hf : f k <;> simp_all
      have hne : bx ≠ 2 * k := by
        intro heq; subst heq
        have hmod : (2 * k) % 2 = 0 := by omega
        have hdiv : (2 * k) / 2 = k := by omega
        simp [hmod, hdiv] at hfx
        rw [hff] at hfx; cases hfx
      refine ⟨bx, hbx, ?_, hfx⟩
      simp only [resStep, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft]
      by_cases hge : 2 * k ≤ bx
      · have hpos : bx - 2 * k ≥ 1 := by omega
        have hbit : (1 : Nat).testBit (bx - 2 * k) = false := by
          cases hd : bx - 2 * k with
          | zero => omega
          | succ m => exact one_testBit_succ m
        simp [hge, hbit, tbx]
      · simp [hge, tbx]
  have hs0 : sat 0x5 := by
    rcases hc0 with h | h
    · exact ⟨0, by decide, by decide, by simpa using h⟩
    · exact ⟨2, by decide, by decide, by simpa using h⟩
  have hs1 : sat 0x12 := by
    rcases hc1 with h | h
    · exact ⟨1, by decide, by decide, by simpa using h⟩
    · exact ⟨4, by decide, by decide, by simpa using h⟩
  have hs2 : sat 0x18 := by
    rcases hc2 with h | h
    · exact ⟨3, by decide, by decide, by simpa using h⟩
    · exact ⟨4, by decide, by decide, by simpa using h⟩
  have hs3 : sat 0x60 := by
    rcases hc3 with h | h
    · exact ⟨5, by decide, by decide, by simpa using h⟩
    · exact ⟨6, by decide, by decide, by simpa using h⟩
  have he0 : sat 0x14 := res_sound 0x5 0x12 0 (by decide) (by decide) (by decide) hs0 hs1
  have he1 : sat 0x10 := res_sound 0x14 0x18 1 (by decide) (by decide) (by decide) he0 hs2
  have he2 : sat 0x40 := res_sound 0x10 0x60 2 (by decide) (by decide) (by decide) he1 hs3
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact he0
  · exact he1
  · exact he2

end ToyCollectiveReduction

-- Individual target projections (each would live in its own proofs/<target>.lean):

theorem toy_target_H1 : ToyCollectiveReduction.H1 := by
  intro f hc0 hc1 hc2 hc3 h1 h2
  obtain ⟨b, hb, htb, hsat⟩ :=
    ToyCollectiveReduction.coll_valid f hc0 hc1 hc2 hc3 0x14 (by decide)
  have hbits : ∀ k < 8, Nat.testBit 0x14 k = true → k = 2 ∨ k = 4 := by decide
  rcases hbits b hb htb with rfl | rfl
  · simp [h1] at hsat
  · simp [h2] at hsat

theorem toy_target_H2 : ToyCollectiveReduction.H2 := by
  intro f hc0 hc1 hc2 hc3 h2
  obtain ⟨b, hb, htb, hsat⟩ :=
    ToyCollectiveReduction.coll_valid f hc0 hc1 hc2 hc3 0x10 (by decide)
  have hbits : ∀ k < 8, Nat.testBit 0x10 k = true → k = 4 := by decide
  have r := hbits b hb htb
  subst r
  simp [h2] at hsat

theorem toy_target_H3 : ToyCollectiveReduction.H3 := by
  intro f hc0 hc1 hc2 hc3 h3
  obtain ⟨b, hb, htb, hsat⟩ :=
    ToyCollectiveReduction.coll_valid f hc0 hc1 hc2 hc3 0x40 (by decide)
  have hbits : ∀ k < 8, Nat.testBit 0x40 k = true → k = 6 := by decide
  have r := hbits b hb htb
  subst r
  simp [h3] at hsat

#print axioms ToyCollectiveReduction.coll_valid
#print axioms toy_target_H1
#print axioms toy_target_H2
#print axioms toy_target_H3
