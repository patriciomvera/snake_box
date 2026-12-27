#!/usr/bin/env python3
"""
Generate genuine OMA root reductions and ready proof gates for vseven_delivery22 (C7.H1.H2):
  1. reductions/...R1.H1.R1.H2.R1.H2.R1.H2.R1.lean           (root split: 12 groups H1, 2 triples H2, exact geometry H3)
  2. proofs/...R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.lean           (complete exact geometry coverage H3, 199,820 B)
  3. reductions/...R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean     (12-group split: V36a33 H1, U60a21 H2, 10 U-groups H3 + shared theorem-only replay soundness lemmas)
  4. proofs/...R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.lean     (whole-group V36a33 proof, deduplicated shared header)
  5. reductions/...R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean     (2-triple split: TripleA [6,40,48] H1, TripleB [0,3,63] H2)

All derived strictly from Kai's verified 3edbe44c checkpoints/c7-shared-profile-coverage/ sources + existing V36a33 accepted proofs.
Zero new SAT/path searches. Complies with tools/lint.py @ 26b4f6bc (reductions declare only H1..Hk defs + theorem-only helper lemmas).
"""
import hashlib, json, subprocess
from pathlib import Path

GIT_REPO = Path("/workspace/snake-in-the-box-q7/git_delivery_branch")
COMMIT = "3edbe44c2be879a31ccf55ec569c093bc3e17743"
OUT = Path("/workspace/snake-in-the-box-q7/c7_compact_emission_work/v22_gates")
(OUT / "reductions").mkdir(parents=True, exist_ok=True)
(OUT / "proofs").mkdir(parents=True, exist_ok=True)

OLD_ROOT = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1"
NEW_ROOT = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1"

OLD_PARENT = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1"
NEW_PARENT = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1"

def mod(s: str) -> str:
    return "R_" + s.replace(".", "_")

def git_show(rel: str) -> str:
    return subprocess.check_output(["git", "-C", str(GIT_REPO), "show", f"{COMMIT}:{rel}"], text=True)

def retarget(txt: str) -> str:
    return (txt
            .replace(mod(OLD_ROOT), mod(NEW_ROOT))
            .replace(OLD_ROOT, NEW_ROOT))

SHARED_REPLAY_THEOREMS = """
-- Shared theorem-only certified replay soundness lemmas (over built-in Nat; no extra defs/inductives).
-- Reused transitively by all descendant group proofs.
theorem replay_lsb_pow2 (m : Nat) (hm : m ≠ 0) :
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

theorem replay_evenMaskSmall_even (n : Nat) : ∀ k, ((4 ^ n - 1) / 3).testBit k = true → k % 2 = 0 := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  have hsucc : ∀ t, (4 ^ (t + 1) - 1) / 3 = 1 + 4 * ((4 ^ t - 1) / 3) := by
    intro t
    have h4 : 4 ^ (t + 1) = 4 * 4 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    have hge : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by decide)
    obtain ⟨q, hq⟩ := hdiv t
    omega
  induction n with
  | zero => intro k hk; simp at hk
  | succ n ih =>
    intro k hk
    rw [hsucc n] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * ((4 ^ n - 1) / 3)).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * ((4 ^ n - 1) / 3)) / 2 = 2 * ((4 ^ n - 1) / 3) := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * ((4 ^ n - 1) / 3)) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv2 : (1 + 4 * ((4 ^ n - 1) / 3)) / 2 / 2 = (4 ^ n - 1) / 3 := by omega
      rw [hdiv2] at hk
      have := ih k hk
      omega

theorem replay_or_sat {f : Nat → Bool} {x y : Nat}
    (a : ∃ i, x.testBit i = true ∧ f (i / 2) = (i % 2 == 1)) :
    ∃ i, (x ||| y).testBit i = true ∧ f (i / 2) = (i % 2 == 1) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem replay_resolve_sat {f : Nat → Bool} {x y : Nat}
    (a : ∃ i, x.testBit i = true ∧ f (i / 2) = (i % 2 == 1))
    (b : ∃ i, y.testBit i = true ∧ f (i / 2) = (i % 2 == 1))
    (v : Nat) :
    ∃ i, ((x ^^^ (2 ^ (2 * v))) ||| (y ^^^ (2 ^ (2 * v + 1)))).testBit i = true ∧ f (i / 2) = (i % 2 == 1) := by
  obtain ⟨i, hx, ei⟩ := a
  obtain ⟨j, hy, ej⟩ := b
  by_cases hi : i = 2 * v
  · by_cases hj : j = 2 * v + 1
    · rw [hi] at ei; rw [hj] at ej
      have h1 : (2 * v) / 2 = v := by omega
      have h2 : (2 * v + 1) / 2 = v := by omega
      have h3 : (2 * v) % 2 = 0 := by omega
      have h4 : (2 * v + 1) % 2 = 1 := by omega
      rw [h1, h3] at ei; rw [h2, h4] at ej
      simp [ei] at ej
    · refine ⟨j, ?_, ej⟩
      simp [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, hy, Ne.symm hj]
  · refine ⟨i, ?_, ei⟩
    simp [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, hx, Ne.symm hi]
"""

# 1. Root reduction for vseven_delivery22
r_root = git_show(f"checkpoints/c7-shared-profile-coverage/reductions/{OLD_ROOT}.lean")
r_root = r_root.replace(f"import OMAReductions.{mod(OLD_PARENT)}", f"import OMAReductions.{mod(NEW_PARENT)}")
r_root = retarget(r_root)
r_root = r_root.replace(
    f"theorem main : H1 → H2 → H3 → OMA.{mod(OLD_PARENT)}.H2 := by\n  rintro h1 h2 h3 ⟨p,h,z,c,e,_⟩",
    f"theorem main : H1 → H2 → H3 → OMA.{mod(NEW_PARENT)}.H2 := by\n  rintro h1 h2 h3 ⟨p,⟨h,z,c,e,_⟩,_⟩"
)
(OUT / f"reductions/{NEW_ROOT}.lean").write_text(r_root)

# 2. Exact H3 geometric coverage proof
p_h3 = retarget(git_show(f"checkpoints/c7-shared-profile-coverage/proofs/{OLD_ROOT}.H3.lean"))
(OUT / f"proofs/{NEW_ROOT}.H3.lean").write_text(p_h3)

# 3. H1 split reduction (12 groups -> V36a33 + U60a21 + 10 remaining U groups) + shared theorem-only replay soundness lemmas
r_h1 = retarget(git_show(f"checkpoints/c7-shared-profile-coverage/reductions/{OLD_ROOT}.H1.R1.lean"))
end_marker = f"end OMA.{mod(NEW_ROOT)}_H1_R1"
assert end_marker in r_h1
r_h1 = r_h1.replace(end_marker, SHARED_REPLAY_THEOREMS + "\n" + end_marker)
(OUT / f"reductions/{NEW_ROOT}.H1.R1.lean").write_text(r_h1)

# 4. Whole-group V36a33 proof (retargeted from Kai's deduplicated 4-leaf V36a33 candidate)
p_v36 = retarget(git_show(f"checkpoints/c7-shared-profile-coverage/whole-groups/V36a33/proofs/{OLD_ROOT}.H1.R1.H1.lean"))
(OUT / f"proofs/{NEW_ROOT}.H1.R1.H1.lean").write_text(p_v36)

# 5. H2 split reduction (2 triples -> TripleA + TripleB)
r_h2 = retarget(git_show(f"checkpoints/c7-shared-profile-coverage/reductions/{OLD_ROOT}.H2.R1.lean"))
(OUT / f"reductions/{NEW_ROOT}.H2.R1.lean").write_text(r_h2)

manifest = []
for p in sorted(OUT.rglob("*.lean")):
    rel = str(p.relative_to(OUT))
    b = p.read_bytes()
    manifest.append({"file": rel, "bytes": len(b), "sha256": hashlib.sha256(b).hexdigest()})
    print(f"{rel}: {len(b)} B  sha256={manifest[-1]['sha256'][:16]}...")
(OUT / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
