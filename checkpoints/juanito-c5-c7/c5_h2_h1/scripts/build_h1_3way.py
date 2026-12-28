#!/usr/bin/env python3
"""Build genuine 3-way reduction for C5.H2.H1.R1.H1 (n in [7,21,31,61]; 61 closed directly) and its 3 child proofs."""
from pathlib import Path

COL = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_collective")
MONO = COL / "proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.lean"
PARENT_MOD = "OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1"
PARENT_NS  = "OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1"
H1_R1_TARGET = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1"
H1_R1_MOD = "OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1"
H1_R1_NS  = "OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1"

HEADER_COMMON = """  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let tri := fun r : Fin 52 → Fin 6 → Bool =>
    let port := fun u => ∃ i j, s i ≠ s j ∧ r i = u ∧ r j = u
    ∃ u v w, port u ∧ port v ∧ port w ∧ near u v ∧ near u w ∧ near v w
  ¬tri q →
  let has := fun (r : Fin 52 → Fin 6 → Bool) (n : Nat) =>
    ∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => n.testBit h.val) ∧ r j = (fun h : Fin 6 => n.testBit h.val)"""

H1_BODY = HEADER_COMMON + """
  has q 0 → has q 12 → has q 48 → has q 31 →
  ∃ v : Fin 52 → Fin 6 → Bool,
    (∀ i j, s i = s j → v i = v j → i = j) ∧
    (∀ i j, ((s i = s j ∧ edge (v i) (v j)) ∨ (s i ≠ s j ∧ v i = v j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    ((∀ m ∈ ([0, 12, 48, 61] : List Nat), has v m) ∨
     (∀ m ∈ ([0, 12, 31, 47, 48] : List Nat), has v m) ∨
     (∀ m ∈ ([0, 12, 48, 60, 31] : List Nat), has v m) ∨
     (∃ y ∈ ([7, 19, 21, 35, 37, 55] : List Nat), ∀ m ∈ ([0, 12, 48, 31, y] : List Nat), has v m))"""

H2_BODY = HEADER_COMMON + """
  has q 0 → has q 12 → has q 48 → has q 21 →
  ∃ v : Fin 52 → Fin 6 → Bool,
    (∀ i j, s i = s j → v i = v j → i = j) ∧
    (∀ i j, ((s i = s j ∧ edge (v i) (v j)) ∨ (s i ≠ s j ∧ v i = v j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    ¬tri v ∧
    ((∀ m ∈ ([0, 12, 48, 31] : List Nat), has v m) ∨
     (∀ m ∈ ([0, 12, 48, 61] : List Nat), has v m) ∨
     (∀ m ∈ ([0, 12, 48, 60, 21] : List Nat), has v m) ∨
     (∃ y ∈ ([7, 11, 22, 25, 26, 41, 42] : List Nat), ∀ m ∈ ([0, 12, 48, 21, y] : List Nat), has v m))"""

H3_BODY = HEADER_COMMON + """
  has q 0 → has q 12 → has q 48 → has q 7 →
  ∃ v : Fin 52 → Fin 6 → Bool,
    (∀ i j, s i = s j → v i = v j → i = j) ∧
    (∀ i j, ((s i = s j ∧ edge (v i) (v j)) ∨ (s i ≠ s j ∧ v i = v j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    ¬tri v ∧
    ((∀ m ∈ ([0, 12, 48, 21] : List Nat), has v m) ∨
     (∀ m ∈ ([0, 12, 48, 31] : List Nat), has v m) ∨
     (∀ m ∈ ([0, 12, 48, 61] : List Nat), has v m) ∨
     (∃ y ∈ ([11, 19] : List Nat), ∀ m ∈ ([0, 12, 48, 7, y] : List Nat), has v m))"""

for name, body in [("H1", H1_BODY), ("H2", H2_BODY), ("H3", H3_BODY)]:
    print(f"{name} length: {len(body)} chars")
    assert len(body) <= 2000, f"{name} too long: {len(body)}"

H1_R1_SRC = f"""import {PARENT_MOD}
import Mathlib

namespace {H1_R1_NS}

def H1 : Prop :=
{H1_BODY}

def H2 : Prop :=
{H2_BODY}

def H3 : Prop :=
{H3_BODY}

theorem main : H1 → H2 → H3 → {PARENT_NS}.H1 := by
  intro h1 h2 h3
  intro s q inj adj a b c d e f sum b2 c2 d2 e2 shape _ _ _ nt _ p0 p12 p48 n hn pn
  have from31 : ∀ (r : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → r i = r j → i = j) →
      (∀ i j, ((s i = s j ∧ (∃ k : Fin 6, r i k ≠ r j k ∧ ∀ t, t ≠ k → r i t = r j t)) ∨ (s i ≠ s j ∧ r i = r j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ¬(∃ u v w, (∃ i j, s i ≠ s j ∧ r i = u ∧ r j = u) ∧
                 (∃ i j, s i ≠ s j ∧ r i = v ∧ r j = v) ∧
                 (∃ i j, s i ≠ s j ∧ r i = w ∧ r j = w) ∧
                 (u ≠ v ∧ ∃ x : Fin 6 → Bool, (∃ k : Fin 6, u k ≠ x k ∧ ∀ t, t ≠ k → u t = x t) ∧ (∃ k : Fin 6, v k ≠ x k ∧ ∀ t, t ≠ k → v t = x t)) ∧
                 (u ≠ w ∧ ∃ x : Fin 6 → Bool, (∃ k : Fin 6, u k ≠ x k ∧ ∀ t, t ≠ k → u t = x t) ∧ (∃ k : Fin 6, w k ≠ x k ∧ ∀ t, t ≠ k → w t = x t)) ∧
                 (v ≠ w ∧ ∃ x : Fin 6 → Bool, (∃ k : Fin 6, v k ≠ x k ∧ ∀ t, t ≠ k → v t = x t) ∧ (∃ k : Fin 6, w k ≠ x k ∧ ∀ t, t ≠ k → w t = x t))) →
      (∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => (0 : Nat).testBit h.val) ∧ r j = (fun h : Fin 6 => (0 : Nat).testBit h.val)) →
      (∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => (12 : Nat).testBit h.val) ∧ r j = (fun h : Fin 6 => (12 : Nat).testBit h.val)) →
      (∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => (48 : Nat).testBit h.val) ∧ r j = (fun h : Fin 6 => (48 : Nat).testBit h.val)) →
      (∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ r j = (fun h : Fin 6 => (31 : Nat).testBit h.val)) →
      ∃ v : Fin 52 → Fin 6 → Bool,
        (∀ i j, s i = s j → v i = v j → i = j) ∧
        (∀ i j, ((s i = s j ∧ (∃ k : Fin 6, v i k ≠ v j k ∧ ∀ t, t ≠ k → v i t = v j t)) ∨ (s i ≠ s j ∧ v i = v j)) ↔
          i.val+1=j.val ∨ j.val+1=i.val) ∧
        ((∀ m ∈ ([0, 12, 48, 61] : List Nat), ∃ i j, s i ≠ s j ∧ v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
         (∀ m ∈ ([0, 12, 31, 47, 48] : List Nat), ∃ i j, s i ≠ s j ∧ v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
         (∃ y ∈ ([21, 31] : List Nat), ∀ m ∈ ([0, 12, 48, 60, y] : List Nat), ∃ i j, s i ≠ s j ∧ v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
         (∃ p ∈ ([(31,7),(31,19),(31,21),(31,35),(31,37),(31,55),(21,7),(21,11),(21,22),(21,25),(21,26),(21,41),(21,42),(7,11),(7,19)] : List (Nat × Nat)), ∀ m ∈ ([0, 12, 48, p.1, p.2] : List Nat), ∃ i j, s i ≠ s j ∧ v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val))) := by
    intro r ri ra rnt r0 r12 r48 r31
    obtain ⟨v, vi, va, hv⟩ := h1 s r ri ra a b c d e f sum b2 c2 d2 e2 shape rnt r0 r12 r48 r31
    rcases hv with h61 | hzh5 | hsq31 | ⟨y, hy, hrem31⟩
    · exact ⟨v, vi, va, Or.inl h61⟩
    · exact ⟨v, vi, va, Or.inr (Or.inl hzh5)⟩
    · exact ⟨v, vi, va, Or.inr (Or.inr (Or.inl ⟨31, by decide, hsq31⟩))⟩
    · exact ⟨v, vi, va, Or.inr (Or.inr (Or.inr ⟨(31, y), by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide, hrem31⟩))⟩
  have from21 : ∀ (r : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → r i = r j → i = j) →
      (∀ i j, ((s i = s j ∧ (∃ k : Fin 6, r i k ≠ r j k ∧ ∀ t, t ≠ k → r i t = r j t)) ∨ (s i ≠ s j ∧ r i = r j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ¬(∃ u v w, (∃ i j, s i ≠ s j ∧ r i = u ∧ r j = u) ∧
                 (∃ i j, s i ≠ s j ∧ r i = v ∧ r j = v) ∧
                 (∃ i j, s i ≠ s j ∧ r i = w ∧ r j = w) ∧
                 (u ≠ v ∧ ∃ x : Fin 6 → Bool, (∃ k : Fin 6, u k ≠ x k ∧ ∀ t, t ≠ k → u t = x t) ∧ (∃ k : Fin 6, v k ≠ x k ∧ ∀ t, t ≠ k → v t = x t)) ∧
                 (u ≠ w ∧ ∃ x : Fin 6 → Bool, (∃ k : Fin 6, u k ≠ x k ∧ ∀ t, t ≠ k → u t = x t) ∧ (∃ k : Fin 6, w k ≠ x k ∧ ∀ t, t ≠ k → w t = x t)) ∧
                 (v ≠ w ∧ ∃ x : Fin 6 → Bool, (∃ k : Fin 6, v k ≠ x k ∧ ∀ t, t ≠ k → v t = x t) ∧ (∃ k : Fin 6, w k ≠ x k ∧ ∀ t, t ≠ k → w t = x t))) →
      (∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => (0 : Nat).testBit h.val) ∧ r j = (fun h : Fin 6 => (0 : Nat).testBit h.val)) →
      (∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => (12 : Nat).testBit h.val) ∧ r j = (fun h : Fin 6 => (12 : Nat).testBit h.val)) →
      (∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => (48 : Nat).testBit h.val) ∧ r j = (fun h : Fin 6 => (48 : Nat).testBit h.val)) →
      (∃ i j, s i ≠ s j ∧ r i = (fun h : Fin 6 => (21 : Nat).testBit h.val) ∧ r j = (fun h : Fin 6 => (21 : Nat).testBit h.val)) →
      ∃ v : Fin 52 → Fin 6 → Bool,
        (∀ i j, s i = s j → v i = v j → i = j) ∧
        (∀ i j, ((s i = s j ∧ (∃ k : Fin 6, v i k ≠ v j k ∧ ∀ t, t ≠ k → v i t = v j t)) ∨ (s i ≠ s j ∧ v i = v j)) ↔
          i.val+1=j.val ∨ j.val+1=i.val) ∧
        ((∀ m ∈ ([0, 12, 48, 61] : List Nat), ∃ i j, s i ≠ s j ∧ v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
         (∀ m ∈ ([0, 12, 31, 47, 48] : List Nat), ∃ i j, s i ≠ s j ∧ v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
         (∃ y ∈ ([21, 31] : List Nat), ∀ m ∈ ([0, 12, 48, 60, y] : List Nat), ∃ i j, s i ≠ s j ∧ v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
         (∃ p ∈ ([(31,7),(31,19),(31,21),(31,35),(31,37),(31,55),(21,7),(21,11),(21,22),(21,25),(21,26),(21,41),(21,42),(7,11),(7,19)] : List (Nat × Nat)), ∀ m ∈ ([0, 12, 48, p.1, p.2] : List Nat), ∃ i j, s i ≠ s j ∧ v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val))) := by
    intro r ri ra rnt r0 r12 r48 r21
    obtain ⟨v, vi, va, vnt, hv⟩ := h2 s r ri ra a b c d e f sum b2 c2 d2 e2 shape rnt r0 r12 r48 r21
    rcases hv with h31v | h61 | hsq21 | ⟨y, hy, hrem21⟩
    · exact from31 v vi va vnt (h31v 0 (by decide)) (h31v 12 (by decide)) (h31v 48 (by decide)) (h31v 31 (by decide))
    · exact ⟨v, vi, va, Or.inl h61⟩
    · exact ⟨v, vi, va, Or.inr (Or.inr (Or.inl ⟨21, by decide, hsq21⟩))⟩
    · exact ⟨v, vi, va, Or.inr (Or.inr (Or.inr ⟨(21, y), by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide, hrem21⟩))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · obtain ⟨v, vi, va, vnt, hv⟩ := h3 s q inj adj a b c d e f sum b2 c2 d2 e2 shape nt p0 p12 p48 pn
    rcases hv with h21v | h31v | h61 | ⟨y, hy, hrem7⟩
    · exact from21 v vi va vnt (h21v 0 (by decide)) (h21v 12 (by decide)) (h21v 48 (by decide)) (h21v 21 (by decide))
    · exact from31 v vi va vnt (h31v 0 (by decide)) (h31v 12 (by decide)) (h31v 48 (by decide)) (h31v 31 (by decide))
    · exact ⟨v, vi, va, Or.inl h61⟩
    · exact ⟨v, vi, va, Or.inr (Or.inr (Or.inr ⟨(7, y), by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> decide, hrem7⟩))⟩
  · exact from21 q inj adj nt p0 p12 p48 pn
  · exact from31 q inj adj nt p0 p12 p48 pn
  · refine ⟨q, inj, adj, Or.inl (fun m hm => ?_)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> assumption

end {H1_R1_NS}
"""

red_path = COL / "reductions" / f"{H1_R1_TARGET}.lean"
red_path.write_text(H1_R1_SRC)
print(f"Wrote {red_path} ({red_path.stat().st_size} B)")

# Now split monolithic Wedge+FixedS into the 3 child proofs (preserving MONO untouched!)
mono_lines = MONO.read_text().splitlines()

# Find key line indices (0-based)
idx_cover1231 = next(i for i, l in enumerate(mono_lines) if l.startswith("theorem cover1231"))
idx_cover1221 = next(i for i, l in enumerate(mono_lines) if l.startswith("theorem cover1221"))
idx_cover127  = next(i for i, l in enumerate(mono_lines) if l.startswith("theorem cover127"))
idx_endFixed  = next(i for i, l in enumerate(mono_lines) if l.startswith("end FixedS"))

# Preamble: replace import line 0 with H1_R1_MOD, keep up to cover1231
preamble = [f"import {H1_R1_MOD}", "import Mathlib"] + mono_lines[2:idx_cover1231]

def fix_cover_header(lines, name):
    out = list(lines)
    # Fix implicit s and missing cnt in theorem header
    hdr = out[0]
    assert hdr.startswith(f"theorem {name} ")
    hdr = hdr.replace(f"theorem {name} (", f"theorem {name} (cnt : jumps (List.ofFn s) = 5) (")
    hdr = hdr.replace("Banned 5", "Banned (s := s) 5")
    hdr = hdr.replace("Done [", "Done (s := s) [")
    out[0] = hdr
    return out

c1231_block = fix_cover_header(mono_lines[idx_cover1231:idx_cover1221], "cover1231")
c1221_block = fix_cover_header(mono_lines[idx_cover1221:idx_cover127], "cover1221")
c127_block  = fix_cover_header(mono_lines[idx_cover127:idx_endFixed], "cover127")

# Child 1: n = 31 (H1)
child1_end = f"""end FixedS
end Wedge.Fifth

open Wedge Wedge.Fifth in
set_option maxHeartbeats 80000000 in
theorem OMA.solution : {H1_R1_NS}.H1 := by
  intro s q inj adj a b c d e f sum b2 c2 d2 e2 shape _ _ nt _ p0 p12 p48 p31
  by_contra hno
  have good : Good (fun i => (s i, q i)) :=
    ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq), adj⟩
  have ntri : ¬Tri (fun i => (s i, q i)) := nt
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc, jumpsRun, stepRun, lastRun]
    decide
  have b61 : Banned (s := s) 5 [0, 12, 48, 61] := fun q' g' _ has' =>
    hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, Or.inl (fun x hx => (has' x hx).2)⟩
  have bzh5 : Banned (s := s) 5 [0, 12, 31, 47, 48] := fun q' g' _ has' =>
    hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, Or.inr (Or.inl (fun x hx => (has' x hx).2))⟩
  have d31 : Done (s := s) [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun q' g' _ has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, Or.inr (Or.inr (Or.inr ⟨7, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact fun q' g' _ has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, Or.inr (Or.inr (Or.inr ⟨19, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact noTri 0 12 20 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact fun q' g' _ has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, Or.inr (Or.inr (Or.inr ⟨21, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact fun q' g' _ has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, Or.inr (Or.inr (Or.inr ⟨35, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact noTri 0 48 36 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact fun q' g' _ has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, Or.inr (Or.inr (Or.inr ⟨37, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact fun q' g' _ has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, Or.inr (Or.inr (Or.inr ⟨55, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact fun q' g' _ has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, Or.inr (Or.inr (Or.inl (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)))⟩
  have b31 : Banned (s := s) 5 [0, 12, 48, 31] := cover1231 cnt bzh5 b61 d31
  exact b31 q good ntri (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, ‹_›⟩)
"""

# Child 2: n = 21 (H2)
child2_end = f"""end FixedS
end Wedge.Fifth

open Wedge Wedge.Fifth in
set_option maxHeartbeats 80000000 in
theorem OMA.solution : {H1_R1_NS}.H2 := by
  intro s q inj adj a b c d e f sum b2 c2 d2 e2 shape _ _ nt _ p0 p12 p48 p21
  by_contra hno
  have good : Good (fun i => (s i, q i)) :=
    ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq), adj⟩
  have ntri : ¬Tri (fun i => (s i, q i)) := nt
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc, jumpsRun, stepRun, lastRun]
    decide
  have b31 : Banned (s := s) 5 [0, 12, 48, 31] := fun q' g' nt' has' =>
    hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inl (fun x hx => (has' x hx).2)⟩
  have b61 : Banned (s := s) 5 [0, 12, 48, 61] := fun q' g' nt' has' =>
    hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inl (fun x hx => (has' x hx).2))⟩
  have d21 : Done (s := s) [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun q' g' nt' has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inr (Or.inr ⟨7, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact fun q' g' nt' has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inr (Or.inr ⟨11, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact fun q' g' nt' has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inr (Or.inr ⟨22, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact noTri 0 12 24 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact fun q' g' nt' has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inr (Or.inr ⟨25, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact fun q' g' nt' has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inr (Or.inr ⟨26, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact fun q' g' nt' has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inr (Or.inr ⟨41, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact fun q' g' nt' has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inr (Or.inr ⟨42, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact fun q' g' nt' has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inr (Or.inl (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)))⟩
  have b21 : Banned (s := s) 5 [0, 12, 48, 21] := cover1221 cnt b31 b61 d21
  exact b21 q good ntri (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, ‹_›⟩)
"""

# Child 3: n = 7 (H3)
child3_end = f"""end FixedS
end Wedge.Fifth

open Wedge Wedge.Fifth in
set_option maxHeartbeats 80000000 in
theorem OMA.solution : {H1_R1_NS}.H3 := by
  intro s q inj adj a b c d e f sum b2 c2 d2 e2 shape _ _ nt _ p0 p12 p48 p7
  by_contra hno
  have good : Good (fun i => (s i, q i)) :=
    ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq), adj⟩
  have ntri : ¬Tri (fun i => (s i, q i)) := nt
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc, jumpsRun, stepRun, lastRun]
    decide
  have b21 : Banned (s := s) 5 [0, 12, 48, 21] := fun q' g' nt' has' =>
    hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inl (fun x hx => (has' x hx).2)⟩
  have b31 : Banned (s := s) 5 [0, 12, 48, 31] := fun q' g' nt' has' =>
    hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inl (fun x hx => (has' x hx).2))⟩
  have b61 : Banned (s := s) 5 [0, 12, 48, 61] := fun q' g' nt' has' =>
    hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inr (Or.inl (fun x hx => (has' x hx).2)))⟩
  have d7 : Done (s := s) [0, 12, 48, 7] [11, 19, 20] := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact fun q' g' nt' has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inr (Or.inr ⟨11, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact fun q' g' nt' has' => hno ⟨q', fun i j hs hq => g'.1 (Prod.ext hs hq), g'.2, nt', Or.inr (Or.inr (Or.inr ⟨19, by decide, fun x hx => (has' x (by simp at hx ⊢; tauto)).2⟩))⟩
    · exact noTri 0 12 20 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b7 : Banned (s := s) 5 [0, 12, 48, 7] := cover127 cnt b21 b31 b61 d7
  exact b7 q good ntri (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, ‹_›⟩)
"""

for suffix, block, end_txt in [
    ("H1", c1231_block, child1_end),
    ("H2", c1221_block, child2_end),
    ("H3", c127_block, child3_end),
]:
    p = COL / "proofs" / f"{H1_R1_TARGET}.{suffix}.lean"
    p.write_text("\n".join(preamble + block) + "\n" + end_txt)
    print(f"Wrote {p} ({p.stat().st_size} B)")
