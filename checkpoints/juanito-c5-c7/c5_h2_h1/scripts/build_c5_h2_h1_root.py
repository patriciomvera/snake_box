#!/usr/bin/env python3
"""Build 26b4f6bc-compliant C5.H2.H1 root reduction (R1) + geometry cut proof (R1.H1)."""
import hashlib, re
from pathlib import Path

OUT = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_collective")
ORIG_R1 = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_work/delivery/c5_h2_h1/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.lean")

BASE = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2"
PARENT_MOD = "R_" + (BASE + ".R1").replace(".", "_")
R1_TARGET = BASE + ".R1.H1.R1"
R1_MOD = "R_" + R1_TARGET.replace(".", "_")
H1_TARGET = R1_TARGET + ".H1"

REM15 = "[(31,7),(31,19),(31,21),(31,35),(31,37),(31,55),(21,7),(21,11),(21,22),(21,25),(21,26),(21,41),(21,42),(7,11),(7,19)]"

PRELUDE = """  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →"""

r1_code = f"""import OMAReductions.{PARENT_MOD}
import Mathlib

namespace C5H2H1Shared

theorem layer0_if_beq (a b : Bool) :
    (if a = b then (0 : Nat) else 1) = 0 ↔ (a == b) = true := by
  cases a <;> cases b <;> decide

theorem layer1_if_beq (a b : Bool) :
    (if a = b then (0 : Nat) else 1) = 1 ↔ (a == b) = false := by
  cases a <;> cases b <;> decide

theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2, hx.2⟩

end C5H2H1Shared

namespace OMA.{R1_MOD}

def H1 : Prop :=
{PRELUDE}
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [7, 21, 31, 61], has n →
  ∃ v : Fin 52 → Fin 6 → Bool,
    (∀ i j, s i = s j → v i = v j → i = j) ∧
    (∀ i j, ((s i = s j ∧ edge (v i) (v j)) ∨ (s i ≠ s j ∧ v i = v j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    ((∀ m ∈ ([0, 12, 48, 61] : List Nat), ∃ i j, s i ≠ s j ∧
        v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
     (∀ m ∈ ([0, 12, 31, 47, 48] : List Nat), ∃ i j, s i ≠ s j ∧
        v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
     (∃ y ∈ ([21, 31] : List Nat), ∀ m ∈ ([0, 12, 48, 60, y] : List Nat), ∃ i j, s i ≠ s j ∧
        v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)) ∨
     (∃ p ∈ ({REM15} : List (Nat × Nat)), ∀ m ∈ ([0, 12, 48, p.1, p.2] : List Nat), ∃ i j, s i ≠ s j ∧
        v i = (fun h => m.testBit h.val) ∧ v j = (fun h => m.testBit h.val)))

def H2 : Prop :=
{PRELUDE}
  (∀ n ∈ ([0, 12, 48, 61] : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → False

def H3 : Prop :=
{PRELUDE}
  (∀ n ∈ ([0, 12, 31, 47, 48] : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → False

def H4 : Prop :=
{PRELUDE}
  ((∃ y ∈ ([21, 31] : List Nat), ∀ m ∈ ([0, 12, 48, 60, y] : List Nat), ∃ i j, s i ≠ s j ∧
      q i = (fun h => m.testBit h.val) ∧ q j = (fun h => m.testBit h.val)) ∨
   (∃ p ∈ ({REM15} : List (Nat × Nat)), ∀ m ∈ ([0, 12, 48, p.1, p.2] : List Nat), ∃ i j, s i ≠ s j ∧
      q i = (fun h => m.testBit h.val) ∧ q j = (fun h => m.testBit h.val))) → False

theorem main : H1 → H2 → H3 → H4 → OMA.{PARENT_MOD}.H1 := by
  intro cut h61 hzh5 hrest s q inj adj a b c d e f sum b2 c2 d2 e2 shape port near triangle nt has p0 p12 p48 n hn pn
  obtain ⟨v, vi, va, hcase⟩ := cut s q inj adj a b c d e f sum b2 c2 d2 e2 shape nt p0 p12 p48 n hn pn
  rcases hcase with h_f61 | h_zh5 | h_sq | h_rem
  · exact h61 s v vi va a b c d e f sum b2 c2 d2 e2 shape h_f61
  · exact hzh5 s v vi va a b c d e f sum b2 c2 d2 e2 shape h_zh5
  · exact hrest s v vi va a b c d e f sum b2 c2 d2 e2 shape (Or.inl h_sq)
  · exact hrest s v vi va a b c d e f sum b2 c2 d2 e2 shape (Or.inr h_rem)

end OMA.{R1_MOD}
"""

r1_out = OUT / "reductions" / f"{R1_TARGET}.lean"
r1_out.write_text(r1_code)
print(f"Wrote {r1_out} ({r1_out.stat().st_size} B, sha256={hashlib.sha256(r1_out.read_bytes()).hexdigest()[:16]})")

orig_lines = ORIG_R1.read_text().splitlines()
wedge_end = next(i for i, l in enumerate(orig_lines) if l.strip() == "end Wedge.Fifth")
wedge_start = next(i for i, l in enumerate(orig_lines) if l.strip() == "namespace Wedge")
wedge_body = "\n".join(orig_lines[wedge_start:wedge_end + 1])

# Ensure every set_option has `in` (26b4f6bc lint requirement)
fixed_lines = []
for ln in wedge_body.splitlines():
    if ln.startswith("set_option ") and not ln.rstrip().endswith(" in"):
        fixed_lines.append(ln.rstrip() + " in")
    else:
        fixed_lines.append(ln)
wedge_body = "\n".join(fixed_lines)

h1_proof = f"""import OMAReductions.{R1_MOD}
import Mathlib

{wedge_body}

open Wedge Wedge.Fifth in
set_option maxHeartbeats 80000000 in
theorem OMA.solution : OMA.{R1_MOD}.H1 := by
  intro s q inj adj a b c d e f sum b2 c2 d2 e2 shape _ _ _ nt _ p0 p12 p48 n hn pn
  by_contra hno
  have h61 : ∀ (q' : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q' i = q' j → i = j) →
      (∀ i j, ((s i = s j ∧ wordAdj (q' i) (q' j)) ∨ (s i ≠ s j ∧ q' i = q' j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      (∀ m ∈ ([0, 12, 48, 61] : List Nat), ∃ i j, s i ≠ s j ∧
        q' i = (fun h => m.testBit h.val) ∧ q' j = (fun h => m.testBit h.val)) → False :=
    fun q' vi va hm => hno ⟨q', vi, va, Or.inl hm⟩
  have hzh5 : ∀ (q' : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q' i = q' j → i = j) →
      (∀ i j, ((s i = s j ∧ wordAdj (q' i) (q' j)) ∨ (s i ≠ s j ∧ q' i = q' j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      (∀ m ∈ ([0, 12, 31, 47, 48] : List Nat), ∃ i j, s i ≠ s j ∧
        q' i = (fun h => m.testBit h.val) ∧ q' j = (fun h => m.testBit h.val)) → False :=
    fun q' vi va hm => hno ⟨q', vi, va, Or.inr (Or.inl hm)⟩
  have hsq : ∀ (q' : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q' i = q' j → i = j) →
      (∀ i j, ((s i = s j ∧ wordAdj (q' i) (q' j)) ∨ (s i ≠ s j ∧ q' i = q' j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ∀ y ∈ ([21, 31] : List Nat),
      (∀ m ∈ ([0, 12, 48, 60, y] : List Nat), ∃ i j, s i ≠ s j ∧
        q' i = (fun h => m.testBit h.val) ∧ q' j = (fun h => m.testBit h.val)) → False :=
    fun q' vi va y hy hm => hno ⟨q', vi, va, Or.inr (Or.inr (Or.inl ⟨y, hy, hm⟩))⟩
  have hrem : ∀ (q' : Fin 52 → Fin 6 → Bool),
      (∀ i j, s i = s j → q' i = q' j → i = j) →
      (∀ i j, ((s i = s j ∧ wordAdj (q' i) (q' j)) ∨ (s i ≠ s j ∧ q' i = q' j)) ↔
         i.val+1=j.val ∨ j.val+1=i.val) →
      ∀ p ∈ ({REM15} : List (Nat × Nat)),
      (∀ m ∈ ([0, 12, 48, p.1, p.2] : List Nat), ∃ i j, s i ≠ s j ∧
        q' i = (fun h => m.testBit h.val) ∧ q' j = (fun h => m.testBit h.val)) → False :=
    fun q' vi va p hp hm => hno ⟨q', vi, va, Or.inr (Or.inr (Or.inr ⟨p, hp, hm⟩))⟩
  have good : Good (fun i => (s i, q i)) :=
    ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq), adj⟩
  have ntri : ¬Tri (fun i => (s i, q i)) := nt
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc, jumpsRun, stepRun, lastRun]
    decide
  have b61 : Banned (s := s) 5 [0, 12, 48, 61] := fun q' g' _ has' =>
    h61 q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (fun x hx => (has' x hx).2)
  have bzh5 : Banned (s := s) 5 [0, 12, 31, 47, 48] := fun q' g' _ has' =>
    hzh5 q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (fun x hx => (has' x hx).2)
  have d31 : Done (s := s) [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun q' g' _ has' => hrem q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (31, 7) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (31, 19) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact noTri 0 12 20 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact fun q' g' _ has' => hrem q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (31, 21) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (31, 35) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact noTri 0 48 36 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact fun q' g' _ has' => hrem q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (31, 37) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (31, 55) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hsq q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 31 (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
  have d21 : Done (s := s) [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun q' g' _ has' => hrem q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (21, 7) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (21, 11) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (21, 22) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact noTri 0 12 24 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact fun q' g' _ has' => hrem q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (21, 25) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (21, 26) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (21, 41) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (21, 42) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hsq q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 21 (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
  have d7 : Done (s := s) [0, 12, 48, 7] [11, 19, 20] := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact fun q' g' _ has' => hrem q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (7, 11) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 (7, 19) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact noTri 0 12 20 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b31 : Banned (s := s) 5 [0, 12, 48, 31] := cover1231 cnt bzh5 b61 d31
  have b21 : Banned (s := s) 5 [0, 12, 48, 21] := cover1221 cnt b31 b61 d21
  have b7  : Banned (s := s) 5 [0, 12, 48, 7]  := cover127  cnt b21 b31 b61 d7
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact b7 q good ntri (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, ‹_›⟩)
  · exact b21 q good ntri (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, ‹_›⟩)
  · exact b31 q good ntri (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, ‹_›⟩)
  · exact b61 q good ntri (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by decide, ‹_›⟩)
"""

h1_out = OUT / "proofs" / f"{H1_TARGET}.lean"
h1_out.write_text(h1_proof)
print(f"Wrote {h1_out} ({h1_out.stat().st_size} B, sha256={hashlib.sha256(h1_out.read_bytes()).hexdigest()[:16]})")
