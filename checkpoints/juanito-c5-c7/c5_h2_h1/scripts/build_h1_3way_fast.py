#!/usr/bin/env python3
"""Build fast trimmed-Wedge + pack6 + Sheet.extra versions of H1.R1.{H1,H2,H3}."""
import re
from pathlib import Path

COL = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_collective")
MONO = COL / "proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.lean"
H1_R1_TARGET = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1"
H1_R1_MOD = "OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1"

mono_lines = MONO.read_text().splitlines()

idx_endWedge1 = next(i for i, l in enumerate(mono_lines) if l == "end Wedge")
idx_recover = next(i for i, l in enumerate(mono_lines) if l.startswith("theorem recover "))
idx_jumps_ns = next(i for i, l in enumerate(mono_lines) if i > idx_recover and l == "namespace Wedge")
idx_narrowed = next(i for i, l in enumerate(mono_lines) if l.startswith("theorem narrowed "))
idx_separate = next(i for i, l in enumerate(mono_lines) if l.startswith("theorem separate "))
idx_noThird = next(i for i, l in enumerate(mono_lines) if l.startswith("theorem Sheet.noThird "))
idx_fifth = next(i for i, l in enumerate(mono_lines) if l.startswith("namespace Wedge.Fifth"))
idx_cover1231 = next(i for i, l in enumerate(mono_lines) if l.startswith("theorem cover1231"))
idx_cover1221 = next(i for i, l in enumerate(mono_lines) if l.startswith("theorem cover1221"))
idx_cover127  = next(i for i, l in enumerate(mono_lines) if l.startswith("theorem cover127"))
idx_endFixed  = next(i for i, l in enumerate(mono_lines) if l.startswith("end FixedS"))

sheet_extra = """
theorem Sheet.extra {p : Path} {k : Nat} {w d : List Nat} (h : Sheet p k w d) (ps : List Nat) (hlt : ps.length < k) :
    ∃ x ∈ d, x ∉ ps := by
  apply Classical.byContradiction; intro no
  have sub : d ⊆ ps := fun x hx => Classical.byContradiction fun nx => no ⟨x, hx, nx⟩
  have hle := List.Nodup.length_le_of_subset h.distinct sub
  rw [h.size] at hle
  omega
"""

trimmed_wedge = (
    [f"import {H1_R1_MOD}", "import Mathlib"]
    + mono_lines[2:idx_endWedge1]
    + [sheet_extra, "end Wedge", "", "namespace Wedge"]
    + mono_lines[idx_recover:idx_jumps_ns]
    + mono_lines[idx_jumps_ns:idx_narrowed]
    + mono_lines[idx_separate:idx_noThird]
    + ["def bits (n : Nat) : Word 6 := fun i => n.testBit i.val", "end Wedge", ""]
)

fifth_pre = mono_lines[idx_fifth:idx_cover1231]
fifth_text = "\n".join(fifth_pre)

old_movenat = """def moveNat (q : Fin 6 → Fin 6) (c x : Nat) : Nat :=
  pack (moveWord q c (bits x))"""

new_movenat = """def pack6 (w : Word 6) : Nat :=
  (if w 0 then 1 else 0) + (if w 1 then 2 else 0) + (if w 2 then 4 else 0) +
  (if w 3 then 8 else 0) + (if w 4 then 16 else 0) + (if w 5 then 32 else 0)

theorem pack6_lt (w : Word 6) : pack6 w < 64 := by
  unfold pack6
  cases w 0 <;> cases w 1 <;> cases w 2 <;> cases w 3 <;> cases w 4 <;> cases w 5 <;> decide

theorem pack6_bit (w : Word 6) (k : Fin 6) : (pack6 w).testBit k.val = w k := by
  unfold pack6
  cases h0 : w 0 <;> cases h1 : w 1 <;> cases h2 : w 2 <;> cases h3 : w 3 <;> cases h4 : w 4 <;> cases h5 : w 5 <;> fin_cases k <;> simp [h0, h1, h2, h3, h4, h5]

def moveNat (q : Fin 6 → Fin 6) (c x : Nat) : Nat :=
  pack6 (moveWord q c (bits x))"""

assert old_movenat in fifth_text, "old moveNat not found"
fifth_text = fifth_text.replace(old_movenat, new_movenat)
fifth_text = fifth_text.replace("have ylt : y < 64 := yeq ▸ pack_lt _", "have ylt : y < 64 := yeq ▸ pack6_lt _")
fifth_text = fifth_text.replace("simpa [moveNat, pack_bit, bits] using this", "simpa [moveNat, pack6_bit, bits] using this")

def fast_cover(lines, name):
    out = list(lines)
    hdr = out[0]
    assert hdr.startswith(f"theorem {name} ")
    hdr = hdr.replace(f"theorem {name} (", f"theorem {name} (cnt : jumps (List.ofFn s) = 5) (")
    hdr = hdr.replace("Banned 5", "Banned (s := s) 5")
    hdr = hdr.replace("Done [", "Done (s := s) [")
    out[0] = hdr
    txt = "\n".join(out)
    def repl_perm(m):
        nums = [x.strip() for x in m.group(1).split(",")]
        arms = " ".join(f"| {i} => {nums[i]}" for i in range(5)) + f" | _ => {nums[5]}"
        return f"let q : Fin 6 → Fin 6 := fun i => match i.val with {arms}"
    txt = re.sub(
        r"let q : Fin 6 → Fin 6 := fun i => \(\[([^\]]+)\] : List \(Fin 6\)\)\[i\.val\]'\(by simp\)",
        repl_perm,
        txt,
    )
    txt = txt.replace("(by unfold Function.Injective; decide +kernel)", "(by intro a b; fin_cases a <;> fin_cases b <;> decide)")
    txt = txt.replace("(by unfold Function.Surjective; decide +kernel)", "(by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)")
    txt = txt.replace("by decide +kernel", "by decide")
    txt = txt.replace("\n    decide +kernel", "\n    decide")
    return txt

c1231_fast = fast_cover(mono_lines[idx_cover1231:idx_cover1221], "cover1231")
c1221_fast = fast_cover(mono_lines[idx_cover1221:idx_cover127], "cover1221")
c127_fast  = fast_cover(mono_lines[idx_cover127:idx_endFixed], "cover127")

def get_tail(suffix):
    t = (COL / "proofs" / f"{H1_R1_TARGET}.{suffix}.lean").read_text()
    i = t.index("end FixedS\nend Wedge.Fifth")
    return t[i:]

pre_str = "\n".join(trimmed_wedge) + "\n" + fifth_text + "\n"

for suffix, block in [("H1", c1231_fast), ("H2", c1221_fast), ("H3", c127_fast)]:
    out_p = COL / "proofs" / f"{H1_R1_TARGET}.{suffix}.lean"
    out_p.write_text(pre_str + block + "\n" + get_tail(suffix))
    print(f"Wrote {out_p.name} ({out_p.stat().st_size} B)")
