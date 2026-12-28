#!/usr/bin/env python3
"""
Structurally fixed H1.R1.H1..H3 generator:
  1. Deduplicates every distinct (q, c) Iso at top level (proved ONCE instead of 12-40x inline).
  2. Uses `decide +kernel` (fast kernel reduction) for pure Nat/Bool checks (`nextSlots`, `capacity`, `transfer` hmap).
Writes into COL/proofs_h1_v2/ without touching any currently running H1 queue files.
"""
import re
from pathlib import Path

COL = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_collective")
H1_R1_TARGET = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1"
OUT_DIR = COL / "proofs_h1_v2"
OUT_DIR.mkdir(parents=True, exist_ok=True)

PERM_RE = re.compile(
    r"let q : Fin 6 → Fin 6 := fun i => match i\.val with ([^\n]+)\n"
    r"    apply transfer \(move_iso q (\d+) \(by intro a b; fin_cases a <;> fin_cases b <;> decide\) "
    r"\(by intro b; fin_cases b <;> first \| exact ⟨0, rfl⟩ \| exact ⟨1, rfl⟩ \| exact ⟨2, rfl⟩ \| exact ⟨3, rfl⟩ \| exact ⟨4, rfl⟩ \| exact ⟨5, rfl⟩\)\) _ "
)

for suffix in ["H1", "H2", "H3"]:
    src_path = COL / "proofs" / f"{H1_R1_TARGET}.{suffix}.lean"
    txt = src_path.read_text()
    # Split before `theorem cover...`
    m_cov = re.search(r"\ntheorem (cover\d+) ", txt)
    assert m_cov, f"cover theorem not found in {suffix}"
    head = txt[:m_cov.start()]
    rest = txt[m_cov.start():]

    # Collect distinct (arms, c) Iso definitions
    iso_map = {}
    iso_defs = []
    def repl_iso(m):
        arms = m.group(1).strip()
        c = m.group(2).strip()
        key = (arms, c)
        if key not in iso_map:
            name = f"iso_{len(iso_map)}"
            iso_map[key] = name
            iso_defs.append(
                f"private def {name} : Iso :=\n"
                f"  let q : Fin 6 → Fin 6 := fun i => match i.val with {arms}\n"
                f"  move_iso q {c} (by intro a b; fin_cases a <;> fin_cases b <;> decide) "
                f"(by intro b; fin_cases b <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)"
            )
        return f"apply transfer {iso_map[key]} _ "

    rest = PERM_RE.sub(repl_iso, rest)
    # Restore decide +kernel on the pure Nat/Bool checks inside cover*!
    idx_end = rest.index("end FixedS")
    cov_part = rest[:idx_end]
    tail_part = rest[idx_end:]
    cov_part = cov_part.replace("by decide]", "by decide +kernel]")
    cov_part = cov_part.replace("false (by decide) (by decide)", "false (by decide +kernel) (by decide +kernel)")
    cov_part = cov_part.replace("true (by decide) (by decide)", "true (by decide +kernel) (by decide +kernel)")
    cov_part = cov_part.replace("\n    decide\n", "\n    decide +kernel\n")
    cov_part = cov_part.replace("\n    decide", "\n    decide +kernel")

    out_txt = head + "\n\n" + "\n\n".join(iso_defs) + "\n" + cov_part + tail_part
    out_p = OUT_DIR / f"{H1_R1_TARGET}.{suffix}.lean"
    out_p.write_text(out_txt)
    print(f"[{suffix}] {out_p.stat().st_size} B, deduplicated_isos={len(iso_defs)}")
