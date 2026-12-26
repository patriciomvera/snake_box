#!/usr/bin/env python3
"""
Audited, self-contained, 0-sorry Lean 4.33.1 certificate emitter for C5:
  1. 5 H4 decomposition reductions (15 pairs -> 4 groups -> 15 singletons)
  2. ALL 13 missing children of square5_delivery3 (7 single-file + 6 trees)
  3. ALL 6 slack-1 H4 trees (280 vars, PoolCut + PoolCutE, cyc = 0)
"""
import os, sys, json, re, struct, hashlib, time
from pathlib import Path
from itertools import combinations, product
from multiprocessing import Pool

WORK = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_work")
REPO = Path("/workspace/snake-in-the-box-q7/git_delivery_branch")
DAG_DIR = WORK / "h4_dags"
OUT_ROOT = WORK / "delivery_c5_closure"
OUT_ROOT.mkdir(parents=True, exist_ok=True)

BASE_H4_PARENT = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1"

leaf_ref_lines = Path("/workspace/snake-in-the-box-q7/c5_recon/term/leaf24432.lean").read_text().splitlines()
WEDGE_PART = "\n".join(leaf_ref_lines[2:562])
REPLAY_PART_280 = "\n".join(leaf_ref_lines[2024:2165]).replace("((2^7130-1)/3)", "((2^562-1)/3)")
REPLAY_PART_501 = "\n".join(leaf_ref_lines[2024:2165]).replace("((2^7130-1)/3)", "((2^1004-1)/3)")

h5_dir = WORK / "unpacked" / "Higher-5" / "H5"
def clean_h5(txt):
    out = []
    for ln in txt.splitlines():
        if ln.startswith("import ") or ln.startswith("#print "):
            continue
        ln = ln.replace("open Q7.Orbit001247", "open Wedge")
        ln = ln.replace("open Q7.OrbitH5 Q7.Orbit001247", "open Wedge Q7.OrbitH5")
        ln = ln.replace("open Q7.Orbit001247 Higher", "open Wedge")
        ln = ln.replace("open SnakeCut SnakeOneCrossing SnakePairPacking CertH5", "open Wedge CertH5")
        ln = ln.replace("Higher.Sheet", "Wedge.Sheet")
        out.append(ln)
    return "\n".join(out)

ZH5_LOGIC = clean_h5((h5_dir / "ZH5Logic.lean").read_text())
ZH5_GEOM_BASE = clean_h5((h5_dir / "ZH5Geometry.lean").read_text())
ZH5_RULES_BASE = clean_h5((h5_dir / "ZH5Rules.lean").read_text())
ZH5_WIT_BASE = clean_h5((h5_dir / "ZH5Witness.lean").read_text())
ZH5_WIT_BASE = ZH5_WIT_BASE.replace("  num : Higher.crossings p = 5", "  ne : (p 0).1 ≠ (p 51).1")
ZH5_WIT_BASE = ZH5_WIT_BASE.replace(
    "theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by\n  have a := Higher.lastSide p (by rw [h.num])\n  exact if_neg (Ne.symm a)",
    "theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by\n  unfold layer; exact if_neg (Ne.symm h.ne)"
)
ZH5_DEG_BASE = clean_h5((h5_dir / "ZH5Degree.lean").read_text())
ZH5_MOD_BASE = clean_h5((h5_dir / "ZH5Model.lean").read_text())

def adj6(x, y):
    d = x ^ y
    return d != 0 and (d & (d - 1)) == 0

def emit_h4_decomposition():
    red_dir = OUT_ROOT / "h4" / "reductions"
    red_dir.mkdir(parents=True, exist_ok=True)
    p_stem = BASE_H4_PARENT
    p_ns = p_stem.replace(".", "_")
    my_stem = f"{p_stem}.H4.R1"
    my_ns = my_stem.replace(".", "_")

    groups = [
        [(21, 11), (21, 26), (21, 41), (21, 42)],
        [(31, 35), (31, 37), (31, 55), (31, 7)],
        [(31, 19), (31, 21), (21, 7),  (21, 22)],
        [(21, 25), (7, 11),  (7, 19)],
    ]

    def h4_hyp_for_pairs(pairs):
        plist = ", ".join(f"({a}, {b})" for a, b in pairs)
        return (
            "  let edge := fun x y : Fin 6 → Bool =>\n"
            "    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j\n"
            "  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),\n"
            "    (∀ i j, s i = s j → q i = q j → i = j) →\n"
            "    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔\n"
            "       i.val+1=j.val ∨ j.val+1=i.val) →\n"
            "    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →\n"
            "    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →\n"
            f"  ∀ p ∈ ([{plist}] : List (Nat × Nat)),\n"
            "  (∀ n ∈ ([0, 12, 48, p.1, p.2] : List Nat), ∃ i j, s i ≠ s j ∧\n"
            "    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → False"
        )

    def h4_hyp_singleton(pa, pb):
        ports = sorted([0, 12, 48, pa, pb])
        return (
            "  let edge := fun x y : Fin 6 → Bool =>\n"
            "    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j\n"
            "  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),\n"
            "    (∀ i j, s i = s j → q i = q j → i = j) →\n"
            "    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔\n"
            "       i.val+1=j.val ∨ j.val+1=i.val) →\n"
            "    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →\n"
            "    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →\n"
            f"  (∀ n ∈ ({ports} : List Nat), ∃ i j, s i ≠ s j ∧\n"
            "    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → False"
        )

    hyps = [h4_hyp_for_pairs(g) for g in groups]
    for h in hyps: assert len(h) <= 2000
    root_h4_order = [
        (31, 7), (31, 19), (31, 21), (31, 35), (31, 37), (31, 55),
        (21, 7), (21, 11), (21, 22), (21, 25), (21, 26), (21, 41), (21, 42),
        (7, 11), (7, 19),
    ]
    pair_to_gi = {pair: gi for gi, g in enumerate(groups) for pair in g}
    assert set(root_h4_order) == set(pair_to_gi.keys())
    branches = [
        f"  · exact H{pair_to_gi[(pa, pb)]+1}_h s q inj adj a b c d e f l b2 c2 d2 e2 sh ({pa}, {pb}) (by decide) has"
        for (pa, pb) in root_h4_order
    ]
    src = (
        f"import OMAReductions.R_{p_ns}\nimport Mathlib\n\nnamespace OMA.R_{my_ns}\n\n"
        + "\n\n".join(f"def H{i+1} : Prop :=\n{h}" for i, h in enumerate(hyps))
        + f"\n\ntheorem main : H1 → H2 → H3 → H4 → OMA.R_{p_ns}.H4 := by\n"
        + "  intro H1_h H2_h H3_h H4_h s q inj adj a b c d e f l b2 c2 d2 e2 sh p hp has\n"
        + "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n"
        + "  rcases hp with " + " | ".join("rfl" for _ in range(15)) + "\n"
        + "\n".join(branches) + f"\n\nend OMA.R_{my_ns}\n"
    )
    out = red_dir / f"{my_stem}.lean"
    out.write_text(src)
    files = [(out.name, len(src.encode()))]

    singleton_targets = {}
    for gi, pairs in enumerate(groups):
        g_my_stem = f"{my_stem}.H{gi+1}.R1"
        g_my_ns = g_my_stem.replace(".", "_")
        shyps = [h4_hyp_singleton(pa, pb) for (pa, pb) in pairs]
        for sh in shyps: assert len(sh) <= 2000
        h_args = " ".join(f"H{k+1}_h" for k in range(len(pairs)))
        h_ty = " → ".join(f"H{k+1}" for k in range(len(pairs)))
        sbranches = []
        for k, (pa, pb) in enumerate(pairs):
            ports = sorted([0, 12, 48, pa, pb])
            singleton_targets[(pa, pb)] = (g_my_stem, k + 1, ports, shyps[k])
            sbranches.append(
                f"  · exact H{k+1}_h s q inj adj a b c d e f l b2 c2 d2 e2 sh (fun n hn => has n (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; tauto))"
            )
        gsrc = (
            f"import OMAReductions.R_{my_ns}\nimport Mathlib\n\nnamespace OMA.R_{g_my_ns}\n\n"
            + "\n\n".join(f"def H{i+1} : Prop :=\n{h}" for i, h in enumerate(shyps))
            + f"\n\ntheorem main : {h_ty} → OMA.R_{my_ns}.H{gi+1} := by\n"
            + f"  intro {h_args} s q inj adj a b c d e f l b2 c2 d2 e2 sh p hp has\n"
            + "  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n"
            + "  rcases hp with " + " | ".join("rfl" for _ in pairs) + "\n"
            + "\n".join(sbranches) + f"\n\nend OMA.R_{g_my_ns}\n"
        )
        gout = red_dir / f"{g_my_stem}.lean"
        gout.write_text(gsrc)
        files.append((gout.name, len(gsrc.encode())))
    return files, singleton_targets

def build_clause_map(ports, extra_units=None, include_even_pool=False, use_even_counter_k=None):
    ports_set = set(ports)
    meta = []
    for x in range(64):
        if x in ports_set:
            for s in (0, 1): meta.append(("port", (x, s)))
        else:
            meta.append(("sep", (x,)))
        for s in (0, 1):
            nn = [x ^ (1 << i) for i in range(6)]
            for c in combinations(nn, 2 if x in ports_set else 3): meta.append(("upper", (x, s, list(c))))
            for c in combinations(nn, 6 if x in ports_set else 5): meta.append(("lower", (x, s, list(c))))
    for x in range(128):
        col_x, sh_x = x % 64, x // 64
        for i in range(6):
            y = 257 + 12 * sh_x + 2 * i + ((col_x >> i) & 1)
            meta.append(("bit", (col_x, sh_x, i)))
            if y % 2: meta.append(("conflict", ((y - 257) // 2,)))
    even_ports = [p for p in ports if bin(p).count("1") % 2 == 0]
    odd_ports  = [p for p in ports if bin(p).count("1") % 2 == 1]
    def mult_o(z): return sum(1 for p in even_ports if adj6(p, z))
    cov_o = sum(1 for x in range(64) if bin(x).count("1") % 2 == 1 and mult_o(x) > 0)
    al_o = 9 + 2 * len(even_ports) - cov_o
    if al_o <= 1:
        risk = []
        for x in range(64):
            if bin(x).count("1") % 2 == 1 and x not in ports_set and mult_o(x) != 1:
                modes = [0, 1] if mult_o(x) > 1 else [0]
                if al_o == 0 or mult_o(x) >= 3:
                    for s in modes: meta.append(("unit_o", (x, s)))
                else: risk.append((x, modes))
        for (x, ms), (y, mt) in combinations(risk, 2):
            for s, t in product(ms, mt): meta.append(("pair_o", (x, s, y, t)))
    if include_even_pool:
        def mult_e(z): return sum(1 for p in odd_ports if adj6(p, z))
        cov_e = sum(1 for x in range(64) if bin(x).count("1") % 2 == 0 and mult_e(x) > 0)
        al_e = 9 + 2 * len(odd_ports) - cov_e
        if al_e <= 1:
            risk = []
            for x in range(64):
                if bin(x).count("1") % 2 == 0 and x not in ports_set and mult_e(x) != 1:
                    modes = [0, 1] if mult_e(x) > 1 else [0]
                    if al_e == 0 or mult_e(x) >= 3:
                        for s in modes: meta.append(("unit_e", (x, s)))
                    else: risk.append((x, modes))
            for (x, ms), (y, mt) in combinations(risk, 2):
                for s, t in product(ms, mt): meta.append(("pair_e", (x, s, y, t)))
    bad_even_cols = []
    if use_even_counter_k is not None:
        k = use_even_counter_k
        def mult_e(z): return sum(1 for p in odd_ports if adj6(p, z))
        next_var = 281
        bad_vars = []
        for x in range(64):
            if bin(x).count("1") % 2 == 0 and x not in ports_set and mult_e(x) == 0:
                bx = next_var; next_var += 1
                meta.append(("hole_e", (x, bx, len(bad_even_cols))))
                bad_even_cols.append(x); bad_vars.append(bx)
        n = len(bad_vars)
        s_grid = [[0] * k for _ in range(n - 1)]
        for i in range(n - 1):
            for j in range(k): s_grid[i][j] = next_var; next_var += 1
        meta.append(("sc_init", (0, bad_vars[0], s_grid[0][0])))
        for j in range(1, k): meta.append(("sc_zero", (0, j, s_grid[0][j])))
        for i in range(1, n - 1):
            meta.append(("sc_step1", (i, bad_vars[i], s_grid[i][0])))
            meta.append(("sc_prop", (i, 0, s_grid[i-1][0], s_grid[i][0])))
            for j in range(1, k):
                meta.append(("sc_inc", (i, j, bad_vars[i], s_grid[i-1][j-1], s_grid[i][j])))
                meta.append(("sc_prop", (i, j, s_grid[i-1][j], s_grid[i][j])))
            meta.append(("sc_cap", (i, bad_vars[i], s_grid[i-1][k-1])))
        meta.append(("sc_cap", (n - 1, bad_vars[n - 1], s_grid[n - 2][k - 1])))
    if extra_units:
        for idx_u, u in enumerate(extra_units): meta.append(("extra_u", (idx_u, u)))
    return meta, bad_even_cols

def lean_clause_call(kind, info, use_sinz=False):
    if kind == "port":     c = f"m.pinC {info[0]} {info[1]} (by decide)"
    elif kind == "sep":    c = f"m.sepC {info[0]} (by decide)"
    elif kind == "upper":  c = f"m.upC {info[0]} {info[1]} {info[2]} (by decide)"
    elif kind == "lower":  c = f"m.lowC {info[0]} {info[1]} {info[2]} (by decide)"
    elif kind == "bit":    c = f"m.bitC {info[0]} {info[1]} {info[2]} (by decide)"
    elif kind == "conflict": c = f"m.conC {info[0]} (by decide)"
    elif kind == "unit_o": c = f"m.unitC {info[0]} {info[1]} (by decide)"
    elif kind == "pair_o": c = f"m.pairC {info[0]} {info[1]} {info[2]} {info[3]} (by decide)"
    elif kind == "unit_e": c = f"m.unitEC {info[0]} {info[1]} (by decide)"
    elif kind == "pair_e": c = f"m.pairEC {info[0]} {info[1]} {info[2]} {info[3]} (by decide)"
    elif kind == "hole_e":   return f"(sz.holeEC {info[2]} (by decide))"
    elif kind == "sc_init":  return f"(sz.scInitC)"
    elif kind == "sc_zero":  return f"(sz.scZeroC {info[1]} (by decide))"
    elif kind == "sc_step1": return f"(sz.scStep1C {info[0]} (by decide))"
    elif kind == "sc_prop":  return f"(sz.scPropC {info[0]} {info[1]} (by decide))"
    elif kind == "sc_inc":   return f"(sz.scIncC {info[0]} {info[1]} (by decide))"
    elif kind == "sc_cap":   return f"(sz.scCapC {info[0]} (by decide))"
    elif kind == "extra_u":  return f"extraU{info[0]}"
    else: raise ValueError((kind, info))
    return f"(sz.lift (by decide) ({c}))" if use_sinz else f"({c})"

def build_header(ports, include_even_pool=False, use_even_counter_k=None, bad_even_cols=None):
    ports_sorted = sorted(ports)
    even_ports = sorted([p for p in ports_sorted if bin(p).count("1") % 2 == 0])
    odd_ports  = sorted([p for p in ports_sorted if bin(p).count("1") % 2 == 1])
    geom = ZH5_GEOM_BASE
    if even_ports == [0, 12, 48, 60]:
        geom = (geom
            .replace("def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat",
                     "def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat")
            .replace("      (l.filter w.contains).countP (adjacent 48) := by",
                     "      (l.filter w.contains).countP (adjacent 48) +\n      (l.filter w.contains).countP (adjacent 60) := by")
            .replace("      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>",
                     "      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>\n      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>")
            .replace("      simp only [a,b,c,decide_eq_true_eq", "      simp only [a,b,c,e,decide_eq_true_eq")
            .replace("(sub : [0, 12, 48] ⊆ d)", "(sub : [0, 12, 48, 60] ⊆ d)")
            .replace("have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 15 := by decide +kernel",
                     "have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel")
            .replace("have bound (x : Nat) (hx : x ∈ [0, 12, 48]) :", "have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :")
            .replace("have h2 := bound 48 (by decide)", "have h2 := bound 48 (by decide)\n  have h3 := bound 60 (by decide)"))

    rules = ZH5_RULES_BASE.replace("def ports : List Nat := [0, 12, 31, 47, 48]", f"def ports : List Nat := {ports_sorted}")
    wit = ZH5_WIT_BASE
    deg = ZH5_DEG_BASE
    mod = ZH5_MOD_BASE
    replay = REPLAY_PART_280 if use_even_counter_k is None else REPLAY_PART_501

    extra_geom = ""
    extra_sinz = ""
    if include_even_pool:
        p1, p2 = odd_ports
        extra_geom = f"""
namespace Q7.OrbitH5
open Wedge
def multE (z : Nat) := (adjacent {p1} z).toNat + (adjacent {p2} z).toNat
def badE (w : List Nat) (z : Nat) : Bool := if w.contains z then decide (2 ≤ multE z) else decide (multE z = 0)
def costlyE (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ multE z)
def allowanceE : Nat := 1
theorem chargeE (w l : List Nat) :
    l.countP (fun z => decide (0 < multE z)) + l.countP (badE w) + l.countP (costlyE w) ≤
      missing w l + (l.filter w.contains).countP (adjacent {p1}) +
      (l.filter w.contains).countP (adjacent {p2}) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,badE,costlyE,multE,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent {p1} z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent {p2} z) with b|b <;>
      simp only [a,b,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega
def PoolCutE (w : List Nat) (_ : Bool) :=
  (columns false).countP (badE w) + (columns false).countP (costlyE w) ≤ allowanceE
theorem geometryE {{p : Path}} {{w d}} (h : Sheet p 5 w d)
    (sub : [{p1}, {p2}] ⊆ d) (b : Bool) : PoolCutE w b := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE w (columns false)
  have total : (columns false).countP (fun z => decide (0 < multE z)) + allowanceE = 13 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [{p1}, {p2}]) :
      ((columns false).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound {p1} (by decide)
  have h1 := bound {p2} (by decide)
  unfold PoolCutE; omega
end Q7.OrbitH5
"""
        rules = rules.replace(
            "def satisfied (f : Assignment) (x s : Nat) :=\n  if mult x = 0 then present f x else f (slot x s) ≠ true",
            "def satisfied (f : Assignment) (x s : Nat) :=\n  if mult x = 0 then present f x else f (slot x s) ≠ true\n"
            "def eligibleE (x s : Nat) := x ∈ columns false ∧ s<2 ∧ multE x ≠ 1\n"
            "instance (x s) : Decidable (eligibleE x s) := by unfold eligibleE; infer_instance\n"
            "def satisfiedE (f : Assignment) (x s : Nat) :=\n  if multE x = 0 then present f x else f (slot x s) ≠ true"
        ).replace(
            "  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t",
            "  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t\n"
            "  unitE : ∀ x s, eligibleE x s → allowanceE = 0 ∨ 3 ≤ multE x → satisfiedE f x s\n"
            "  pairE : ∀ x s y t, eligibleE x s → eligibleE y t → x ≠ y → satisfiedE f x s ∨ satisfiedE f y t"
        ).replace(
            "theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :\n"
            "    Valid f (atom x s ||| atom y t) := by\n"
            "  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a\n"
            "  · exact left (atomOk _ _ a)\n"
            "  · exact right (atomOk _ _ a)",
            "theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :\n"
            "    Valid f (atom x s ||| atom y t) := by\n"
            "  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a\n"
            "  · exact left (atomOk _ _ a)\n"
            "  · exact right (atomOk _ _ a)\n"
            "def atomE (x s : Nat) := if multE x = 0 then both x else neg (slot x s)\n"
            "omit m in\n"
            "theorem atomEOk (x s : Nat) (h : satisfiedE f x s) : Valid f (atomE x s) := by\n"
            "  unfold satisfiedE at h; unfold atomE; split\n"
            "  · rename_i z; rw [if_pos z] at h; exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))\n"
            "  · rename_i z; rw [if_neg z] at h; exact negOk h\n"
            "theorem unitEC (x s : Nat) (h : eligibleE x s ∧ (allowanceE = 0 ∨ 3 ≤ multE x)) :\n"
            "    Valid f (atomE x s) := atomEOk _ _ (m.unitE x s h.1 h.2)\n"
            "theorem pairEC (x s y t : Nat) (h : eligibleE x s ∧ eligibleE y t ∧ x ≠ y) :\n"
            "    Valid f (atomE x s ||| atomE y t) := by\n"
            "  rcases m.pairE x s y t h.1 h.2.1 h.2.2 with a|a\n"
            "  · exact left (atomEOk _ _ a)\n"
            "  · exact right (atomEOk _ _ a)"
        )
        mod = mod.replace(
            "theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :\n    Model (assign p) := by\n  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩",
            "theorem Physical.failureE (h : Physical t p) (x s : Nat) (hx : eligibleE x s)\n"
            "    (no : ¬satisfiedE (assign p) x s) : badE t x := by\n"
            "  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1\n"
            "  have cond := hx.2.2; unfold satisfiedE at no\n"
            "  by_cases z : multE x = 0\n"
            "  · rw [if_pos z] at no; have nw := mt (h.present_iff bx).mpr no; simp [badE,nw,z]\n"
            "  · rw [if_neg z] at no; have yes := Classical.byContradiction no\n"
            "    have hit : present (assign p) x := by\n"
            "      have := hx.2.1; rcases (show s=0 ∨ s=1 by omega) with rfl|rfl; exact Or.inl yes; exact Or.inr yes\n"
            "    simp [badE,(h.present_iff bx).mp hit,show 2 ≤ multE x by omega]\n\n"
            "theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) (cutE : ∀ b, PoolCutE t b) :\n"
            "    Model (assign p) := by\n"
            "  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_,?_,?_⟩"
        ).replace(
            "end Q7.OrbitH5",
            "  · intro x s hx free\n"
            "    apply Classical.byContradiction; intro no\n"
            "    have cap := cutE true; unfold PoolCutE at cap\n"
            "    have b := h.failureE x s hx no\n"
            "    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩\n"
            "    have one : allowanceE ≤ 1 := by decide\n"
            "    have expensive : 3 ≤ multE x := by omega\n"
            "    have occ : t.contains x = true := by unfold badE at b; split at b; assumption; simp at b; omega\n"
            "    have e : costlyE t x := by rw [costlyE,occ]; simp [expensive]\n"
            "    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩; omega\n"
            "  · intro x s y u hx hy ne\n"
            "    by_cases a : satisfiedE (assign p) x s\n"
            "    · exact Or.inl a\n"
            "    right; apply Classical.byContradiction; intro no\n"
            "    have cap := cutE true; unfold PoolCutE at cap; have one : allowanceE ≤ 1 := by decide\n"
            "    have sub : [x,y] ⊆ (columns false).filter (badE t) := by\n"
            "      intro v hv; rcases List.mem_cons.mp hv with rfl | hv\n"
            "      · exact List.mem_filter.mpr ⟨hx.1,h.failureE _ _ hx a⟩\n"
            "      rw [List.mem_singleton.mp hv]; exact List.mem_filter.mpr ⟨hy.1,h.failureE _ _ hy no⟩\n"
            "    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub\n"
            "    rw [List.countP_eq_length_filter] at cap; simp only [List.length_cons,List.length_nil] at m; omega\n"
            "end Q7.OrbitH5"
        )

    if use_even_counter_k is not None:
        k = use_even_counter_k
        p0 = odd_ports[0]
        n_bad = len(bad_even_cols)
        s0 = 281 + n_bad
        extra_sinz = f"""
namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := {bad_even_cols}
def kCap : Nat := {k}
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := {s0} + {k} * i + j
def multE1 (z : Nat) : Nat := (adjacent {p0} z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent {p0}) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent {p0} z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> omega

theorem badCols_bound {{p : Path}} {{w d}} (h : Sheet p 5 w d) (hp0 : {p0} ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent {p0}) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree {p0} hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]; split <;> simp

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  simpa only [List.countP_eq_length_filter] using
    (List.filter_sublist (l := badCols)).sublist.length_le.trans (by
      have := List.take_sublist (i + 1) badCols
      exact (this.filter _).length_le)

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < {s0} then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - {s0}) % {k}) + 1 ≤ prefCount w ((n - {s0}) / {k}))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < {n_bad}) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < {k}) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : ({s0} + {k} * i + j - {s0}) % {k} = j := by omega
  have h2 : ({s0} + {k} * i + j - {s0}) / {k} = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {{p : Path}} {{w : List Nat}} (sz : SinzModel p w)
include sz

theorem lift {{c : Nat}} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    rw [h2] at tk; contradiction
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < {n_bad}) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < {n_bad}, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]; simp [hw]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : !w.contains (badCols.getD 0 0) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by simp [prefCount, badCols, h0]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < {k}) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount; cases h : !w.contains (badCols.getD 0 0) <;> simp [badCols, h]
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < {n_bad - 1}) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : !w.contains (badCols.getD i 0) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < {n_bad - 1} ∧ j < {k}) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < {n_bad - 1} ∧ 1 ≤ j ∧ j < {k}) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : !w.contains (badCols.getD i 0) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < {n_bad}) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) {k - 1})) := by
  by_cases hb : !w.contains (badCols.getD i 0) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) {k - 1} (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz
"""
    return "\n".join([WEDGE_PART, replay, ZH5_LOGIC, geom, extra_geom, rules, wit, deg, mod, extra_sinz])

def encode_readbits(m):
    bits = []; t = m
    while t:
        v = t & -t; t -= v; bits.append(v.bit_length() - 1)
    assert len(bits) <= 40
    return sum(b << (13 * k) for k, b in enumerate(bits))

# Global worker state for multiprocessing
G_CFG = None

def process_leaf_worker(item):
    nid, path, n_nodes, sink, raw_nodes = item
    cfg = G_CFG
    W = cfg["W"]
    stride = 24 + 8 * W
    roots = []; steps = []
    for ni in range(n_nodes):
        off = ni * stride
        is_r, oid, a_i, b_i, k_i = struct.unpack_from("<IIIII", raw_nodes, off)
        ws = struct.unpack_from(f"<{W}Q", raw_nodes, off + 24)
        m = 0
        for w_i, wv in enumerate(ws): m |= wv << (64 * w_i)
        if is_r: roots.append((ni, oid, m))
        else: steps.append((ni, a_i, b_i, k_i, m))

    # Build balanced store & slots
    sl = {}
    def rec_slots(xs, slot):
        if len(xs) == 1: sl[xs[0][0]] = slot; return
        j = len(xs) // 2
        rec_slots(xs[:j], slot * 2); rec_slots(xs[j:], slot * 2 + 1)
    rec_slots(roots, 1)
    def rec_store(xs):
        if len(xs) == 1: return f"(leaf {encode_readbits(xs[0][2])})"
        j = len(xs) // 2
        return f"(.fork {rec_store(xs[:j])} {rec_store(xs[j:])})"
    use_sinz = cfg["use_even_counter_k"] is not None
    clause_meta = cfg["clause_meta"]
    def rec_link(xs):
        if len(xs) == 1:
            oid = xs[0][1]
            kind, info = clause_meta[oid - 1]
            return lean_clause_call(kind, info, use_sinz=use_sinz)
        j = len(xs) // 2
        return f"⟨{rec_link(xs[:j])}, {rec_link(xs[j:])}⟩"

    s0_expr = rec_store(roots)
    link_expr = rec_link(roots)
    nextslot = max(sl.values()) + 1
    assert nextslot + len(steps) <= 32768, f"slot overflow: {nextslot} + {len(steps)}"

    EVEN_MASK = ((1 << (562 if W == 9 else 1004)) - 1) // 3
    store = {sl[idx]: m for idx, _, m in roots}
    step_triples = []
    for j, (idx, a_i, b_i, k_i, m) in enumerate(steps):
        sa = sl[a_i]; sb = sl[b_i]
        ma = store[sa]; mb = store[sb]
        if not ((ma & (1 << (2*k_i))) and (mb & (1 << (2*k_i+1)))):
            sa, sb = sb, sa; ma, mb = mb, ma
        piv_mask = (ma & (mb >> 1)) & EVEN_MASK
        assert piv_mask != 0, f"No pivot in {nid} step {j}"
        piv = (piv_mask.bit_length() - 1) // 2
        res_m = (ma ^ (1 << (2*piv))) | (mb ^ (1 << (2*piv + 1)))
        assert piv == k_i and res_m == m, f"Pivot/mask mismatch {nid} step {j}: piv={piv} k={k_i}"
        slot_out = nextslot + j
        sl[idx] = slot_out; store[slot_out] = res_m
        step_triples.append((slot_out, sa, sb))

    final_slot = sl[sink]
    final_mask = store[final_slot]
    final_bits = []
    t = final_mask
    while t:
        v = t & -t; t -= v; final_bits.append(v.bit_length() - 1)
    path_dict = {var: val for var, val in path}
    for b in final_bits:
        var = b // 2; pol = b % 2
        assert var in path_dict, f"Unexpected final bit {b} in {nid}"
        assert (pol == 1 and path_dict[var] == 1) or (pol == 0 and path_dict[var] == 0)

    code_val = 0
    for slot_i, sa, sb in reversed(step_triples):
        if sa == slot_i - 1:
            code_val = 4 * sb + (code_val << 17)
        elif sb == slot_i - 1:
            code_val = 1 + 4 * sa + (code_val << 17)
        else:
            code_val = 2 + 4 * (sa + 32768 * sb) + (code_val << 32)
    code_hex = hex(code_val)
    n_steps = len(step_triples)

    if nid == cfg["name"]:
        my_parent_stem = cfg["parent_stem"]; my_h = cfg["h_idx"]
    else:
        rel = nid[len(cfg["name"]):]
        assert rel.endswith(".R1.H1") or rel.endswith(".R1.H2")
        my_h = 1 if rel.endswith("H1") else 2
        my_parent_stem = f"{cfg['parent_stem']}.H{cfg['h_idx']}{rel[:-3]}"
    full_target = f"{my_parent_stem}.H{my_h}"
    parent_ns = my_parent_stem.replace(".", "_")

    def bits_clause_expr(bits):
        if not bits: return "0"
        return " ||| ".join(f"{'pos' if b%2==0 else 'neg'} {b//2}" for b in bits)

    asg = "CertH5.Sinz.extAssign p w" if use_sinz else "assign p"
    block_hyps = "".join(
        f" (b{b//2} : f {b//2} = {'true' if b%2==1 else 'false'})" for b in final_bits
    )
    if not final_bits:
        block_proof = "  obtain ⟨k, tk, _⟩ := h; simp at tk"
    else:
        block_proof = f"""  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ {[b for b in final_bits]} := by
    by_contra hno
    have : ({bits_clause_expr(final_bits)}).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with {" | ".join("rfl" for _ in final_bits)}
"""
        for b in final_bits:
            v = b // 2; pol = b % 2
            block_proof += f"  · rw [show {b}/2={v} by decide, show {b}%2={pol} by decide] at ek; simp [b{v}] at ek\n"

    b_proofs = ""
    b_args = ""
    for b in final_bits:
        v = b // 2; pol = b % 2
        col = (v - 1) % 64; lay = (v - 1) // 64
        bstr = "true" if lay == 0 else "false"
        b_args += f" b{v}"
        if pol == 1:
            b_proofs += f"""  have b{v} : {asg} {v} = true := by
    {"unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; " if use_sinz else ""}rw [show ({v} : Nat) = CertH5.slot {col} {lay} by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall ({col}, {bstr}, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) {col} (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
"""
        else:
            b_proofs += f"""  have b{v} : {asg} {v} = false := by
    {"unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; " if use_sinz else ""}rw [show ({v} : Nat) = CertH5.slot {col} {lay} by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall ({col}, {bstr}, false) (by decide)).mp ⟨i, (coord (q i) {col} (by decide)).mp hq, by unfold Q7.OrbitH5.layer at hl; simp [p] at hl; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
    cases hf
"""

    eu_proofs = ""
    extra_units = cfg["extra_units"]
    if extra_units:
        for idx_u, u in enumerate(extra_units):
            v = abs(u); col = (v - 1) % 64; lay = (v - 1) // 64; bstr = "true" if lay == 0 else "false"
            if u > 0:
                eu_proofs += f"""  have extraU{idx_u} : Valid ({asg}) (pos {v}) := by
    apply CertH5.posOk
    {"unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; " if use_sinz else ""}rw [show ({v} : Nat) = CertH5.slot {col} {lay} by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u{idx_u}.mpr trivial
    exact ⟨i, (coord (q i) {col} (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
"""
            else:
                eu_proofs += f"""  have extraU{idx_u} : Valid ({asg}) (neg {v}) := by
    apply CertH5.negOk
    {"unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; " if use_sinz else ""}rw [show ({v} : Nat) = CertH5.slot {col} {lay} by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u{idx_u}.mp ⟨i, (coord (q i) {col} (by decide)).mp hq, by unfold Q7.OrbitH5.layer at hl; simp [p] at hl; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
"""

    u_intro = (" " + " ".join(f"u{k}" for k in range(len(extra_units)))) if extra_units else ""
    j_intro = " jall" if path else ""
    extra_u_params = "".join(f" (extraU{k} : Valid f ({'pos' if u>0 else 'neg'} {abs(u)}))" for k, u in enumerate(extra_units))
    extra_u_args = "".join(f" extraU{k}" for k in range(len(extra_units)))

    ports_sorted = sorted(cfg["ports"])
    odd_ports = sorted([p for p in ports_sorted if bin(p).count("1") % 2 == 1])
    even_ports = sorted([p for p in ports_sorted if bin(p).count("1") % 2 == 0])

    if cfg["include_even_pool"]:
        m_build = f"  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def])) (geometryE sh5 (by simp [CertH5.ports, List.subset_def]))"
    else:
        m_build = f"  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))"
    if use_sinz:
        m_build += f"\n  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩"

    sinz_param = " (sz : CertH5.Sinz.SinzModel p w)" if use_sinz else ""
    link_sig = (
        f"private theorem link {{p : Path}} {{w : List Nat}} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w){extra_u_params.replace('Valid f', 'Valid (CertH5.Sinz.extAssign p w)')} :\n    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=\n  {link_expr}"
        if use_sinz else
        f"private theorem link {{f : Nat → Bool}} (m : CertH5.Model f){extra_u_params} :\n    Replay.Claims f s0 :=\n  {link_expr}"
    )
    link_call = f"C5Leaf.link m sz{extra_u_args}" if use_sinz else f"C5Leaf.link m{extra_u_args}"

    src = f"""import OMAReductions.R_{parent_ns}
import Mathlib

{cfg["header"]}

namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

private def s0 : Replay.Store :=
  {s0_expr}

private def code : Nat :=
  {code_hex}

private theorem check : Replay.Compact.run s0 {nextslot} code {n_steps} {final_slot} == {bits_clause_expr(final_bits)} := by
  decide +kernel

private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f ({bits_clause_expr(final_bits)}) := by
  have hr := Replay.Compact.run_sound f s0 {nextslot} code {n_steps} {final_slot} h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

{link_sig}

private theorem block (f : Nat → Bool) (h : Valid f ({bits_clause_expr(final_bits)})){block_hyps} : False := by
{block_proof}
end C5Leaf

open Wedge Q7.OrbitH5 CertH5 in
theorem main : OMA.R_{parent_ns}.H{my_h} := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has{u_intro}{j_intro}
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun h => inj _ _ (congrArg Prod.fst h) (congrArg Prod.snd h), adj⟩
  obtain ⟨w, d, h⟩ := Carries.sheet g a b c d e f l b2 c2 d2 e2 sh
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    exact (h.ports x).mp (Carries.port (has x hx) lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
{m_build}
{eu_proofs}  have result := C5Leaf.last ({asg}) ({link_call})
{b_proofs}  exact C5Leaf.block ({asg}) result{b_args}
"""
    out_bytes = src.encode()
    assert len(out_bytes) <= 524288, f"LEAF TOO BIG: {nid} = {len(out_bytes)}"
    assert "sorry" not in src and "admit" not in src, f"FORBIDDEN TOKEN in {nid}"
    (cfg["out_dir"] / f"{full_target}.lean").write_bytes(out_bytes)
    return (full_target, len(out_bytes), len(roots), len(steps))

def emit_tree_case(cfg):
    global G_CFG
    t0 = time.time()
    name = cfg["name"]
    out_dir = cfg["out_dir"]
    out_dir.mkdir(parents=True, exist_ok=True)
    plan_path = DAG_DIR / f"{name}.plan.txt"
    leaves_path = DAG_DIR / f"{name}.leaves.bin"

    splits = {}
    for ln in plan_path.read_text().splitlines():
        if ln.startswith("SPLIT "):
            parts = ln.split(); splits[parts[1]] = int(parts[2])

    clause_meta, bad_even_cols = build_clause_map(
        cfg["ports"],
        extra_units=cfg.get("extra_units"),
        include_even_pool=cfg.get("include_even_pool", False),
        use_even_counter_k=cfg.get("use_even_counter_k"),
    )
    header = build_header(
        cfg["ports"],
        include_even_pool=cfg.get("include_even_pool", False),
        use_even_counter_k=cfg.get("use_even_counter_k"),
        bad_even_cols=bad_even_cols,
    )
    assert "sorry" not in header and "admit" not in header, f"sorry in header for {name}"
    cfg["clause_meta"] = clause_meta
    cfg["header"] = header
    G_CFG = cfg

    # Emit internal split reductions
    base_body = cfg["base_hyp_body"]
    assert base_body.rstrip().endswith("False")
    base_head = re.sub(r"\s*False\s*$", "", base_body.rstrip())
    extra_units = cfg.get("extra_units") or []
    u_intro = (" " + " ".join(f"u{k}" for k in range(len(extra_units)))) if extra_units else ""

    def hyp_with_path(path):
        items = ",".join(
            f"({(var-1)%64},{'true' if (var-1)//64==0 else 'false'},{'true' if val==1 else 'false'})"
            for var, val in reversed(path)
        )
        return base_head + f"\n  (∀ z ∈ ([{items}] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False"

    int_count = 0; max_hyp = 0; tot_bytes = 0
    def emit_int(nid, path):
        nonlocal int_count, max_hyp, tot_bytes
        if nid not in splits: return
        var = splits[nid]
        col = (var - 1) % 64; lay = (var - 1) // 64; bstr = "true" if lay == 0 else "false"
        h1b = hyp_with_path(path + [(var, 1)])
        h2b = hyp_with_path(path + [(var, 0)])
        assert len(h1b) <= 2000 and len(h2b) <= 2000, f"Hyp > 2000 in {nid}: {len(h1b)}, {len(h2b)}"
        max_hyp = max(max_hyp, len(h1b), len(h2b))
        if nid == name:
            p_stem = cfg["parent_stem"]; h_i = cfg["h_idx"]; m_stem = f"{p_stem}.H{h_i}.R1"
        else:
            rel = nid[len(name):]
            h_i = 1 if rel.endswith("H1") else 2
            p_stem = f"{cfg['parent_stem']}.H{cfg['h_idx']}{rel[:-3]}"
            m_stem = f"{cfg['parent_stem']}.H{cfg['h_idx']}{rel}.R1"
        p_ns = p_stem.replace(".", "_"); m_ns = m_stem.replace(".", "_")
        j_arg = " jall" if path else ""
        ext_t = (
            "fun z hz => by rcases List.mem_cons.mp hz with rfl | hmem; · exact ⟨fun _ => rfl, fun _ => en⟩; · exact jall z hmem"
            if path else
            "fun z hz => by rcases List.mem_cons.mp hz with rfl | hmem; · exact ⟨fun _ => rfl, fun _ => en⟩; · exact False.elim (List.not_mem_nil hmem)"
        )
        ext_f = (
            "fun z hz => by rcases List.mem_cons.mp hz with rfl | hmem; · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩; · exact jall z hmem"
            if path else
            "fun z hz => by rcases List.mem_cons.mp hz with rfl | hmem; · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩; · exact False.elim (List.not_mem_nil hmem)"
        )
        src = (
            f"import OMAReductions.R_{p_ns}\nimport Mathlib\n\nnamespace OMA.R_{m_ns}\n\n"
            + f"def H1 : Prop :=\n{h1b}\n\ndef H2 : Prop :=\n{h2b}\n\n"
            + f"theorem main : H1 → H2 → OMA.R_{p_ns}.H{h_i} := by\n"
            + f"  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has{u_intro}{j_arg}\n"
            + f"  by_cases en : ∃ i, q i = (fun h : Fin 6 => ({col} : Nat).testBit h.val) ∧ (s i == s 0) = {bstr}\n"
            + f"  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has{u_intro} ({ext_t})\n"
            + f"  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has{u_intro} ({ext_f})\n\n"
            + f"end OMA.R_{m_ns}\n"
        )
        b = src.encode(); assert len(b) <= 524288
        (out_dir / f"{m_stem}.lean").write_bytes(b)
        int_count += 1; tot_bytes += len(b)
        emit_int(f"{nid}.R1.H1", path + [(var, 1)])
        emit_int(f"{nid}.R1.H2", path + [(var, 0)])

    emit_int(name, [])

    # Stream leaves in parallel with Pool(8)
    W = cfg["W"]; stride = 24 + 8 * W
    leaf_recs = []
    with open(leaves_path, "rb") as fp, Pool(8) as pool:
        batch = []
        while True:
            hdr = fp.read(4)
            if not hdr: break
            id_len = struct.unpack("<I", hdr)[0]
            nid = fp.read(id_len).decode()
            dp = struct.unpack("<I", fp.read(4))[0]
            path = [struct.unpack("<ii", fp.read(8)) for _ in range(dp)]
            n_nodes, sink = struct.unpack("<II", fp.read(8))
            raw_nodes = fp.read(n_nodes * stride)
            batch.append((nid, path, n_nodes, sink, raw_nodes))
            if len(batch) == 32:
                leaf_recs.extend(pool.map(process_leaf_worker, batch))
                batch = []
        if batch:
            leaf_recs.extend(pool.map(process_leaf_worker, batch))

    max_leaf = max(r[1] for r in leaf_recs)
    tot_bytes += sum(r[1] for r in leaf_recs)
    dt = time.time() - t0
    print(f"EMIT {name:26s}: int={int_count:4d} leaves={len(leaf_recs):4d} max_leaf={max_leaf:6d}B max_hyp={max_hyp:4d} tot={tot_bytes/1048576:6.2f}MB ({dt:.2f}s)", flush=True)
    return {"name": name, "int": int_count, "leaves": len(leaf_recs), "max_leaf": max_leaf, "max_hyp": max_hyp, "tot_bytes": tot_bytes}

if __name__ == "__main__":
    # Clean old output dirs first
    import shutil
    for sub in ["sq3_missing", "h4/trees"]:
        d = OUT_ROOT / sub
        if d.exists(): shutil.rmtree(d)

    red_files, singleton_targets = emit_h4_decomposition()
    print(f"Emitted 5 H4 decomposition reductions: {red_files}", flush=True)

    # 1. ALL 13 missing children of square5_delivery3
    cases = json.loads((REPO / "checkpoints/q7-terminal/cases.json").read_text())
    sq3_children = [
        ("square5_delivery311443", "square5_delivery31144", 3),
        ("square5_delivery311444", "square5_delivery31144", 4),
        ("square5_delivery31144144", "square5_delivery3114414", 4),
        ("square5_delivery311441433", "square5_delivery31144143", 3),
        ("square5_delivery311441434", "square5_delivery31144143", 4),
        ("square5_delivery311441432", "square5_delivery31144143", 2),
        ("square5_delivery311442", "square5_delivery31144", 2),
        ("square5_delivery312", "square5_delivery31", 2),
        ("square5_delivery313", "square5_delivery31", 3),
        ("square5_delivery314", "square5_delivery31", 4),
        ("square5_delivery32", "square5_delivery3", 2),
        ("square5_delivery33", "square5_delivery3", 3),
        ("square5_delivery34", "square5_delivery3", 4),
    ]
    summary = {"h4_reductions": red_files, "sq3_missing": [], "h4_slack1": []}
    print("\n=== Emitting ALL 13 missing children of square5_delivery3 ===", flush=True)
    for child, parent, hnum in sq3_children:
        p_target = cases[parent]["target"]
        src_p = (Path("/workspace/snake-in-the-box-q7/c5_recon/deep") / f"{parent}.lean").read_text()
        m = re.search(rf"def H{hnum} : Prop :=(.*?)(?=\ndef H|\ntheorem main)", src_p, re.S)
        body = m.group(1).strip()
        units = []
        for lm in re.finditer(r"\(\(∃ i, q i = \(fun h : Fin 6 => \((\d+) : Nat\)\.testBit h\.val\) ∧ s i (=|≠) s 0\) ↔ (True|False)\)", body):
            col_s, eq_s, tf_s = int(lm.group(1)), lm.group(2), lm.group(3)
            var = 1 + col_s + (0 if eq_s == "=" else 64)
            units.append(var if tf_s == "True" else -var)
        cnf_hdr = (WORK / "h4_proofs" / f"{child}.cnf").read_text().splitlines()[0]
        nv = int(cnf_hdr.split()[2])
        res = emit_tree_case({
            "name": child,
            "ports": [0, 12, 48, 60, 31],
            "W": 9 if nv <= 280 else 16,
            "parent_stem": f"{p_target}.R1",
            "h_idx": hnum,
            "out_dir": OUT_ROOT / "sq3_missing",
            "include_even_pool": False,
            "use_even_counter_k": 5 if nv > 280 else None,
            "extra_units": units,
            "base_hyp_body": body,
        })
        summary["sq3_missing"].append(res)

    # 2. ALL 6 slack-1 H4 trees (including H4_S1_21_42!)
    print("\n=== Emitting ALL 6 slack-1 H4 trees ===", flush=True)
    for pa, pb in [(21, 26), (21, 41), (31, 37), (21, 11), (31, 35), (21, 42)]:
        name = f"H4_S1_{pa}_{pb}"
        p_stem, h_idx, ports, base_hyp = singleton_targets[(pa, pb)]
        res = emit_tree_case({
            "name": name,
            "ports": ports,
            "W": 9,
            "parent_stem": p_stem,
            "h_idx": h_idx,
            "out_dir": OUT_ROOT / "h4" / "trees" / name,
            "include_even_pool": True,
            "use_even_counter_k": None,
            "extra_units": [],
            "base_hyp_body": base_hyp,
        })
        summary["h4_slack1"].append(res)

    (OUT_ROOT / "emit_summary.json").write_text(json.dumps(summary, indent=2))
    print("\nALL DONE! Saved summary to", OUT_ROOT / "emit_summary.json")
