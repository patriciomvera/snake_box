#!/usr/bin/env python3
"""UNVERIFIED draft generator for the C5.H2.H1.R1.H1 coverage children.
Reuses the Wedge block of accepted square5_delivery1 verbatim and the existing
fifth-port case tables extracted from proofs_h1_v2. No Lean is run."""
import json, hashlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
cov = json.loads((HERE/"coverage_tables.json").read_text())
wedge = (HERE/"wedge_block_square5_delivery1.lean.txt").read_text()
T = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1"
MOD = "R_" + T.replace(".", "_")

def L(xs): return "[" + ", ".join(map(str, xs)) + "]"
def code(p): return sum(v << (3*i) for i, v in enumerate(p))

# target order and the disjunct that closes each one
SPEC = {
 "H1": dict(n=31, nt=False, fixed=[[0,12,48,61],[0,12,31,47,48],[0,12,48,60,31]], ys=[7,19,21,35,37,55]),
 "H2": dict(n=21, nt=True, fixed=[[0,12,48,31],[0,12,48,61],[0,12,48,60,21]], ys=[7,11,22,25,26,41,42]),
 "H3": dict(n=7, nt=True, fixed=[[0,12,48,21],[0,12,48,31],[0,12,48,61]], ys=[11,19]),
}

ENGINE = r'''
namespace Coverage
open Wedge

def ax (m : Nat) (i : Fin 6) : Fin 6 := ⟨((m >>> (3 * i.val)) &&& 7) % 6, Nat.mod_lt _ (by decide)⟩
def mp (k : Nat) : Nat × Nat × Nat := (maps[k]?).getD (0, 0, 0)
def tg (k : Nat) : List Nat := (targets[k]?).getD []
def row (x : Nat) : Nat × Nat × Nat := (rows[x]?).getD (3, 0, 0)
def fwd (m : Nat × Nat × Nat) : Fin 6 → Fin 6 := ax m.1
def bwd (m : Nat × Nat × Nat) : Fin 6 → Fin 6 := ax m.2.1
def off (m : Nat × Nat × Nat) : Word 6 := bits m.2.2
def act (m : Nat × Nat × Nat) (z : Word 6) : Word 6 := fun j => off m (fwd m j) != z (fwd m j)

def slot (x : Nat) : Bool := !base.contains x && !near base x
def axes : List (Fin 6) := [0, 1, 2, 3, 4, 5]
def invOK (m : Nat × Nat × Nat) : Bool :=
  axes.all fun i => bwd m (fwd m i) == i && fwd m (bwd m i) == i
def same (m : Nat × Nat × Nat) (z y : Nat) : Bool :=
  axes.all fun i => act m (bits z) i == bits y i

def capOK (x : Nat) : Bool :=
  base.contains (row x).2.1 && base.contains (row x).2.2 &&
  decide (odd6 (row x).2.1 = false) && decide (odd6 (row x).2.2 = false) && decide (odd6 x = false) &&
  decide (15 < cube.countP (near [(row x).2.1, (row x).2.2, x]))
def triOK (x : Nat) : Bool :=
  base.contains (row x).2.1 && base.contains (row x).2.2 && decide ((row x).2.1 ≠ (row x).2.2) &&
  decide (0 < overlap (row x).2.1 (row x).2.2) && decide (0 < overlap (row x).2.1 x) &&
  decide (0 < overlap (row x).2.2 x)
def isoOK (x : Nat) : Bool :=
  decide ((row x).2.1 < maps.length) && decide ((row x).2.2 < targets.length) && invOK (mp (row x).2.1) &&
  (tg (row x).2.2).all fun y => (x :: base).any fun z => same (mp (row x).2.1) z y
def ok (x : Nat) : Bool :=
  if slot x then
    if (row x).1 = 0 then capOK x
    else if (row x).1 = 1 then triOK x
    else if (row x).1 = 2 then isoOK x
    else false
  else true

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem tableOK : cube.all ok = true := by decide +kernel

theorem axes_mem (i : Fin 6) : i ∈ axes := by
  have all : ∀ j : Fin 6, j ∈ axes := by decide
  exact all i

theorem inv_back (m : Nat × Nat × Nat) (h : invOK m = true) (i : Fin 6) : bwd m (fwd m i) = i := by
  have t := List.all_eq_true.mp h i (axes_mem i)
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp t).1

theorem inv_forth (m : Nat × Nat × Nat) (h : invOK m = true) (i : Fin 6) : fwd m (bwd m i) = i := by
  have t := List.all_eq_true.mp h i (axes_mem i)
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp t).2

theorem same_eq (m : Nat × Nat × Nat) (z y : Nat) (h : same m z y = true) : act m (bits z) = bits y := by
  funext i
  exact beq_iff_eq.mp (List.all_eq_true.mp h i (axes_mem i))

def Routed (s : Fin 52 → Bool) : Prop :=
  ∃ (v : Fin 52 → Word 6) (k : Nat),
    Good (fun i => (s i, v i)) ∧ ¬Triangle (fun i => (s i, v i)) ∧
    k < targets.length ∧ ∀ y ∈ tg k, Carries s v y

set_option maxHeartbeats 8000000 in
theorem route (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : jumps (List.ofFn s) = 5)
    (nt : ¬Triangle (fun i => (s i, q i)))
    (has : ∀ a ∈ base, Carries s q a) : Routed s := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e), adj⟩
  obtain ⟨w, d, h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ, jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have sub : base ⊆ d := by
    intro a ha
    exact (has a ha).port (baseLt a ha) h
  obtain ⟨x, hx, nx⟩ : ∃ x ∈ d, x ∉ base := by
    apply Classical.byContradiction
    intro no
    have small := h.distinct.length_le_of_subset (show d ⊆ base by
      intro a ha
      apply Classical.byContradiction; intro e; exact no ⟨a, ha, e⟩)
    rw [h.size, show base.length = 4 by rfl] at small
    omega
  obtain ⟨z, pz, hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have ez : z = bits x := by
    funext i
    exact (pack_bit z i).symm.trans (congrArg (fun a : Nat => a.testBit i.val) hz)
  have px : Carries s q x := by rwa [ez] at pz
  have notAdj : near base x = false := by
    apply Classical.byContradiction; intro bad
    obtain ⟨a, ha, ad⟩ := List.any_eq_true.mp (show near base x = true from by cases t : near base x <;> simp [t] at bad ⊢)
    obtain ⟨u, pu, hu⟩ := h.port a (sub ha)
    exact separate s q adj u z pu pz ((adj_pack _ _).mp (by rw [hu, hz]; exact ad))
  have sl : slot x = true := by
    have nc : base.contains x = false := by
      cases e : base.contains x
      · rfl
      · exact absurd (List.contains_iff_mem.mp e) nx
    simp only [slot, nc, notAdj, Bool.not_false, Bool.and_self]
  have chk : ok x = true := List.all_eq_true.mp tableOK x (List.mem_range.mpr lt)
  unfold ok at chk
  rw [if_pos sl] at chk
  by_cases k0 : (row x).1 = 0
  · rw [if_pos k0] at chk
    unfold capOK at chk
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq, List.contains_iff_mem] at chk
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, oa⟩, ob⟩, ox⟩, big⟩ := chk
    have ss : [(row x).2.1, (row x).2.2, x] ⊆ d := by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact sub ha
      · exact sub hb
      · exact hx
    have u := h.cut _ ss false (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> assumption)
    simp only [List.length_cons, List.length_nil, cap] at u
    omega
  rw [if_neg k0] at chk
  by_cases k1 : (row x).1 = 1
  · rw [if_pos k1] at chk
    unfold triOK at chk
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq, List.contains_iff_mem] at chk
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, ab⟩, o1⟩, o2⟩, o3⟩ := chk
    obtain ⟨u, pu, hu⟩ := h.port _ (sub ha)
    obtain ⟨v, pv, hv⟩ := h.port _ (sub hb)
    have ax' : (row x).2.1 ≠ x := fun e => nx (e ▸ ha)
    have bx' : (row x).2.2 ≠ x := fun e => nx (e ▸ hb)
    exact (nt ⟨u, v, z, pu, pv, pz, liftNear _ _ _ _ hu hv ab o1,
      liftNear _ _ _ _ hu hz ax' o2, liftNear _ _ _ _ hv hz bx' o3⟩).elim
  rw [if_neg k1] at chk
  by_cases k2 : (row x).1 = 2
  · rw [if_pos k2] at chk
    unfold isoOK at chk
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at chk
    obtain ⟨⟨⟨_, hk⟩, inv⟩, all⟩ := chk
    let m := mp (row x).2.1
    obtain ⟨inj', adj', lift, nt'⟩ :=
      transport s q inj adj (off m) (fwd m) (bwd m) (inv_back m inv) (inv_forth m inv)
    let q' : Fin 52 → Word 6 := fun i => act m (q i)
    refine ⟨q', (row x).2.2, ⟨fun i j e => inj' i j (congrArg Prod.fst e) (congrArg Prod.snd e), adj'⟩,
      nt' nt, hk, ?_⟩
    intro y hy
    obtain ⟨a, ha, sa⟩ := List.any_eq_true.mp (List.all_eq_true.mp all y hy)
    have pa : Carries s q a := by
      rcases List.mem_cons.mp ha with rfl | hb
      · exact px
      · exact has a hb
    have pb := lift (bits a) pa
    change Port (fun i => (s i, q' i)) (act m (bits a)) at pb
    rw [same_eq m a y sa] at pb
    exact pb
  · rw [if_neg k2] at chk
    exact absurd chk (by decide)

end Coverage
'''

def build(h):
    sp = SPEC[h]
    base = cov[h]["base"]
    targets = sp["fixed"] + [[0, 12, 48, sp["n"], y] for y in sp["ys"]]
    key = {frozenset(t): i for i, t in enumerate(targets)}
    maps, rows = [], [(3, 0, 0)] * 64
    for r in cov[h]["rows"]:
        x = r["x"]
        if r["kind"] == "cap":
            rows[x] = (0, r["t"][0], r["t"][1])
        elif r["kind"] == "tri":
            rows[x] = (1, r["t"][0], r["t"][1])
        else:
            q, c = r["q"], r["c"]
            t = [q.index(i) for i in range(6)]
            u = sum(((c >> t[j]) & 1) << j for j in range(6))
            m = (code(q), code(t), u)
            if m not in maps: maps.append(m)
            rows[x] = (2, maps.index(m), key[frozenset(r["ts"])])
    def tup(ts): return "[" + ",\n  ".join(f"({a}, {b}, {c})" for a, b, c in ts) + "]"
    data = f'''
namespace Coverage
def base : List Nat := {L(base)}
def maps : List (Nat × Nat × Nat) := {tup(maps)}
def targets : List (List Nat) := [{", ".join(L(t) for t in targets)}]
def rows : List (Nat × Nat × Nat) := {tup(rows)}
theorem baseLt : ∀ a ∈ base, a < 64 := by decide
end Coverage
'''
    branches = []
    for i in range(len(targets)):
        if i == 0: e = "Or.inl hv"
        elif i == 1: e = "Or.inr (Or.inl hv)"
        elif i == 2: e = "Or.inr (Or.inr (Or.inl hv))"
        else: e = f"Or.inr (Or.inr (Or.inr ⟨{sp['ys'][i-3]}, by decide, hv⟩))"
        branches.append(f"  · exact {e}")
    ntpart = "ntv, " if sp["nt"] else ""
    disj = " ∨ ".join(f"k = {i}" for i in range(len(targets)))
    rfls = " | ".join("rfl" for _ in targets)
    sol = f'''
open Wedge Coverage in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.{MOD}.{h} := by
  intro s q inj adj a b c d e f sum b2 c2 d2 e2 shape _ _ nt _ p0 p12 p48 pn
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc, jumpsRun, stepRun, lastRun]
    decide
  have has : ∀ y ∈ base, Carries s q y := by
    intro y hy
    simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨v, k, g, ntv, hk, hv⟩ := route s q inj adj cnt nt has
  refine ⟨v, fun i j a b => g.1 (Prod.ext a b), g.2, {ntpart}?_⟩
  rw [show targets.length = {len(targets)} by rfl] at hk
  have kk : {disj} := by omega
  rcases kk with {rfls}
''' + "\n".join(branches) + "\n"
    head = (f"import OMAReductions.{MOD}\nimport Mathlib\n\n"
            "/- UNVERIFIED draft. Not run through Lean or checker 26b4f6bc.\n"
            "   Wedge block copied verbatim from accepted square5_delivery1 (021dca2a).\n"
            "   Coverage replaces Wedge.Fifth.FixedS with one checked table and Wedge.transport. -/\n\n")
    txt = head + wedge + "\n" + data + ENGINE + sol
    out = HERE / f"UNVERIFIED_{T}.{h}.lean"
    out.write_text(txt)
    print(h, out.stat().st_size, "maps", len(maps), "targets", len(targets), hashlib.sha256(txt.encode()).hexdigest()[:12])

for h in ("H1", "H2", "H3"):
    build(h)
