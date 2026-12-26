import os, sys, struct, hashlib, time, re
from pathlib import Path
from multiprocessing import Pool

sys.path.insert(0, '/workspace/snake-in-the-box-q7/c5_h2_h1_work/unpacked/Higher-5/H5')
os.chdir('/workspace/snake-in-the-box-q7/c5_h2_h1_work/unpacked/Higher-5/H5')
from physical import C, firstCycle, charges

WORK = Path('/workspace/snake-in-the-box-q7/c5_h2_h1_work')
DELIV = WORK / 'delivery' / 'c5_h2_h1'
RED_DIR = DELIV / 'reductions'
PRF_DIR = DELIV / 'proofs'
RED_DIR.mkdir(parents=True, exist_ok=True)
PRF_DIR.mkdir(parents=True, exist_ok=True)

BASE_STEM = 'SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1'
BASE_NS = BASE_STEM.replace('.', '_')

# 1. Build self-contained ZH5 leaf header from audited files
leaf_ref_lines = Path('/workspace/snake-in-the-box-q7/c5_recon/term/leaf24432.lean').read_text().splitlines()
wedge_part = '\n'.join(leaf_ref_lines[2:562])  # lines 3..562 (namespace Wedge .. end Wedge)
replay_part = '\n'.join(leaf_ref_lines[2024:2165])  # lines 2025..2165 (Replay .. end Replay.Compact)
# Use tight pivot mask for 280 vars (562 bits) for faster decide +kernel
replay_part = replay_part.replace('((2^7130-1)/3)', '((2^562-1)/3)')

# Read H5 Lean sources and adapt to self-contained (zero private imports)
h5_dir = Path('/workspace/snake-in-the-box-q7/c5_h2_h1_work/unpacked/Higher-5/H5')

def clean_h5(txt):
    out = []
    for ln in txt.splitlines():
        if ln.startswith('import ') or ln.startswith('#print '):
            continue
        ln = ln.replace('open Q7.Orbit001247', 'open Wedge')
        ln = ln.replace('open Q7.OrbitH5 Q7.Orbit001247', 'open Wedge Q7.OrbitH5')
        ln = ln.replace('open Q7.Orbit001247 Higher', 'open Wedge')
        ln = ln.replace('open SnakeCut SnakeOneCrossing SnakePairPacking CertH5', 'open Wedge CertH5')
        ln = ln.replace('Higher.Sheet', 'Wedge.Sheet')
        out.append(ln)
    return '\n'.join(out)

zh5_logic = clean_h5((h5_dir / 'ZH5Logic.lean').read_text())
zh5_geom = clean_h5((h5_dir / 'ZH5Geometry.lean').read_text())
zh5_rules = clean_h5((h5_dir / 'ZH5Rules.lean').read_text())
zh5_wit = clean_h5((h5_dir / 'ZH5Witness.lean').read_text())
# Adapt Physical in ZH5Witness to use ne : (p 0).1 ≠ (p 51).1 directly
zh5_wit = zh5_wit.replace('  num : Higher.crossings p = 5', '  ne : (p 0).1 ≠ (p 51).1')
zh5_wit = zh5_wit.replace(
    'theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by\n  have a := Higher.lastSide p (by rw [h.num])\n  exact if_neg (Ne.symm a)',
    'theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by\n  unfold layer; exact if_neg (Ne.symm h.ne)'
)
zh5_deg = clean_h5((h5_dir / 'ZH5Degree.lean').read_text())
zh5_mod = clean_h5((h5_dir / 'ZH5Model.lean').read_text())

ZH5_HEADER = '\n'.join([
    wedge_part,
    replay_part,
    zh5_logic,
    zh5_geom,
    zh5_rules,
    zh5_wit,
    zh5_deg,
    zh5_mod,
])
print(f"Built self-contained ZH5_HEADER: {len(ZH5_HEADER.encode())} bytes")

# Helper: map CNF clause index (0-based into C) to CertH5.Model method call
def clause_call(idx):
    c = C[idx]
    a = c[0]; x = (abs(a) - 1) % 64; s = (abs(a) - 1) // 64
    if idx >= firstCycle: return f'cycleC {[-i for i in c]}'
    if idx in charges:
        u, s0, y, t = charges[idx]
        return f'unitC {u} {s0}' if y is None else f'pairC {u} {s0} {y} {t}'
    if len(c) == 1: return f'pinC {x} {s}' if a > 0 else f'forcedC {x} {s}'
    if a > 0: return f'filledC {x}'
    if len(c) == 2:
        b = c[1]
        if a <= -257: return f'conC {(-a - 257) // 2}'
        if a <= -129: return f'bitC {(-a - 129) % 64} {(-a - 129) // 64} {((b - 257) % 12) // 2}'
        y = (-b - 1) % 64
        if x == y: return f'sepC {x}'
        raise ValueError(c)
    tag = 'upC' if c[1] < 0 else 'lowC'
    return f'{tag} {x} {s} {[ (abs(z) - 1) % 64 for z in c[1:] if abs(z) <= 128 ]}'

def hyp_body(path):
    base = """  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0, 12, 31, 47, 48] : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) →"""
    if not path:
        return base + " False"
    lits = []
    for var, val in path:
        col = (var - 1) % 64
        lay = (var - 1) // 64
        bstr = "true" if lay == 0 else "false"
        lits.append(f"seen {col} {bstr}" if val == 1 else f"¬seen {col} {bstr}")
    return base + "\n  let seen := fun (n : Nat) (b : Bool) => ∃ i, q i = (fun h : Fin 6 => n.testBit h.val) ∧ (s i == s 0) = b\n  " + " → ".join(lits) + " → False"

# 2. Parse zh5_plan.txt and emit ALL internal reduction nodes!
t0 = time.time()
splits = {}
leaf_paths = {}
for ln in (WORK / 'zh5_plan.txt').read_text().splitlines():
    parts = ln.split()
    if parts[0] == 'SPLIT':
        splits[parts[1]] = int(parts[2])
    elif parts[0] == 'LEAF':
        nid = parts[1]
        p = [tuple(map(int, tok.split('='))) for tok in parts[4:]]
        leaf_paths[nid] = p

# Reconstruct path for every internal node from top-down traversal
def emit_internal(nid, path):
    if nid not in splits:
        assert nid in leaf_paths and leaf_paths[nid] == path
        return []
    var = splits[nid]
    col = (var - 1) % 64
    lay = (var - 1) // 64
    bstr = "true" if lay == 0 else "false"

    full_target = f"{BASE_STEM}.{nid}"
    parent_stem, h_idx = full_target.rsplit('.H', 1)
    parent_ns = parent_stem.replace('.', '_')
    my_stem = f"{full_target}.R1"
    my_ns = my_stem.replace('.', '_')

    h1_body = hyp_body(path + [(var, 1)])
    h2_body = hyp_body(path + [(var, 0)])
    assert len(h1_body) <= 2000, f"H1 too long: {len(h1_body)}"
    assert len(h2_body) <= 2000, f"H2 too long: {len(h2_body)}"

    j_vars = " ".join(f"j{k}" for k in range(len(path)))
    j_intro = (" " + j_vars) if j_vars else ""
    j_pass = (" " + j_vars) if j_vars else ""

    src = f"""import OMAReductions.R_{parent_ns}
import Mathlib

namespace OMA.R_{my_ns}

def H1 : Prop :=
{h1_body}

def H2 : Prop :=
{h2_body}

theorem main : H1 → H2 → OMA.R_{parent_ns}.H{h_idx} := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_intro}
  by_cases en : ∃ i, q i = (fun h : Fin 6 => ({col} : Nat).testBit h.val) ∧ (s i == s 0) = {bstr}
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_pass} en
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_pass} en

end OMA.R_{my_ns}
"""
    out_file = RED_DIR / f"{my_stem}.lean"
    out_file.write_text(src)
    recs = [(out_file.name, len(src.encode()), max(len(h1_body), len(h2_body)))]
    recs.extend(emit_internal(f"{nid}.R1.H1", path + [(var, 1)]))
    recs.extend(emit_internal(f"{nid}.R1.H2", path + [(var, 0)]))
    return recs

int_recs = emit_internal("H2", [])
print(f"Emitted {len(int_recs)} internal reductions in {time.time()-t0:.2f}s (max bytes={max(r[1] for r in int_recs)}, max hyp={max(r[2] for r in int_recs)})")

# 3. Read zh5_leaves.bin and emit + verify ALL 2,306 terminal leaves in parallel!
EVEN562 = (1 << 562) // 3  # (2^562 - 1) / 3

def encode_readbits(m):
    bits = []
    t = m
    while t:
        v = t & -t
        t -= v
        bits.append(v.bit_length() - 1)
    assert len(bits) <= 40, f"too many bits in root clause: {len(bits)}"
    return sum(b << (13 * k) for k, b in enumerate(bits))

def build_store_and_slots(root_list):
    # root_list = [(node_idx, orig_id, mask)]
    def rec_slots(xs, i=0, k=1):
        if len(xs) == 1: return {xs[0][0]: i}
        j = len(xs) // 2
        return rec_slots(xs[:j], i, k * 2) | rec_slots(xs[j:], i + k, k * 2)
    def rec_store(xs):
        if len(xs) == 1: return f"(leaf {encode_readbits(xs[0][2])})"
        j = len(xs) // 2
        return f"(.fork {rec_store(xs[:j])} {rec_store(xs[j:])})"
    def rec_link(xs, defs, prefix):
        if len(xs) <= 32:
            def expr(ys):
                if len(ys) == 1: return f"(m.{clause_call(ys[0][1] - 1)} (by decide))"
                m = len(ys) // 2
                return f"⟨{expr(ys[:m])}, {expr(ys[m:])}⟩"
            return expr(xs)
        j = len(xs) // 2
        l = rec_link(xs[:j], defs, prefix + 'L')
        r = rec_link(xs[j:], defs, prefix + 'R')
        name = f"lk_{prefix}"
        defs.append(f"private theorem {name} {{f : Nat → Bool}} (m : CertH5.Model f) : Replay.Claims f {rec_store(xs)} := ⟨{l}, {r}⟩")
        return f"({name} m)"
    sl = rec_slots(root_list)
    s0_expr = rec_store(root_list)
    defs = []
    # To avoid duplicating huge s0_expr in private theorems, just build a single balanced proof expression
    # (for <=1600 roots, a flat tree of 1600 pairs is ~60 KiB and elaborates in <1s with maxRecDepth 65536)
    def rec_expr(ys):
        if len(ys) == 1: return f"(m.{clause_call(ys[0][1] - 1)} (by decide))"
        m = len(ys) // 2
        return f"⟨{rec_expr(ys[:m])}, {rec_expr(ys[m:])}⟩"
    link_expr = rec_expr(root_list)
    return sl, s0_expr, link_expr

def process_leaf(item):
    nid, path, n_nodes, sink, raw_nodes = item
    # Unpack nodes: each Node in C has 5 uint32 + 4 bytes padding + 9 uint64 = 96 bytes!
    # Wait: let's verify sizeof(Node) = 96!
    roots = []
    steps = []
    masks = [0] * n_nodes
    for idx in range(n_nodes):
        off = idx * 96
        is_r, oid, a, b, k = struct.unpack_from('<IIIII', raw_nodes, off)
        ws = struct.unpack_from('<9Q', raw_nodes, off + 24)
        m = 0
        for wi in range(8, -1, -1):
            m = (m << 64) | ws[wi]
        masks[idx] = m
        if is_r:
            roots.append((idx, oid, m))
        else:
            steps.append((idx, a, b, k, m))

    assert len(roots) >= 1
    sl, s0_expr, link_expr = build_store_and_slots(roots)
    nextslot = 1 << (len(roots) - 1).bit_length() if len(roots) > 1 else 1
    assert nextslot + len(steps) <= 32768, f"slot overflow: {nextslot} + {len(steps)}"

    # Simulate exact Replay.Store and pack Replay.Compact code!
    store = {sl[idx]: m for idx, _, m in roots}
    step_triples = []
    for j, (idx, a, b, k, m) in enumerate(steps):
        sa = sl[a]; sb = sl[b]
        ma = store[sa]; mb = store[sb]
        # Verify exact Replay.pivot!
        piv_mask = (ma & (mb >> 1)) & EVEN562
        assert piv_mask != 0, f"no pivot in {nid} step {j}"
        piv = (piv_mask.bit_length() - 1) // 2
        assert piv == k, f"pivot mismatch in {nid} step {j}: got {piv}, expected {k}"
        res_m = (ma ^ (1 << (2 * k))) | (mb ^ (1 << (2 * k + 1)))
        assert res_m == m, f"mask mismatch in {nid} step {j}"
        slot_i = nextslot + j
        store[slot_i] = res_m
        sl[idx] = slot_i
        step_triples.append((slot_i, sa, sb))

    # Pack Replay.Compact code backwards
    code = 0
    for slot_i, sa, sb in reversed(step_triples):
        if sa == slot_i - 1:
            code = 4 * sb + (code << 17)
        elif sb == slot_i - 1:
            code = 1 + 4 * sa + (code << 17)
        else:
            code = 2 + 4 * (sa + 32768 * sb) + (code << 32)

    # Independent unpack verification of Replay.Compact!
    c_tmp = code
    for j, (slot_i, sa, sb) in enumerate(step_triples):
        tag = c_tmp & 3
        if tag == 0:
            w = (slot_i - 1) + 32768 * ((c_tmp >> 2) & 32767)
            c_tmp >>= 17
        elif tag == 1:
            w = ((c_tmp >> 2) & 32767) + 32768 * (slot_i - 1)
            c_tmp >>= 17
        else:
            w = (c_tmp >> 2) & 1073741823
            c_tmp >>= 32
        assert (w & 32767) == sa and ((w >> 15) & 32767) == sb

    last_slot = sl[sink]
    final_mask = store[last_slot]

    # Verify every bit in final_mask is falsified by path!
    path_map = {var: (idx_p, val) for idx_p, (var, val) in enumerate(path)}
    final_bits = []
    t = final_mask
    while t:
        v = t & -t
        t -= v
        bit = v.bit_length() - 1
        var = bit // 2
        is_neg = (bit % 2 == 1)
        assert var in path_map, f"bit {bit} (var {var}) not in path for {nid}"
        idx_p, val = path_map[var]
        # bit 2*var is +var (false when val==0); bit 2*var+1 is -var (false when val==1)
        assert (is_neg and val == 1) or ((not is_neg) and val == 0), f"polarity mismatch for {nid}"
        final_bits.append((bit, var, val, idx_p))

    full_target = f"{BASE_STEM}.{nid}"
    parent_stem, h_idx = full_target.rsplit('.H', 1)
    parent_ns = parent_stem.replace('.', '_')

    # Build last theorem
    if len(steps) == 0:
        last_thm = f"""theorem last (f : Nat → Bool) (c : Replay.Claims f s0) : Replay.Sat f {final_mask} := by
  have h := Replay.init c {last_slot}
  rw [show Replay.get s0 {last_slot} = {final_mask} by decide +kernel] at h
  exact h"""
    else:
        last_thm = f"""theorem last (f : Nat → Bool) (c : Replay.Claims f s0) : Replay.Sat f {final_mask} := by
  have h := Replay.Compact.sound (Replay.init c) {len(steps)} {nextslot} 0x{code:x} {last_slot}
  rw [show Replay.get (Replay.run {len(steps)} s0 {nextslot} (Replay.Compact.unpack {len(steps)} {nextslot} 0x{code:x})) {last_slot} = {final_mask} by decide +kernel] at h
  exact h"""

    # Build block theorem
    if final_mask == 0:
        block_thm = """theorem block (f : Nat → Bool) (h : Replay.Sat f 0) : False := Replay.refute h"""
        b_proofs = ""
        b_args = ""
    else:
        top_bit = final_mask.bit_length()
        b_params = "\n    ".join(f"(b{var} : f {var} = {'true' if val == 1 else 'false'})" for _, var, val, _ in final_bits)
        disj = " ∨ ".join(f"z.val={bit}" for bit, _, _, _ in final_bits)
        cases_pat = "|".join("rfl" for _ in final_bits)
        b_simp = ",".join(f"b{var}" for _, var, _, _ in final_bits)
        block_thm = f"""set_option maxHeartbeats 2000000 in
theorem block (f : Nat → Bool) (h : Replay.Sat f {final_mask})
    {b_params} : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < {top_bit} := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show {final_mask} < 2^{top_bit} by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin {top_bit}, ({final_mask} : Nat).testBit z.val → {disj} by decide +kernel) ⟨i,lo⟩ hit
  rcases c with {cases_pat} <;> simp [{b_simp}] at ok"""

        bp_lines = []
        for _, var, val, idx_p in final_bits:
            col = (var - 1) % 64
            lay = (var - 1) // 64
            bstr = "true" if lay == 0 else "false"
            if val == 1:
                bp_lines.append(f"""  have b{var} : assign p {var} = true := by
    change assign p (slot {col} {lay}) = true
    rw [Q7.OrbitH5.cell (p:=p) (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := j{idx_p}
    exact ⟨i, (coord (q i) {col} (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩""")
            else:
                bp_lines.append(f"""  have b{var} : assign p {var} = false := by
    change assign p (slot {col} {lay}) = false
    rw [Bool.eq_false_iff, Q7.OrbitH5.cell (p:=p) (by decide) (by decide)]
    rintro ⟨i, hq, hl⟩
    apply j{idx_p}
    exact ⟨i, (coord (q i) {col} (by decide)).mp hq, by unfold Q7.OrbitH5.layer at hl; simp [p] at hl; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩""")
        b_proofs = "\n".join(bp_lines) + "\n"
        b_args = " " + " ".join(f"b{var}" for _, var, _, _ in final_bits)

    j_intro = (" " + " ".join(f"j{k}" for k in range(len(path)))) if path else ""

    src = f"""import OMAReductions.R_{parent_ns}
import Mathlib

{ZH5_HEADER}

namespace ZH5Leaf
open Wedge CertH5 Q7.OrbitH5 Replay

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def s0 : Replay.Store := {s0_expr}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {{f : Nat → Bool}} (m : CertH5.Model f) : Replay.Claims f s0 :=
  {link_expr}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
{last_thm}

theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e, pack_bit]
  intro e
  obtain ⟨v, h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

{block_thm}

end ZH5Leaf

open Wedge CertH5 Q7.OrbitH5 ZH5Leaf

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_{parent_ns}.H{h_idx} := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_intro}
  let p : Wedge.Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq), adj⟩
  obtain ⟨w, d, h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc, jumpsRun, stepRun, lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ, jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [← eq, cnt] at h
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
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have result := ZH5Leaf.last (assign p) (ZH5Leaf.link m)
{b_proofs}  exact ZH5Leaf.block (assign p) result{b_args}
"""
    out_bytes = src.encode()
    assert len(out_bytes) <= 524288, f"LEAF TOO BIG: {nid} = {len(out_bytes)} bytes!"
    out_file = PRF_DIR / f"{full_target}.lean"
    out_file.write_bytes(out_bytes)
    return (out_file.name, len(out_bytes), len(roots), len(steps), len(final_bits))

# Stream leaves from zh5_leaves.bin in batches to keep RAM low
t1 = time.time()
leaf_recs = []
with open(WORK / 'zh5_leaves.bin', 'rb') as fp, Pool(8) as pool:
    batch = []
    while True:
        hdr = fp.read(4)
        if not hdr: break
        id_len = struct.unpack('<I', hdr)[0]
        nid = fp.read(id_len).decode()
        dp = struct.unpack('<I', fp.read(4))[0]
        path = [struct.unpack('<ii', fp.read(8)) for _ in range(dp)]
        n_nodes, sink = struct.unpack('<II', fp.read(8))
        raw_nodes = fp.read(n_nodes * 96)
        batch.append((nid, path, n_nodes, sink, raw_nodes))
        if len(batch) == 32:
            leaf_recs.extend(pool.map(process_leaf, batch))
            batch = []
            if len(leaf_recs) % 256 == 0:
                print(f"  emitted & verified {len(leaf_recs)} leaves (max bytes={max(r[1] for r in leaf_recs)})", flush=True)
    if batch:
        leaf_recs.extend(pool.map(process_leaf, batch))

print(f"DONE ZH5! {len(int_recs)} internal + {len(leaf_recs)} leaves = {len(int_recs)+len(leaf_recs)} files in {time.time()-t1:.2f}s")
print(f"  Internal: max_bytes={max(r[1] for r in int_recs)}, max_hyp={max(r[2] for r in int_recs)}")
print(f"  Leaves:   max_bytes={max(r[1] for r in leaf_recs)} (limit 524288), max_roots={max(r[2] for r in leaf_recs)}, max_steps={max(r[3] for r in leaf_recs)}, max_final_bits={max(r[4] for r in leaf_recs)}")
