import os, sys, struct, time, itertools as it
from pathlib import Path
from multiprocessing import Pool

sys.path.insert(0, '/workspace/snake-in-the-box-q7/c5_h2_h1_work/unpacked/F61-checked')
os.chdir('/workspace/snake-in-the-box-q7/c5_h2_h1_work/unpacked/F61-checked')
from physical import C

WORK = Path('/workspace/snake-in-the-box-q7/c5_h2_h1_work')
DELIV = WORK / 'delivery' / 'c5_h2_h1'
RED_DIR = DELIV / 'reductions'
PRF_DIR = DELIV / 'proofs'
RED_DIR.mkdir(parents=True, exist_ok=True)
PRF_DIR.mkdir(parents=True, exist_ok=True)

BASE_STEM = 'SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1'

# 1. Build self-contained F61_HEADER verbatim from audited leaf24432.lean (lines 3..2165) + lastC + exactLast
leaf_ref_lines = Path('/workspace/snake-in-the-box-q7/c5_recon/term/leaf24432.lean').read_text().splitlines()
f61_base = '\n'.join(leaf_ref_lines[2:2165])
# Tighten pivot mask for 2730 vars (5462 bits) — still < 7130 and exact!
f61_base = f61_base.replace('((2^7130-1)/3)', '((2^5462-1)/3)')

exact_last_block = """
namespace Q7.FiveReach
open Wedge CertFive

set_option maxHeartbeats 3000000 in
theorem lastC {p : Path} {d t r : List Nat} (h : Physical d t p) (sub : r ⊆ d)
    (size : r.length = 4) (l : List Nat)
    (ok : ∀ x : Fin 64, x.val ∉ r → (∀ y ∈ r, adjacent x.val y = false) → x.val ∈ l) :
    Valid (total t p d) (lits (fun x => pos (D x)) l) := by
  have e : ∃ x ∈ d, x ∉ r := by
    apply Classical.byContradiction; intro no
    have s : d ⊆ r := fun x a => Classical.byContradiction fun n => no ⟨x, a, n⟩
    have := List.Nodup.length_le_of_subset h.sh.distinct s
    have := h.sh.size
    omega
  obtain ⟨x, a, n⟩ := e
  obtain ⟨i, j, ij, ci, cj, dif⟩ := (h.sh.ports x).mp a
  have b : x < 64 := ci ▸ col_lt p i
  have nonadj : ∀ y ∈ r, adjacent x y = false := by
    intro y hy
    cases ha : adjacent x y
    · rfl
    · exfalso
      obtain ⟨u, v, uv, cu, cv, dif2⟩ := (h.sh.ports y).mp (sub hy)
      have xy : x ≠ y := by intro eq; subst eq; rw [adjacent, Nat.xor_self] at ha; contradiction
      have ne_ju : j ≠ u := fun eq => xy (cj.symm.trans (eq ▸ cu))
      have ne_iv : i ≠ v := fun eq => xy (ci.symm.trans (eq ▸ cv))
      have ne_iu : i ≠ u := fun eq => xy (ci.symm.trans (eq ▸ cu))
      have ne_jv : j ≠ v := fun eq => xy (cj.symm.trans (eq ▸ cv))
      have a1 : wordAdj (p i).2 (p u).2 := (adj_pack _ _).mp (by rw [ci, cu]; exact ha)
      have a2 : wordAdj (p j).2 (p v).2 := (adj_pack _ _).mp (by rw [cj, cv]; exact ha)
      have a3 : wordAdj (p i).2 (p v).2 := (adj_pack _ _).mp (by rw [ci, cv]; exact ha)
      have a4 : wordAdj (p j).2 (p u).2 := (adj_pack _ _).mp (by rw [cj, cu]; exact ha)
      cases hsi : (p i).1 <;> cases hsj : (p j).1 <;> cases hsu : (p u).1 <;> cases hsv : (p v).1 <;>
        simp_all only [ne_eq, not_true_eq_false]
      · have h1 := (h.ord.2 i u).mp (Or.inl ⟨hsi.trans hsu.symm, a1⟩)
        have h2 := (h.ord.2 j v).mp (Or.inl ⟨hsj.trans hsv.symm, a2⟩)
        have : j.val ≠ u.val := fun eq => ne_ju (Fin.ext eq)
        have : i.val ≠ v.val := fun eq => ne_iv (Fin.ext eq)
        omega
      · have h1 := (h.ord.2 i v).mp (Or.inl ⟨hsi.trans hsv.symm, a3⟩)
        have h2 := (h.ord.2 j u).mp (Or.inl ⟨hsj.trans hsu.symm, a4⟩)
        have : j.val ≠ v.val := fun eq => ne_jv (Fin.ext eq)
        have : i.val ≠ u.val := fun eq => ne_iu (Fin.ext eq)
        omega
      · have h1 := (h.ord.2 i v).mp (Or.inl ⟨hsi.trans hsv.symm, a3⟩)
        have h2 := (h.ord.2 j u).mp (Or.inl ⟨hsj.trans hsu.symm, a4⟩)
        have : j.val ≠ v.val := fun eq => ne_jv (Fin.ext eq)
        have : i.val ≠ u.val := fun eq => ne_iu (Fin.ext eq)
        omega
      · have h1 := (h.ord.2 i u).mp (Or.inl ⟨hsi.trans hsu.symm, a1⟩)
        have h2 := (h.ord.2 j v).mp (Or.inl ⟨hsj.trans hsv.symm, a2⟩)
        have : j.val ≠ u.val := fun eq => ne_ju (Fin.ext eq)
        have : i.val ≠ v.val := fun eq => ne_iv (Fin.ext eq)
        omega
  have mem := ok ⟨x, b⟩ n nonadj
  exact anyOk (g:=fun z => pos (D z)) mem (posOk ((delta _ b).mpr a))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem exactLast {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,61] ⊆ d) :
    Valid (total t p d) 327348358621798456176118368166752462141199533277826658565047646125976650087014810978513236007925592806168517269867347246905640619724200640836895089955139841781402816698768649109089371258914649606337872265216 := by
  have a := lastC h sub rfl [3, 5, 6, 7, 9, 10, 11, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 51, 54, 55, 58, 59, 62] (by decide +kernel)
  have eq : lits (fun x => pos (D x)) [3, 5, 6, 7, 9, 10, 11, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 51, 54, 55, 58, 59, 62] = 327348358621798456176118368166752462141199533277826658565047646125976650087014810978513236007925592806168517269867347246905640619724200640836895089955139841781402816698768649109089371258914649606337872265216 := by decide +kernel
  rw [eq] at a
  exact a
end Q7.FiveReach
"""

F61_HEADER = f61_base + exact_last_block
print(f"Built self-contained F61_HEADER: {len(F61_HEADER.encode())} bytes")

# 2. Build exact proof-term table for all 48,613 CNF clauses of F61 (adapted from link61.py with Wedge.Glued.)
root_ports = [0, 12, 48, 61]
PROOFS = []
def add(s): PROOFS.append('(' + s + ')')
dec = ' (by decide)'
hv = 'h hv1 hv2'
for x in root_ports:
    for s in [0, 1]: add(f'portPin h {x} {s} (sub (by decide))' + dec)
for i in range(128):
    a = i + 1; ns = [(i ^ (1 << j)) + 1 for j in range(7)]
    for t in it.combinations(ns, 3): add(f'up {hv} {a} {list(t)}' + dec)
    for j in ns: add(f'low {hv} {a} {[u for u in ns if u != j]}' + dec)
    for j, l in it.combinations(range(7), 2):
        if i & ((1 << j) | (1 << l)) == 0:
            add(f'cycle {hv} {[a, ns[j], ns[l], 1 + (i ^ (1 << j) ^ (1 << l))]}' + dec)
    for j in range(6):
        y = 257 + 12 * (i // 64) + 2 * j + ((i >> j) & 1)
        add(f'bitC {hv} {i % 64} {i // 64} {j}' + dec)
        if y % 2: add(f'conC {hv} {(y - 257) // 2}' + dec)
possible = [x for x in range(64) if x not in root_ports and all((x ^ r).bit_count() != 1 for r in root_ports)]
add('exactLast h sub')
for x in possible:
    for s in [0, 1]: add(f'dblC h {x} {s}' + dec)
for x, y in it.combinations([x for x in range(64) if x not in root_ports], 2):
    add(f'uniqueC h sub rfl (by decide) {x} {y}' + dec)
def mul(x): return sum((x ^ r).bit_count() == 1 for r in root_ports[:3])
def reg(x): return [0] if mul(x) == 0 else [0, 1]
R = [x for x in range(64) if x.bit_count() % 2 and mul(x) != 1]
for x, y in it.combinations(R, 2):
    for u in reg(x):
        for v in reg(y): add(f'jointC h {x} {u} {y} {v}' + dec)
for x in R:
    for y in range(128):
        if (y % 64).bit_count() % 2:
            for u in reg(x): add(f'endpointC h {x} {u} {y % 64} {y // 64}' + dec)
ct = 'ct0'
g = ''
for x in range(64):
    add(f'missingC h {x}' + dec)
    for j in range(1, 19):
        add(f'{g}stayC {ct} {x} {j}' + dec * 2)
        add((f'{g}incC {ct} {x} {j}' if j > 1 else f'{g}firstC {ct} {x}') + dec)
add(f'{g}capC h.sh {ct}')
for i in range(128):
    for x, z in it.combinations([1 + (i ^ (1 << j)) for j in range(7)], 2):
        for s in ['false', 'true']: add(f'{g}phaseTotal h.ord t d {x} {i + 1} {z} (by decide) {s}')
for mod in (3, 5):
    lb = 'l3' if mod == 3 else 'l5'
    for x in range(1, 129):
        add(f'{g}chooseC (x:={x}) _ _ {lb}' + dec * 2)
        nn = [1 + ((x - 1) ^ (1 << j)) for j in range(7)]
        for y in nn:
            if x < y:
                for i, j in it.product(range(mod), repeat=2):
                    if (i - j) % mod not in [1, mod - 1]:
                        add(f'adjacentC (x:={x}) (y:={y}) (i:={i}) (j:={j}) _ _ {lb} h.ord (by unfold touches; decide)' + dec * 2 + ' (by unfold consecutive; decide)')
        for y, z in it.combinations(nn, 2):
            for i in range(mod):
                add(f'{g}differentC (x:={y}) (y:={x}) (z:={z}) (i:={i}) _ _ {lb} h.ord' + dec * 3)
assert len(PROOFS) == len(C), f"{len(PROOFS)} != {len(C)}"
print(f"Verified F61 proof table: {len(PROOFS)} clauses")

def hyp_body(path):
    base = """  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0, 12, 48, 61] : List Nat), ∃ i j, s i ≠ s j ∧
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

# 3. Emit ALL internal reductions of H1 (Puerto 61)
t0 = time.time()
splits = {}
leaf_paths = {}
for ln in (WORK / 'f61_plan.txt').read_text().splitlines():
    parts = ln.split()
    if parts[0] == 'SPLIT':
        splits[parts[1]] = int(parts[2])
    elif parts[0] == 'LEAF':
        nid = parts[1]
        leaf_paths[nid] = [tuple(map(int, tok.split('='))) for tok in parts[4:]]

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
    assert len(h1_body) <= 2000 and len(h2_body) <= 2000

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

int_recs = emit_internal("H1", [])
print(f"Emitted {len(int_recs)} F61 internal reductions in {time.time()-t0:.2f}s (max bytes={max(r[1] for r in int_recs)}, max hyp={max(r[2] for r in int_recs)})")

# 4. Emit + replay-verify ALL 1,591 F61 terminal leaves in parallel!
EVEN5462 = (1 << 5462) // 3
# sizeof(SNode) in C: 6 uint32 (24B) + uint16 len (2B) + 6B pad + uint64 hash (8B) = 40 bytes!
SNODE_FMT = '<IIIIIIH6xQ'
SNODE_SZ = struct.calcsize(SNODE_FMT)
assert SNODE_SZ == 40

def encode_readbits_list(bits):
    assert len(bits) <= 40, f"too many bits in root clause: {len(bits)}"
    return sum(b << (13 * k) for k, b in enumerate(bits))

def build_store_and_slots(root_list):
    def rec_slots(xs, i=0, k=1):
        if len(xs) == 1: return {xs[0][0]: i}
        j = len(xs) // 2
        return rec_slots(xs[:j], i, k * 2) | rec_slots(xs[j:], i + k, k * 2)
    def rec_store(xs):
        if len(xs) == 1: return f"(leaf {encode_readbits_list(xs[0][2])})"
        j = len(xs) // 2
        return f"(.fork {rec_store(xs[:j])} {rec_store(xs[j:])})"
    def rec_expr(ys):
        if len(ys) == 1: return PROOFS[ys[0][1] - 1]
        m = len(ys) // 2
        return f"⟨{rec_expr(ys[:m])}, {rec_expr(ys[m:])}⟩"
    return rec_slots(root_list), rec_store(root_list), rec_expr(root_list)

def process_leaf(item):
    nid, path, n_nodes, sink, raw_nodes, raw_lits = item
    all_lits = struct.unpack(f'<{len(raw_lits)//2}H', raw_lits) if raw_lits else ()
    roots = []
    steps = []
    masks = [0] * n_nodes
    for idx in range(n_nodes):
        is_r, oid, a, b, k, off, ln, _ = struct.unpack_from(SNODE_FMT, raw_nodes, idx * SNODE_SZ)
        bits = all_lits[off : off + ln]
        m = 0
        for bt in bits:
            m |= (1 << bt)
        masks[idx] = m
        if is_r:
            roots.append((idx, oid, bits, m))
        else:
            steps.append((idx, a, b, k, m))

    assert len(roots) >= 1
    sl, s0_expr, link_expr = build_store_and_slots(roots)
    nextslot = 1 << (len(roots) - 1).bit_length() if len(roots) > 1 else 1
    assert nextslot + len(steps) <= 32768, f"slot overflow: {nextslot} + {len(steps)}"

    store = {sl[idx]: m for idx, _, _, m in roots}
    step_triples = []
    for j, (idx, a, b, k, m) in enumerate(steps):
        sa = sl[a]; sb = sl[b]
        ma = store[sa]; mb = store[sb]
        piv_mask = (ma & (mb >> 1)) & EVEN5462
        assert piv_mask != 0
        piv = (piv_mask.bit_length() - 1) // 2
        assert piv == k, f"pivot mismatch in {nid}: got {piv}, exp {k}"
        res_m = (ma ^ (1 << (2 * k))) | (mb ^ (1 << (2 * k + 1)))
        assert res_m == m
        slot_i = nextslot + j
        store[slot_i] = res_m
        sl[idx] = slot_i
        step_triples.append((slot_i, sa, sb))

    code = 0
    for slot_i, sa, sb in reversed(step_triples):
        if sa == slot_i - 1:
            code = 4 * sb + (code << 17)
        elif sb == slot_i - 1:
            code = 1 + 4 * sa + (code << 17)
        else:
            code = 2 + 4 * (sa + 32768 * sb) + (code << 32)

    # Independent unpack verification
    c_tmp = code
    for slot_i, sa, sb in step_triples:
        tag = c_tmp & 3
        if tag == 0:
            w = (slot_i - 1) + 32768 * ((c_tmp >> 2) & 32767); c_tmp >>= 17
        elif tag == 1:
            w = ((c_tmp >> 2) & 32767) + 32768 * (slot_i - 1); c_tmp >>= 17
        else:
            w = (c_tmp >> 2) & 1073741823; c_tmp >>= 32
        assert (w & 32767) == sa and ((w >> 15) & 32767) == sb

    last_slot = sl[sink]
    final_mask = store[last_slot]
    path_map = {var: (idx_p, val) for idx_p, (var, val) in enumerate(path)}
    final_bits = []
    t = final_mask
    while t:
        v = t & -t; t -= v
        bit = v.bit_length() - 1
        var = bit // 2; is_neg = (bit % 2 == 1)
        idx_p, val = path_map[var]
        assert (is_neg and val == 1) or ((not is_neg) and val == 0)
        final_bits.append((bit, var, val, idx_p))

    full_target = f"{BASE_STEM}.{nid}"
    parent_stem, h_idx = full_target.rsplit('.H', 1)
    parent_ns = parent_stem.replace('.', '_')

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
            if val == 1:
                bp_lines.append(f"""  have b{var} : total t p u {var} = true := by
    rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
    change assign p (slot {col} {lay}) = true
    rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := j{idx_p}
    exact ⟨i, (coord (q i) {col} (by decide)).mpr hq, by unfold Q7.FiveReach.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩""")
            else:
                bp_lines.append(f"""  have b{var} : total t p u {var} = false := by
    rw [Bool.eq_false_iff, beforeF (p:=p) (d:=u) (t:=t) (by decide)]
    change ¬(assign p (slot {col} {lay}) = true)
    rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
    rintro ⟨i, hq, hl⟩
    apply j{idx_p}
    exact ⟨i, (coord (q i) {col} (by decide)).mp hq, by unfold Q7.FiveReach.layer at hl; simp [p] at hl; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩""")
        b_proofs = "\n".join(bp_lines) + "\n"
        b_args = " " + " ".join(f"b{var}" for _, var, _, _ in final_bits)

    j_intro = (" " + " ".join(f"j{k}" for k in range(len(path)))) if path else ""

    src = f"""import OMAReductions.R_{parent_ns}
import Mathlib

{F61_HEADER}

namespace F61Leaf
open Wedge Wedge.Glued CertFive Q7.FiveReach Replay

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def s0 : Replay.Store := {s0_expr}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {{p : Wedge.Path}} {{d t}} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) : Replay.Claims (total t p d) s0 :=
  let hv1 := total t
  let hv2 := fun {{_ _}} b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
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

end F61Leaf

open Wedge Q7.FiveReach CertFive F61Leaf

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_{parent_ns}.H{h_idx} := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has{j_intro}
  let p : Wedge.Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq), adj⟩
  obtain ⟨t, u, h⟩ := projection p g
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
  have ne : s 0 ≠ s 51 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [i, j]
  have incl : ([0, 12, 48, 61] : List Nat) ⊆ u := by
    intro x hx
    have lt : x < 64 := by simp at hx; omega
    exact Carries.port (has x hx) lt h
  have hp : Physical u t p := ⟨g, h, ne, fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 61] by decide) hx))⟩
  have result := F61Leaf.last (total t p u) (F61Leaf.link (t:=t) (p:=p) (d:=u) hp incl)
{b_proofs}  exact F61Leaf.block (total t p u) result{b_args}
"""
    out_bytes = src.encode()
    assert len(out_bytes) <= 524288, f"LEAF STILL OVER 512K: {nid} = {len(out_bytes)}"
    for w in ["sorry", "admit", "axiom ", "Higher.", "Orbit001247"]:
        assert w not in src, (w, nid)
    out_file = PRF_DIR / f"{full_target}.lean"
    out_file.write_bytes(out_bytes)
    return (out_file.name, len(out_bytes), len(roots), len(steps), len(final_bits))

t1 = time.time()
leaf_recs = []
with open(WORK / 'f61_leaves.bin', 'rb') as fp, Pool(8) as pool:
    batch = []
    while True:
        hdr = fp.read(4)
        if not hdr: break
        id_len = struct.unpack('<I', hdr)[0]
        nid = fp.read(id_len).decode()
        dp = struct.unpack('<I', fp.read(4))[0]
        path = [struct.unpack('<ii', fp.read(8)) for _ in range(dp)]
        n_nodes, sink, lit_len = struct.unpack('<III', fp.read(12))
        raw_nodes = fp.read(n_nodes * SNODE_SZ)
        raw_lits = fp.read(lit_len * 2)
        batch.append((nid, path, n_nodes, sink, raw_nodes, raw_lits))
        if len(batch) == 32:
            leaf_recs.extend(pool.map(process_leaf, batch))
            batch = []
            if len(leaf_recs) % 256 == 0:
                print(f"  F61 emitted & verified {len(leaf_recs)} leaves (max bytes={max(r[1] for r in leaf_recs)})", flush=True)
    if batch:
        leaf_recs.extend(pool.map(process_leaf, batch))

print(f"DONE F61! {len(int_recs)} internal + {len(leaf_recs)} leaves = {len(int_recs)+len(leaf_recs)} files in {time.time()-t1:.2f}s")
print(f"  Internal: max_bytes={max(r[1] for r in int_recs)}, max_hyp={max(r[2] for r in int_recs)}")
print(f"  Leaves:   max_bytes={max(r[1] for r in leaf_recs)} (limit 524288), max_roots={max(r[2] for r in leaf_recs)}, max_steps={max(r[3] for r in leaf_recs)}, max_final_bits={max(r[4] for r in leaf_recs)}")
