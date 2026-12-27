#!/usr/bin/env python3
import hashlib, json, os, re, shutil, subprocess, sys, time
from pathlib import Path

WORK = Path("/workspace/snake-in-the-box-q7/reflective_replay_work")
OUT_DIR = WORK / "deliverable_21433121"
OUT_DIR.mkdir(parents=True, exist_ok=True)
REPO_Q7 = Path("/workspace/snake-in-the-box-q7/git_delivery_branch/checkpoints/q7-terminal")
REL_FILE = "proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.lean"
ORIG_PATH = REPO_Q7 / REL_FILE

sys.path.insert(0, "/workspace/snake-in-the-box-q7/c7_delivery_work")
from generate_c7_splits import read_bits, combine

txt = ORIG_PATH.read_text()
lines = txt.splitlines(keepends=True)

# Find boundaries in original file
idx_reuse = next(i for i, l in enumerate(lines) if l.startswith("namespace Q7.VReach.Reuse27"))
idx_link = next(i for i, l in enumerate(lines) if l.startswith("theorem link "))
# Find first line after theorem link (which is def a0 or set_option before a0)
idx_after_link = idx_link + 1
while idx_after_link < len(lines) and not lines[idx_after_link].startswith("def a0"):
    idx_after_link += 1
idx_end_reuse = next(i for i, l in enumerate(lines) if l.startswith("end Q7.VReach.Reuse27"))

# Parse s0 and ok0..ok9
m_s0 = re.search(r'def s0 : Store := (.*)', txt)
s0_expr = m_s0.group(1)

def parse_store_tree(expr):
    toks = re.findall(r'\(|\)|\.fork|\.tip|leaf|\d+', expr)
    pos = [0]
    def parse():
        t = toks[pos[0]]
        if t == '(':
            pos[0] += 1; res = parse(); assert toks[pos[0]] == ')'; pos[0] += 1; return res
        elif t == '.fork':
            pos[0] += 1; return ('fork', parse(), parse())
        elif t == 'leaf' or t == '.tip':
            pos[0] += 1; v = int(toks[pos[0]]); pos[0] += 1
            return ('tip', read_bits(7128, v) if t == 'leaf' else v)
        else:
            raise ValueError(t)
    tree = parse()
    max_idx = [0]
    def walk(node, idx, bit):
        if node[0] == 'tip':
            if idx > max_idx[0]: max_idx[0] = idx
        else:
            walk(node[1], idx, bit * 2)
            walk(node[2], idx + bit, bit * 2)
    walk(tree, 0, 1)
    return tree, max_idx[0]

def get_tree(tree, i):
    while tree[0] == 'fork':
        tree = tree[1] if (i % 2 == 0) else tree[2]
        i //= 2
    return tree[1]

tree, max_root_idx = parse_store_tree(s0_expr)
oks = re.findall(r'theorem ok(\d+) : fits \(run (\d+) s\d+ (\d+) \(Replay\.Compact\.unpack \d+ \d+ (\d+)\)\)', txt)
m_last = re.search(r'theorem last .* : Sat f (\d+)', txt)
target_val = int(m_last.group(1))

even_mask = ((1 << 7132) - 1) // 3
def res_py(x, y):
    m = (x & (y >> 1)) & even_mask
    if m != 0:
        p = m ^ (m & (m - 1))
        return (x ^ p) | (y ^ (p * 2))
    m2 = ((x >> 1) & y) & even_mask
    if m2 != 0:
        p = m2 ^ (m2 & (m2 - 1))
        return (y ^ p) | (x ^ (p * 2))
    return x | y

vals = {}
def get_v(i): return vals[i] if i in vals else get_tree(tree, i)

dag = []
for ok_idx, n_s, idx_s, code_s in oks:
    n = int(n_s); idx = int(idx_s); c = int(code_s)
    for k in range(n):
        i = idx + k; tag = c % 4
        if tag == 0: a, b = i - 1, (c // 4) % 32768; c //= 131072
        elif tag == 1: a, b = (c // 4) % 32768, i - 1; c //= 131072
        else: w = (c // 4) % 1073741824; a, b = w % 32768, w // 32768; c //= 4294967296
        va, vb = get_v(a), get_v(b)
        vc = combine(va, vb)
        assert vc == res_py(va, vb)
        vals[i] = vc
        dag.append((i, a, b, vc))

goal_id = next(nid for nid, a, b, vc in reversed(dag) if vc == target_val)
dag_map = {nid: (a, b, vc) for nid, a, b, vc in dag}
live = set()
stack = [goal_id]
while stack:
    u = stack.pop()
    if u in live or u not in dag_map: continue
    live.add(u)
    a, b, _ = dag_map[u]
    stack.append(a); stack.append(b)
live_dag = [(nid, a, b, vc) for nid, a, b, vc in dag if nid in live]

use_cnt = {}; last_use = {}
for step_i, (nid, a, b, _) in enumerate(live_dag):
    use_cnt[a] = use_cnt.get(a, 0) + 1
    use_cnt[b] = use_cnt.get(b, 0) + 1
    last_use[a] = step_i; last_use[b] = step_i

# Keep every root at its EXACT index in fromStore2 s0!
roots = {x for _, a, b, _ in live_dag for x in (a, b) if x not in dag_map}
id_to_slot = {r: r for r in roots}
# Unused indices in 0..max_root_idx can also be reused immediately!
free_s = [i for i in range(max_root_idx + 1) if i not in roots]
nxt = max_root_idx + 1
max_sl = nxt
toks = []
cur_acc_id = -1
puts_count = 0

# Also simulate Store4 bit-for-bit in Python to guarantee 100% match!
sim_store = {r: get_tree(tree, r) for r in roots}
sim_acc = get_tree(tree, 0)

for step_i, (nid, a, b, vc) in enumerate(live_dag):
    if a == cur_acc_id:
        sb = id_to_slot[b]
        toks.append((sb << 2) | 2)
        sim_acc = res_py(sim_acc, sim_store[sb])
    elif b == cur_acc_id:
        sa = id_to_slot[a]
        toks.append((sa << 2) | 2)
        sim_acc = res_py(sim_acc, sim_store[sa])
    else:
        sa, sb = id_to_slot[a], id_to_slot[b]
        toks.append((sa << 2) | 1)
        toks.append((sb << 2) | 2)
        sim_acc = res_py(sim_store[sa], sim_store[sb])
    assert sim_acc == vc, f"Sim mismatch at {step_i}"
    cur_acc_id = nid
    for x in set([a, b]):
        if last_use.get(x, -1) == step_i and x in id_to_slot:
            free_s.append(id_to_slot.pop(x))
    need_put = False
    if nid != goal_id:
        if use_cnt.get(nid, 0) > 1:
            need_put = True
        elif step_i + 1 < len(live_dag):
            na, nb = live_dag[step_i + 1][1], live_dag[step_i + 1][2]
            if na != nid and nb != nid:
                need_put = True
    if need_put:
        dst = free_s.pop() if free_s else nxt
        if dst == nxt: nxt += 1
        if nxt > max_sl: max_sl = nxt
        id_to_slot[nid] = dst
        sim_store[dst] = sim_acc
        toks.append((dst << 2) | 3)
        puts_count += 1

assert sim_acc == target_val, "Final sim_acc != target_val!"
depth = 6 if max_sl <= 4096 else 7

# Encode Prog with 1-char local aliases w and q
words = []
for i in range(0, len(toks), 4):
    w = 0
    for j in range(4):
        if i + j < len(toks): w |= (toks[i + j] << (15 * j))
    words.append(w)
while len(words) % 4 != 0: words.append(0)
leaves = [f"(w 0x{words[i]:x} 0x{words[i+1]:x} 0x{words[i+2]:x} 0x{words[i+3]:x})" for i in range(0, len(words), 4)]
def mk_tree(arr):
    if len(arr) == 1: return arr[0]
    mid = len(arr) // 2
    return f"(q {mk_tree(arr[:mid])} {mk_tree(arr[mid:])})"
prog_expr = mk_tree(leaves)

# Build ReplayFast block with fromStore2 bridge directly to Replay.Store and Replay.Sat!
replay_fast_block = """
namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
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

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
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
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast
"""

new_tail_reuse = f"""
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := {prog_expr}
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok_fast : (ReplayFast.runProg {depth} (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = {target_val} := by
  rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f {target_val} :=
  ReplayFast.finish_target {depth} 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok_fast
"""

new_content = (
    "".join(lines[:idx_reuse])
    + replay_fast_block
    + "".join(lines[idx_reuse:idx_after_link])
    + new_tail_reuse
    + "".join(lines[idx_end_reuse:])
)

out_file = OUT_DIR / Path(REL_FILE).name
out_file.write_text(new_content)
sz = out_file.stat().st_size
sha = hashlib.sha256(out_file.read_bytes()).hexdigest()
print(f"Generated: {out_file}")
print(f"  orig_size={ORIG_PATH.stat().st_size} B ({ORIG_PATH.stat().st_size/1024:.1f} KiB)")
print(f"  new_size ={sz} B ({sz/1024:.1f} KiB, <= 512 KiB: {sz <= 524288})")
print(f"  sha256   ={sha}")
print(f"  steps={len(live_dag)} puts={puts_count} max_slots={max_sl} depth={depth} tokens={len(toks)} words={len(words)}")
