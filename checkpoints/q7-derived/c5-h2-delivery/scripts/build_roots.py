import hashlib, re
from pathlib import Path

r1_path = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_work/delivery/c5_h2_h1/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.lean")
r2_path = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_work/delivery/reuse5_h2/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.lean")

bak_dir = Path("/workspace/snake-in-the-box-q7/c5_h2_h1_work/orig_roots_bak")
bak_dir.mkdir(exist_ok=True)
if not (bak_dir / "R1.lean").exists():
    (bak_dir / "R1.lean").write_bytes(r1_path.read_bytes())
if not (bak_dir / "R2.lean").exists():
    (bak_dir / "R2.lean").write_bytes(r2_path.read_bytes())

orig_r1 = (bak_dir / "R1.lean").read_text()
orig_r2 = (bak_dir / "R2.lean").read_text()

def pop(x): return x.bit_count()
for a, b, c, m in [(0, 12, 20, 4), (0, 48, 36, 32), (0, 12, 24, 8)]:
    assert len({a, b, c}) == 3
    for u in (a, b, c):
        assert pop(u ^ m) == 1, f"{u} not adj {m}"
    for u, v in [(a, b), (a, c), (b, c)]:
        assert pop(u ^ v) == 2

marker_banned = """def Banned (_ : Nat) (ps : List Nat) : Prop :=
  ∀ (q : Fin 52 → Word 6),
    Good (fun i => (s i, q i)) →
    (∀ x ∈ ps, x < 64 ∧ Carries s q x) → False"""
assert marker_banned in orig_r1

new_banned = """def NearWord (u v : Word 6) : Prop := u ≠ v ∧ ∃ x : Word 6, wordAdj u x ∧ wordAdj v x
def Tri (p : Path) : Prop :=
  ∃ u v w : Word 6, Port p u ∧ Port p v ∧ Port p w ∧ NearWord u v ∧ NearWord u w ∧ NearWord v w

def Banned (_ : Nat) (ps : List Nat) : Prop :=
  ∀ (q : Fin 52 → Word 6),
    Good (fun i => (s i, q i)) →
    ¬Tri (fun i => (s i, q i)) →
    (∀ x ∈ ps, x < 64 ∧ Carries s q x) → False"""

r1 = orig_r1.replace(marker_banned, new_banned, 1)

marker_transfer = """  apply hban q' good'
  intro y hy"""
assert marker_transfer in r1

new_transfer = """  have nt' : ¬Tri (fun i => (s i, q' i)) := by
    intro ⟨u, v, w, pu, pv, pw, huv, huw, hvw⟩
    have surjW : Function.Surjective (moveWord g.q g.c) := by
      intro z
      refine ⟨fun j => (let ⟨i, _⟩ := g.surj j; bits g.c i != z i), ?_⟩
      funext i
      unfold moveWord
      have hsub : (g.surj (g.q i)).choose = i := g.inj (g.surj (g.q i)).choose_spec
      simp only [hsub]
      cases bits g.c i <;> cases z i <;> rfl
    have liftP : ∀ z, Port (fun i => (s i, q' i)) (moveWord g.q g.c z) → Port (fun i => (s i, q i)) z := by
      rintro z ⟨i, j, hne, hi, hj⟩
      exact ⟨i, j, hne, moveWord_inj g hi, moveWord_inj g hj⟩
    have liftN : ∀ a b, NearWord (moveWord g.q g.c a) (moveWord g.q g.c b) → NearWord a b := by
      rintro a b ⟨hne, x, hax, hbx⟩
      obtain ⟨y, rfl⟩ := surjW x
      exact ⟨fun e => hne (congrArg (moveWord g.q g.c) e), y, (moveWord_adj g).mp hax, (moveWord_adj g).mp hbx⟩
    obtain ⟨a, rfl⟩ := surjW u
    obtain ⟨b, rfl⟩ := surjW v
    obtain ⟨c, rfl⟩ := surjW w
    exact nt ⟨a, b, c, liftP a pu, liftP b pv, liftP c pw, liftN a b huv, liftN a c huw, liftN b c hvw⟩
  apply hban q' good' nt'
  intro y hy"""

r1 = r1.replace("  intro q good has\n  let q' : Fin 52 → Word 6 := fun i => moveWord g.q g.c (q i)",
                "  intro q good nt has\n  let q' : Fin 52 → Word 6 := fun i => moveWord g.q g.c (q i)", 1)
r1 = r1.replace(marker_transfer, new_transfer, 1)

r1 = r1.replace("theorem capacity {ps t : List Nat} (sub : t ⊆ ps) (b : Bool)\n    (col : ∀ x ∈ t, odd6 x = b) (big : 2 * t.length + 9 < cube.countP (near t)) :\n    Banned (s := s) 5 ps := by\n  intro q good has",
                "theorem capacity {ps t : List Nat} (sub : t ⊆ ps) (b : Bool)\n    (col : ∀ x ∈ t, odd6 x = b) (big : 2 * t.length + 9 < cube.countP (near t)) :\n    Banned (s := s) 5 ps := by\n  intro q good _ has", 1)

r1 = r1.replace("theorem pickExtra {ps : List Nat} (hlen : ps.length = 4)\n    (step : ∀ x ∈ nextSlots ps, x ∉ ([] : List Nat) → Banned (s := s) 5 (ps ++ [x])) :\n    Banned (s := s) 5 ps := by\n  intro q good has",
                "theorem pickExtra {ps : List Nat} (hlen : ps.length = 4)\n    (step : ∀ x ∈ nextSlots ps, x ∉ ([] : List Nat) → Banned (s := s) 5 (ps ++ [x])) :\n    Banned (s := s) 5 ps := by\n  intro q good nt has", 1)

r1 = r1.replace("  exact step x memNext (by simp) q good (fun y hy => by",
                "  exact step x memNext (by simp) q good nt (fun y hy => by", 1)

no_tri_lemma = """
theorem noTri {ps : List Nat} (a b c m : Nat)
    (ha : a ∈ ps) (hb : b ∈ ps) (hc : c ∈ ps)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (alt : a < 64) (blt : b < 64) (clt : c < 64) (mlt : m < 64)
    (am : adjacent a m = true) (bm : adjacent b m = true) (cm : adjacent c m = true) :
    Banned (s := s) 5 ps := by
  intro q _ nt has
  have packBits (n : Nat) (hn : n < 64) : pack (bits n) = n := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 6
    · simpa [bits] using pack_bit (bits n) ⟨k, hk⟩
    · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (pack_lt (bits n)) (Nat.pow_le_pow_right (by decide) (by omega)))
      have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h1, h2]
  have neW (x y : Nat) (hx : x < 64) (hy : y < 64) (hxy : x ≠ y) : bits x ≠ bits y := by
    intro e; apply hxy; rw [← packBits x hx, ← packBits y hy, e]
  have adjW (x : Nat) (hx : x < 64) (hxm : adjacent x m = true) : wordAdj (bits x) (bits m) :=
    (adj_pack (bits x) (bits m)).mp (by rw [packBits x hx, packBits m mlt]; exact hxm)
  exact nt ⟨bits a, bits b, bits c, (has a ha).2, (has b hb).2, (has c hc).2,
    ⟨neW a b alt blt hab, bits m, adjW a alt am, adjW b blt bm⟩,
    ⟨neW a c alt clt hac, bits m, adjW a alt am, adjW c clt cm⟩,
    ⟨neW b c blt clt hbc, bits m, adjW b blt bm, adjW c clt cm⟩⟩

"""

r1 = r1.replace("theorem cover1231 ", no_tri_lemma + "theorem cover1231 ", 1)

ns_start = r1.index("namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1")

hyps_block = """def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0, 12, 48, 61] : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → False

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0, 12, 31, 47, 48] : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → False

def H3 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  ∀ y ∈ ([21, 31] : List Nat),
  (∀ n ∈ ([0, 12, 48, 60, y] : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → False

def H4 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  ∀ p ∈ ([(31,7),(31,19),(31,21),(31,35),(31,37),(31,55),(21,7),(21,11),(21,22),(21,25),(21,26),(21,41),(21,42),(7,11),(7,19)] : List (Nat × Nat)),
  (∀ n ∈ ([0, 12, 48, p.1, p.2] : List Nat), ∃ i j, s i ≠ s j ∧
    q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → False
"""

r1_proof_body = """  intro h61 hzh5 hsq hrem s q inj adj a b c d e f sum b2 c2 d2 e2 shape _ _ _ nt _ p0 p12 p48 n hn pn
  have good : Good (fun i => (s i, q i)) :=
    ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq), adj⟩
  have ntri : ¬Tri (fun i => (s i, q i)) := nt
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc, jumpsRun, stepRun, lastRun]
    decide
  have b61 : Banned (s := s) 5 [0, 12, 48, 61] := fun q' g' _ has' =>
    h61 s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape
      (fun x hx => (has' x hx).2)
  have bzh5 : Banned (s := s) 5 [0, 12, 31, 47, 48] := fun q' g' _ has' =>
    hzh5 s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape
      (fun x hx => (has' x hx).2)
  have d31 : Done (s := s) [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (31, 7) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (31, 19) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact noTri 0 12 20 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (31, 21) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (31, 35) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact noTri 0 48 36 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (31, 37) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (31, 55) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hsq s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape 31 (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
  have d21 : Done (s := s) [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (21, 7) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (21, 11) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (21, 22) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact noTri 0 12 24 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (21, 25) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (21, 26) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (21, 41) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (21, 42) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hsq s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape 21 (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
  have d7 : Done (s := s) [0, 12, 48, 7] [11, 19, 20] := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (7, 11) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
    · exact fun q' g' _ has' => hrem s q' (fun i j hs hq => g'.1 (Prod.ext hs hq)) g'.2 a b c d e f sum b2 c2 d2 e2 shape (7, 19) (by decide) (fun x hx => (has' x (by simp at hx ⊢; tauto)).2)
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

new_r1 = r1[:ns_start] + f"""namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1
open Wedge Wedge.Fifth

{hyps_block}
set_option maxHeartbeats 80000000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
{r1_proof_body}
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1
"""

r1_path.write_text(new_r1)

wf_start = new_r1.index("namespace Wedge.Fifth")
wf_end = new_r1.index("end Wedge.Fifth") + len("end Wedge.Fifth")
wedge_fifth = new_r1[wf_start:wf_end]

r2_ns_start = orig_r2.index("namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1")
r2_prefix = orig_r2[:r2_ns_start]

missing_defs = []
print("missing in r2_prefix:", missing_defs)

if not missing_defs:
    new_r2 = r2_prefix + "\n" + wedge_fifth + f"""

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
open Wedge Wedge.Fifth

{hyps_block}
set_option maxHeartbeats 80000000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h61 hzh5 hsq hrem
  have done : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
    refine (fun h61 hzh5 hsq hrem => ?_) h61 hzh5 hsq hrem
{chr(10).join("    " + ln for ln in r1_proof_body.splitlines())}
  intro s q inj adj a b c d e f sum b2 c2 d2 e2 shape port near triangle nt has p0 p12 p48 n hn pn
  by_cases sq : n = 60
  · subst n
    have normal := square5 s q inj adj a b c d e f sum b2 c2 d2 e2 shape nt p0 p12 p48 pn
    obtain ⟨q',r,g,nt',a0,a12,a48,hr,pr⟩ := Normal.donor normal
    refine done s q' (fun i j l m => g.1 (Prod.ext l m)) g.2
      a b c d e f sum b2 c2 d2 e2 shape nt' a0 a12 a48 r ?_ pr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
    rcases hr with rfl|rfl <;> simp
  · refine exclude5 s q inj adj a b c d e f sum b2 c2 d2 e2 shape nt p0 p12 p48 n ?_ pn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn ⊢
    omega

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
"""
    r2_path.write_text(new_r2)

for lbl, p in [("R1", r1_path), ("R2", r2_path)]:
    txt = p.read_text()
    hyps = re.findall(r"def H(\d+) : Prop :=\n(.*?)(?=\n\ndef H|\n\nset_option|\n\ntheorem )", txt, re.S)
    print(f"{lbl}: {len(txt.encode())} bytes, {len(hyps)} hyps, sha256={hashlib.sha256(txt.encode()).hexdigest()}")
    for num, body in hyps:
        print(f"  H{num}: {len(body)} chars")
    for bad in ["sorry", "admit", "axiom "]:
        assert bad not in txt, f"{bad} found in {lbl}"
