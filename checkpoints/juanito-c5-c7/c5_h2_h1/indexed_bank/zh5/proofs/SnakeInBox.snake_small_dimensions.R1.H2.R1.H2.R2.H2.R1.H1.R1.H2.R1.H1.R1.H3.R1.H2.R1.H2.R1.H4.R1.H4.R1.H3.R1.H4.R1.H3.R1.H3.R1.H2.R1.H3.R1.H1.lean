import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
end Replay

namespace ReplayFast

abbrev Sat := Replay.Sat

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

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))


inductive Idx4 where
  | tip : Nat → Idx4
  | node : Idx4 → Idx4 → Idx4 → Idx4 → Idx4

def build4 (b : Nat → Nat) : Idx4 → Store4
  | .tip i => .tip (b i)
  | .node a c d e => .node (build4 b a) (build4 b c) (build4 b d) (build4 b e)

def allLt (n : Nat) : Idx4 → Bool
  | .tip i => decide (i < n)
  | .node a c d e => allLt n a && allLt n c && allLt n d && allLt n e

theorem good4_build4 {f : Nat → Bool} {b : Nat → Nat} {n : Nat}
    (hb : ∀ i < n, Sat f (b i)) : ∀ t : Idx4, allLt n t = true → Good4 f (build4 b t)
  | .tip i, h => fun _ => hb i (of_decide_eq_true h)
  | .node a c d e, h => by
    simp only [allLt, Bool.and_eq_true] at h
    have ha := good4_build4 hb a h.1.1.1
    have hc := good4_build4 hb c h.1.1.2
    have hd := good4_build4 hb d h.1.2
    have he := good4_build4 hb e h.2
    intro j
    simp only [build4, get4]
    split
    · split
      · exact ha (j / 4)
      · exact hc (j / 4)
    · split
      · exact hd (j / 4)
      · exact he (j / 4)

def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i v

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

end ReplayFast

namespace ZH5BoolLeaf
open ReplayFast

def pg := ReplayFast.packedGroup
def q := ReplayFast.Prog.seq

def bankFn : Nat → Nat :=
  (fun j : Nat =>
    let page := j / 16
    let k := j % 16
    let pg : List Nat := (if page<83 then (if page<41 then (if page<20 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then [0x3,0x83,0x801804,0xc01804,0x1401804,0x2401804,0x4401804,0xc02004,0x1402004,0x2402004,0x4402004,0x40c4308c1302c0701404,0x8821884,0x8c21884,0x9421884,0xa421884] else [0xc421884,0x8c22084,0x9422084,0xa422084,0xc422084,0x60cc328c9322c8721484,0x21806,0x380a01804,0x580a01804,0x980a01804,0x1180a01804,0x580e01804,0x980e01804,0x1180e01804,0x981601804,0x1181601804]) else (if page<3 then [0x1182601804,0x105114250540d02406,0x2388a21884,0x2588a21884,0x2988a21884,0x3188a21884,0x2588e21884,0x2988e21884,0x3188e21884,0x2989621884,0x3189621884,0x318a621884,0x185314a52548d22486,0x22008,0x400a02004,0x600a02004] else (if page<4 then [0xa00a02004,0x1200a02004,0x601002004,0xa01002004,0x1201002004,0xa01802004,0x1201802004,0x1202802004,0x10711c2705c0f02408,0x2408a22084,0x2608a22084,0x2a08a22084,0x3208a22084,0x2609022084,0x2a09022084,0x3209022084] else [0x2a09822084,0x3209822084,0x320a822084,0x18731ca725c8f22488,0x2280a,0x681202808,0xa81202808,0x1281202808,0xa81a02808,0x1281a02808,0x1282a02808,0x681202806,0xa81202806,0x1281202806,0xa81a02806,0x1281a02806]))) else (if page<7 then (if page<6 then [0x1282a02806,0xa81a0480a,0x1281a0480a,0x1282a0480a,0x1282a0680a,0x1090a4190440a01c05,0x109124190440a01c05,0x109124290440a01c05,0x109124290640a01c05,0x109124290641102807,0x109124290641102805,0x2689222888,0x2a89222888,0x3289222888,0x2a89a22888,0x3289a22888] else [0x328aa22888,0x2689222886,0x2a89222886,0x3289222886,0x2a89a22886,0x3289a22886,0x328aa22886,0x2a89a2488a,0x3289a2488a,0x328aa2488a,0x328aa2688a,0x189324992448a21c85,0x2300c,0x700e03004,0x701003004,0xb01c03004]) else (if page<8 then [0x1301c03004,0x2708e23084,0x2709023084,0x2b09c23084,0x3309c23084,0x2380e,0x781203806,0xb81203806,0x1381203806,0xb81e0480e,0x1381e0480e,0x1382e0480e,0xb81e03806,0x1381e03806,0x1382e03806,0x1382e0780e] else (if page<9 then [0x10d0b41d0440e02c05,0x10d1341d0440e02c05,0x10d1342d0440e02c05,0x10d1342d074110380b,0x10d1342d0740e02c05,0x2789223886,0x2b89223886,0x3389223886,0x2b89e2488e,0x3389e2488e,0x338ae2488e,0x2b89e23886,0x3389e23886,0x338ae23886,0x338ae2788e,0x18d2b49d2448e22c85] else [0x18d3349d2448e22c85,0x18d334ad2448e22c85,0x18d334ad274912388b,0x18d334ad2748e22c85,0x24010,0x801204008,0xc01204008,0x1401204008,0xc02004810,0x1402004810,0x1403004810,0xc02004008,0x1402004008,0x1403004008,0x1403008010,0x10f0bc1f0441002c07])))) else (if page<15 then (if page<12 then (if page<11 then [0x10f13c1f0441002c07,0x10f13c2f0441002c07,0x10f13c2f07c110400b,0x10f13c2f07c1002c07,0x2809224088,0x2c09224088,0x3409224088,0x2c0a024890,0x340a024890,0x340b024890,0x2c0a024088,0x340a024088,0x340b024088,0x340b028090,0x18f2bc9f2449022c87,0x18f33c9f2449022c87] else [0x18f33caf2449022c87,0x18f33caf27c912408b,0x18f33caf27c9022c87,0x24812,0x48100380a,0xc8120400e,0x148120400e,0xc8120400a,0x148120400a,0x1483204810,0xc8120380a,0x148120380a,0x148320480a,0x1110c4210480f03409,0x111144210480f03409,0x111144310841203c0d]) else (if page<13 then [0x111144310841203c09,0x111144310841203409,0x248902388a,0x2c8922408e,0x348922408e,0x348922408a,0x2c8922388a,0x348922388a,0x1912c4a12488f23489,0x191344a12488f23489,0x191344b12849223c8d,0x191344b12849223c89,0x191344b12849223489,0x25014,0x701605004,0x701805004] else (if page<14 then [0xd01c05004,0x1501c05004,0x2709625084,0x2709825084,0x2d09c25084,0x3509c25084,0x25816,0x781a05806,0xd81e06816,0x1581e06816,0xd81a05806,0x1581a05806,0x1583606816,0xd81e05806,0x1581e05806,0x1583607816] else [0x1583605806,0x1150d41d0641604c05,0x1151541d0641604c05,0x115154350741905813,0x115154350641604c05,0x115154350741604c05,0x2789a25886,0x2d89e26896,0x3589e26896,0x2d89a25886,0x3589a25886,0x358b626896,0x2d89e25886,0x3589e25886,0x358b627896,0x358b625886]))) else (if page<17 then (if page<16 then [0x1952d49d2649624c85,0x1953549d2649624c85,0x195354b52749925893,0x195354b52649624c85,0x195354b52749624c85,0x26018,0x801a06008,0xe02006818,0x1602006818,0xe01a06008,0x1601a06008,0x1603806818,0xe02006008,0x1602006008,0x1603808018,0x1603806008] else [0x1170dc1f0641804c07,0x11715c1f0641804c07,0x11715c3707c1906013,0x11715c370641804c07,0x11715c3707c1804c07,0x2809a26088,0x2e0a026898,0x360a026898,0x2e09a26088,0x3609a26088,0x360b826898,0x2e0a026088,0x360a026088,0x360b828098,0x360b826088,0x1972dc9f2649824c87]) else (if page<18 then [0x19735c9f2649824c87,0x19735cb727c9926093,0x19735cb72649824c87,0x19735cb727c9824c87,0x2681a,0x68180580a,0xe81a06016,0x1681a06016,0xe81a0600a,0x1681a0600a,0x1683a06818,0xe81a0580a,0x1681a0580a,0x1683a0680a,0x1190e4210681705409,0x119164210681705409] else (if page<19 then [0x119164390841a05c15,0x119164390841a05c09,0x119164390841a05409,0x268982588a,0x2e89a26096,0x3689a26096,0x3689a2608a,0x2e89a2588a,0x3689a2588a,0x1992e4a12689725489,0x199364a12689725489,0x199364b92849a25c95,0x199364b92849a25c89,0x199364b92849a25489,0x1b,0x9b] else [0x200781c,0x1e07014,0x1e0700c,0x3c0781c,0x5c0781c,0x2007014,0x200700c,0x3c0801c,0x5c0801c,0x3c07014,0x5c07014,0x3c0700c,0x5c0700c,0x5c0f01c,0x46c5b0ec1f0741c04c0b,0xa02789c]))))) else (if page<30 then (if page<25 then (if page<22 then (if page<21 then [0x9e27094,0x9e2708c,0xbc2789c,0xdc2789c,0xa027094,0xa02708c,0xbc2809c,0xdc2809c,0xbc27094,0xdc27094,0xbc2708c,0xdc2708c,0xdc2f09c,0x66cdb2ec9f2749c24c8b,0x2781e,0x781c0580e] else [0xf81e07016,0x1781e07016,0xf81e0700e,0x1781e0700e,0x1783e0781c,0x11d1743d0841e0540d,0x2789c2588e,0x2f89e27096,0x3789e27096,0x2f89e2708e,0x3789e2708e,0x378be2789c,0x19d374bd2849e2548d,0x28020,0x801c06010,0x1002007018]) else (if page<23 then [0x1802007018,0x1002007010,0x1802007010,0x180400801c,0x11f17c3f0842005c0f,0x2809c26090,0x300a027098,0x380a027098,0x300a027090,0x380a027090,0x380c02809c,0x19f37cbf284a025c8f,0x28822,0x1884208820,0x188420881e,0x188420881a] else (if page<24 then [0x1884208812,0x388c2288a0,0x388c22889e,0x388c22889a,0x388c228892,0x29024,0x1902609004,0x1902809004,0x1902c09004,0x1903409004,0x390a629084,0x390a829084,0x390ac29084,0x390b429084,0x29826,0xd82e0a826] else [0xb82a09806,0x1982e0a826,0xd82a09806,0x198360a826,0x1982a09806,0xd82e09806,0x198360b826,0x1982e09806,0x1983609806,0x1250d42d0a42608c05,0x125194350b42909823,0x1251942d0a42608c05,0x125194350a42608c05,0x125194350b42608c05,0x2d8ae2a8a6,0x2b8aa29886]))) else (if page<27 then (if page<26 then [0x398ae2a8a6,0x2d8aa29886,0x398b62a8a6,0x398aa29886,0x2d8ae29886,0x398b62b8a6,0x398ae29886,0x398b629886,0x1a5394b52b4a628c85,0x2a028,0xe0300a828,0xc02a0a008,0x1a0300a828,0xe02a0a008,0x1a0380a828,0x1a02a0a008] else [0xe0300a008,0x1a0380c028,0x1a0300a008,0x1a0380a008,0x1270dc2f0a42808c07,0x12719c370bc290a023,0x12719c2f0a42808c07,0x12719c370a42808c07,0x12719c370bc2808c07,0x2e0b02a8a8,0x2c0aa2a088,0x3a0b02a8a8,0x2e0aa2a088,0x3a0b82a8a8,0x3a0aa2a088,0x2e0b02a088]) else (if page<28 then [0x3a0b82c0a8,0x3a0b02a088,0x3a0b82a088,0x1a739cb72bca828c87,0x2a82a,0xc82a0a026,0xa8280980a,0x1a82a0a026,0xc82a0a00a,0x1a8320a828,0xe82a0a00a,0x1a82a0a00a,0x1a8320a826,0xe82a0980a,0x1a83a0a826,0x1a82a0980a] else (if page<29 then [0x1a8320a80a,0x1a83a0a80a,0x1290e4310a82709409,0x1291a4390c42a09c25,0x1291a4310a82709409,0x1291a4390a82709409,0x1291a4390c42a09c09,0x1291a4390c42a09409,0x2c8aa2a0a6,0x2e8aa2a0a6,0x2a8a82988a,0x2c8aa2a08a,0x2e8aa2a08a,0x2c8aa2988a,0x2e8aa2988a,0x1a92e4b12a8a729489] else [0x1a93a4b92c4aa29ca5,0x1a93a4b12a8a729489,0x1a93a4b92a8a729489,0x1a93a4b92c4aa29c89,0x1a93a4b92c4aa29489,0x2b02c,0xf0300b82c,0x1b0300b82c,0x1b03c0b82c,0x1b03c0c02c,0x12b0ec2f0b42c08c0b,0x12b1ac2f0b42c08c0b,0x12b1ac3b0b42c08c0b,0x12b1ac3b0bc2c08c0b,0x2f0b02b8ac,0x3b0b02b8ac])))) else (if page<35 then (if page<32 then (if page<31 then [0x3b0bc2b8ac,0x3b0bc2c0ac,0x1ab2ecaf2b4ac28c8b,0x1ab3acaf2b4ac28c8b,0x1ab3acbb2b4ac28c8b,0x1ab3acbb2bcac28c8b,0x2b82e,0xc82e0b026,0xc82e0b00e,0xf82e0b026,0xb82c0980e,0x1b82e0b026,0xf82e0b00e,0x1b83e0b82c,0x1b82e0b00e,0xc82e0980e] else [0x1b8320b826,0x1b8320b80e,0xf82e0980e,0x1b83e0b826,0x1b82e0980e,0x1b83e0b80e,0x12d0f4310b82b0940d,0x12d1b43d0c42e0ac25,0x12d1b4310b82b0940d,0x12d1b43d0c42e0ac0d,0x12d1b43d0b82b0940d,0x12d1b43d0c42e0940d,0x2f8ae2b0a6,0x2b8ac2988e,0x3b8ae2b0a6,0x2f8ae2b08e]) else (if page<33 then [0x3b8be2b8ac,0x3b8ae2b08e,0x2f8ae2988e,0x3b8be2b8a6,0x3b8ae2988e,0x3b8be2b88e,0x1ad2f4b12b8ab2948d,0x1ad3b4bd2c4ae2aca5,0x1ad3b4b12b8ab2948d,0x1ad3b4bd2c4ae2ac8d,0x1ad3b4bd2b8ab2948d,0x1ad3b4bd2c4ae2948d,0x2c030,0xc8300b028,0xc8300b010,0x1c0320c02c] else (if page<34 then [0xc8300a010,0x1c0320c028,0x1c0320c010,0x100300b028,0xc02c0a010,0x1c0300b028,0x100300b010,0x1c0400c02c,0x1c0300b010,0x100300a010,0x1c0400c028,0x1c0300a010,0x1c0400c010,0x12f0fc310c02b09c0f,0x12f1bc3f0c4300ac27,0x12f1bc310c02b09c0f] else [0x12f1bc3f0c4300ac0f,0x12f1bc3f0c43009c0f,0x12f1bc3f0c02b09c0f,0x300b02b0a8,0x2c0ac2a090,0x3c0b02b0a8,0x300b02b090,0x3c0c02c0ac,0x3c0b02b090,0x300b02a090,0x3c0c02c0a8,0x3c0b02a090,0x3c0c02c090,0x1af2fcb12c0ab29c8f,0x1af3bcbf2c4b02aca7,0x1af3bcb12c0ab29c8f]))) else (if page<38 then (if page<36 then [0x1af3bcbf2c4b02ac8f,0x1af3bcbf2c4b029c8f,0x1af3bcbf2c0ab29c8f,0x2c832,0x108320c02e,0x108320c02a,0x108320c012,0x1c8420c830,0x108320b82a,0x108320b812,0x1c8420c82e,0x108320a812,0x1c8420c82a,0x1c8420c812,0x1311c4320bc2d0a411,0x308b22c0ae] else (if page<37 then [0x308b22c0aa,0x308b22c092,0x3c8c22c8b0,0x308b22b8aa,0x308b22b892,0x3c8c22c8ae,0x308b22a892,0x3c8c22c8aa,0x3c8c22c892,0x2d034,0xf0380d834,0x1d0380d834,0x1d03c0d834,0x1d03c0e034,0x1330ec370d43408c13,0x1331cc370d43408c13] else [0x1331cc3b0d43408c13,0x1331cc3b0dc3408c13,0x2f0b82d8b4,0x3d0b82d8b4,0x3d0bc2d8b4,0x3d0bc2e0b4,0x1b32ecb72d4b428c93,0x1b33ccb72d4b428c93,0x1b33ccbb2d4b428c93,0x1b33ccbb2dcb428c93,0x2d836,0xe8360d026,0xe8360d016,0xf8360d026,0xf8360d016,0x1d83e0d834])) else (if page<39 then [0xd83409816,0x1d8360d026,0x1d8360d016,0xe83609816,0x1d83a0d826,0x1d83a0d816,0xf83609816,0x1d83e0d826,0x1d83e0d816,0x1d83609816,0x1350f4390d83309415,0x1351d43d0e4360cc25,0x1351d43d0e4360cc15,0x1351d4390d83309415,0x1351d43d0d83309415,0x1351d43d0e43609415] else (if page<40 then [0x2f8b62d0a6,0x2f8b62d096,0x3d8be2d8b4,0x2d8b429896,0x3d8b62d0a6,0x3d8b62d096,0x2f8b629896,0x3d8be2d8a6,0x3d8be2d896,0x3d8b629896,0x1b52f4b92d8b329495,0x1b53d4bd2e4b62cca5,0x1b53d4bd2e4b62cc95,0x1b53d4b92d8b329495,0x1b53d4bd2d8b329495,0x1b53d4bd2e4b629495] else [0x2e038,0xe8380d028,0xe8380a018,0x1e03a0e028,0x1e03a0e018,0x100380d028,0x100380d018,0x1e0400e034,0xe0340a018,0x1e0380d028,0x1e0380d018,0x100380a018,0x1e0400e028,0x1e0400e018,0x1e0380a018,0x1370fc390e03309c17])))))) else (if page<62 then (if page<51 then (if page<46 then (if page<43 then (if page<42 then [0x1371dc3f0e4380cc27,0x1371dc3f0e4380cc17,0x1371dc390e03309c17,0x1371dc3f0e43809c17,0x1371dc3f0e03309c17,0x3e0ba2e0a8,0x300b82d0a8,0x300b82d098,0x3e0c02e0b4,0x2e0b42a098,0x3e0b82d0a8,0x3e0b82d098,0x300b82a098,0x3e0c02e0a8,0x3e0c02e098,0x3e0b82a098] else [0x1b72fcb92e0b329c97,0x1b73dcbf2e4b82cca7,0x1b73dcbf2e4b82cc97,0x1b73dcb92e0b329c97,0x1b73dcbf2e4b829c97,0x1b73dcbf2e0b329c97,0x2e83a,0x1083a0e036,0x1083a0e02a,0x1083a0e01a,0x1e8420e838,0x1083a0d82a,0x1083a0d81a,0x1e8420e836,0x1083a0a81a,0x1e8420e82a]) else (if page<44 then [0x1e8420e81a,0x1391e43a0dc350a419,0x308ba2e0b6,0x308ba2e0aa,0x308ba2e09a,0x3e8c22e8b8,0x308ba2d8aa,0x308ba2d89a,0x3e8c22e8b6,0x308ba2a89a,0x3e8c22e8aa,0x3e8c22e89a,0x2f03c,0xf83c0d01c,0xf83c0b01c,0x1f03e0f01c] else (if page<45 then [0x1003c0d01c,0x1003c0b01c,0x1f0400f01c,0xf0340b01c,0x1f03c0d01c,0x1f03c0b01c,0x13b1ec3f0f43c0cc2b,0x2f8bc2d09c,0x2f8bc2b09c,0x3f0be2f09c,0x300bc2d09c,0x300bc2b09c,0x3f0c02f09c,0x2f0b42b09c,0x3f0bc2d09c,0x3f0bc2b09c] else [0x1bb3ecbf2f4bc2ccab,0x2f83e,0x1083e0f036,0x1083e0f02e,0x1f8420f83c,0x1083e0d82e,0x1083e0d81e,0x1f8420f836,0x1083e0b81e,0x1f8420f82e,0x1f8420f81e,0x13d1f43e0ec350b41d,0x308be2f0b6,0x308be2f0ae,0x3f8c22f8bc,0x308be2d8ae]))) else (if page<48 then (if page<47 then [0x308be2d89e,0x3f8c22f8b6,0x308be2b89e,0x3f8c22f8ae,0x3f8c22f89e,0x1bd3f4be2ecb52b49d,0x30040,0x108400f038,0x108400f030,0x200421003c,0x108400e030,0x108400e020,0x2004210038,0x108400c020,0x2004210030,0x2004210020] else [0x13f1fc400ec370bc1f,0x308c02f0b8,0x308c02f0b0,0x400c2300bc,0x308c02e0b0,0x308c02e0a0,0x400c2300b8,0x308c02c0a0,0x400c2300b0,0x400c2300a0,0x400c02e0b0,0x1bf3fcc02ecb72bc9f,0x41,0xc1,0x421003e,0x421003a]) else (if page<49 then [0x4210032,0x4210022,0x8210840,0x420f83a,0x420f832,0x420f822,0x821083e,0x420e832,0x420e822,0x821083a,0x420c822,0x8210832,0x504811083f0f4390c421,0xc2300be,0xc2300ba,0xc2300b2] else (if page<50 then [0xc2300a2,0x102308c0,0xc22f8ba,0xc22f8b2,0xc22f8a2,0x102308be,0xc22e8b2,0xc22e8a2,0x102308ba,0xc22c8a2,0x102308b2,0x102308a2,0x70501308bf2f4b92c4a1,0x31044,0x1904611004,0x1904811004] else [0x1904c11004,0x1905411004,0x390c631084,0x390c831084,0x390cc31084,0x390d431084,0x31846,0x1584e12846,0x1984e12846,0x1384a11806,0x1985612846,0x1584a11806,0x1984a11806,0x1985613846,0x1584e11806,0x1984e11806])))) else (if page<56 then (if page<53 then (if page<52 then [0x1985611806,0x145194551344911843,0x1451544d1244610c05,0x1451944d1244610c05,0x145194551244610c05,0x145194551344610c05,0x358ce328c6,0x398ce328c6,0x338ca31886,0x398d6328c6,0x358ca31886,0x398ca31886,0x398d6338c6,0x358ce31886,0x398ce31886,0x398d631886] else [0x1c5394d5334c9318c3,0x1c5354cd324c630c85,0x1c5394cd324c630c85,0x1c5394d5324c630c85,0x1c5394d5334c630c85,0x32048,0x1605012848,0x1a05012848,0x1404a12008,0x1a05812848,0x1604a12008,0x1a04a12008,0x1a05814048,0x1605012008,0x1a05012008,0x1a05812008]) else (if page<54 then [0x14719c5713c4912043,0x14715c4f1244810c07,0x14719c4f1244810c07,0x14719c571244810c07,0x14719c5713c4810c07,0x360d0328c8,0x3a0d0328c8,0x340ca32088,0x3a0d8328c8,0x360ca32088,0x3a0ca32088,0x3a0d8340c8,0x360d032088,0x3a0d032088,0x3a0d832088,0x1c739cd733cc9320c3] else (if page<55 then [0x1c735ccf324c830c87,0x1c739ccf324c830c87,0x1c739cd7324c830c87,0x1c739cd733cc830c87,0x3284a,0x1484a12046,0x1684a12046,0x1a84a12046,0x128481180a,0x1a85212848,0x1484a1200a,0x1a85a12848,0x1684a1200a,0x1a84a1200a,0x1a85212846,0x1484a1180a] else [0x1a85a12846,0x1684a1180a,0x1a84a1180a,0x1a8521280a,0x1a85a1280a,0x1491a4591444a11c45,0x149164511284711409,0x1491a4511284711409,0x1491a4591284711409,0x1491a4591444a11c09,0x1491a4591444a11409,0x348ca320c6,0x368ca320c6,0x328c83188a,0x368ca3208a,0x348ca3188a]))) else (if page<59 then (if page<57 then [0x368ca3188a,0x1c93a4d9344ca31cc5,0x1c9364d1328c731489,0x1c93a4d1328c731489,0x1c93a4d9328c731489,0x1c93a4d9344ca31c89,0x1c93a4d9344ca31489,0x3304c,0x170501384c,0x1b0501384c,0x1b05c1384c,0x1b05c1404c,0x14b16c4f1344c10c0b,0x14b1ac4f1344c10c0b,0x14b1ac5b1344c10c0b,0x14b1ac5b13c4c10c0b] else (if page<58 then [0x370d0338cc,0x3b0d0338cc,0x3b0dc338cc,0x3b0dc340cc,0x1cb36ccf334cc30c8b,0x1cb3accf334cc30c8b,0x1cb3acdb334cc30c8b,0x1cb3acdb33ccc30c8b,0x3384e,0x1784e13046,0x1b84e13046,0x1384c1180e,0x1b85e1384c,0x1784e1300e,0x1b84e1300e,0x1b85213846] else [0x1b8521380e,0x1b85e13846,0x1784e1180e,0x1b84e1180e,0x1b85e1380e,0x14d1b45d1444e12c45,0x14d174511384b1140d,0x14d1b4511384b1140d,0x14d1b45d1444e12c0d,0x14d1b45d1384b1140d,0x14d1b45d1444e1140d,0x348ce3308e,0x378ce330c6,0x3b8ce330c6,0x338cc3188e,0x3b8de338cc])) else (if page<60 then [0x378ce3308e,0x3b8ce3308e,0x3b8d2338c6,0x3b8d23388e,0x3b8de338c6,0x378ce3188e,0x3b8ce3188e,0x3b8de3388e,0x1cd3b4dd344ce32cc5,0x1cd374d1338cb3148d,0x1cd3b4d1338cb3148d,0x1cd3b4dd344ce32c8d,0x1cd3b4dd338cb3148d,0x1cd3b4dd344ce3148d,0x34050,0x1485013048] else (if page<61 then [0x1c0521404c,0x1485013010,0x1c05214010,0x1805013048,0x1c05013048,0x1404c12010,0x1c0601404c,0x1805013010,0x1c05013010,0x1c06014048,0x1805012010,0x1c05012010,0x1c06014010,0x14f1bc5f1445012c47,0x14f17c511404b11c0f,0x14f1bc511404b11c0f] else [0x14f1bc5f1445012c0f,0x14f1bc5f1445011c0f,0x14f1bc5f1404b11c0f,0x3c0d2340cc,0x348d033090,0x3c0d2340c8,0x348d032090,0x3c0d234090,0x380d0330c8,0x3c0d0330c8,0x340cc32090,0x3c0e0340cc,0x380d033090,0x3c0d033090,0x3c0e0340c8,0x380d032090]))))) else (if page<72 then (if page<67 then (if page<64 then (if page<63 then [0x3c0d032090,0x3c0e034090,0x1cf3bcdf344d032cc7,0x1cf37cd1340cb31c8f,0x1cf3bcd1340cb31c8f,0x1cf3bcdf344d032c8f,0x1cf3bcdf344d031c8f,0x1cf3bcdf340cb31c8f,0x34852,0x188521404e,0x188521404a,0x1c86214850,0x1885214012,0x188521384a,0x1c8621484e,0x1885213812] else [0x1c8621484a,0x1885212812,0x1c86214812,0x1511c45213c4d12411,0x388d2340ce,0x388d2340ca,0x3c8e2348d0,0x388d234092,0x388d2338ca,0x3c8e2348ce,0x388d233892,0x3c8e2348ca,0x388d232892,0x3c8e234892,0x1d13c4d233ccd32491,0x35054]) else (if page<65 then [0x1705815854,0x1d05815854,0x1d05c15854,0x1d05c16054,0x15316c571545410c13,0x1531cc571545410c13,0x1531cc5b1545410c13,0x1531cc5b15c5410c13,0x370d8358d4,0x3d0d8358d4,0x3d0dc358d4,0x3d0dc360d4,0x1d336cd7354d430c93,0x1d33ccd7354d430c93,0x1d33ccdb354d430c93,0x1d33ccdb35cd430c93] else (if page<66 then [0x35856,0x1785615046,0x1d85e15854,0x1785615016,0x1d85615046,0x1585411816,0x1d85615016,0x1d85a15846,0x1685611816,0x1d85a15816,0x1d85e15846,0x1785611816,0x1d85e15816,0x1d85611816,0x1551d45d1645614c45,0x155174591585311415] else [0x1551d45d1645614c15,0x1551d4591585311415,0x1551d45d1585311415,0x1551d45d1645611415,0x368d6350c6,0x3d8da358d4,0x368d635096,0x378d6350c6,0x3d8de358d4,0x378d635096,0x3d8d6350c6,0x358d431896,0x3d8d635096,0x3d8da358c6,0x368d631896,0x3d8da35896]))) else (if page<69 then (if page<68 then [0x3d8de358c6,0x378d631896,0x3d8de35896,0x3d8d631896,0x1d53d4dd364d634cc5,0x1d5374d9358d331495,0x1d53d4dd364d634c95,0x1d53d4d9358d331495,0x1d53d4dd358d331495,0x1d53d4dd364d631495,0x36058,0x1685815048,0x1e05a16054,0x1e05a16048,0x1e05a16018,0x1805815048] else [0x1e06016054,0x1805815018,0x1e05815048,0x1605412018,0x1e05815018,0x1e06016048,0x1805812018,0x1e06016018,0x1e05812018,0x1571dc5f1645814c47,0x15717c591605311c17,0x1571dc5f1645814c17,0x1571dc591605311c17,0x1571dc5f1645811c17,0x1571dc5f1605311c17,0x3e0da360d4]) else (if page<70 then [0x368d835098,0x3e0da360c8,0x3e0da36098,0x380d8350c8,0x3e0e0360d4,0x380d835098,0x3e0d8350c8,0x360d432098,0x3e0d835098,0x3e0e0360c8,0x380d832098,0x3e0e036098,0x3e0d832098,0x1d73dcdf364d834cc7,0x1d737cd9360d331c97,0x1d73dcdf364d834c97] else (if page<71 then [0x1d73dcd9360d331c97,0x1d73dcdf364d831c97,0x1d73dcdf360d331c97,0x3685a,0x1885a16056,0x1885a1604a,0x1e86216858,0x1885a1601a,0x1885a1584a,0x1e86216856,0x1885a1581a,0x1e8621684a,0x1885a1281a,0x1e8621681a,0x1591e45a15c5512419,0x388da360d6] else [0x388da360ca,0x3e8e2368d8,0x388da3609a,0x388da358ca,0x3e8e2368d6,0x388da3589a,0x3e8e2368ca,0x388da3289a,0x3e8e23689a,0x1d93e4da35cd532499,0x3705c,0x1785c1501c,0x1785c1301c,0x1f05e1701c,0x1805c1501c,0x1805c1301c])))) else (if page<77 then (if page<74 then (if page<73 then [0x1f0601701c,0x170541301c,0x1f05c1501c,0x1f05c1301c,0x15b1ec5f1745c14c4b,0x378dc3509c,0x378dc3309c,0x3f0de3709c,0x380dc3509c,0x380dc3309c,0x3f0e03709c,0x370d43309c,0x3f0dc3509c,0x3f0dc3309c,0x1db3ecdf374dc34ccb,0x3785e] else [0x1885e17056,0x1885e1704e,0x1f8621785c,0x1885e1584e,0x1f86217856,0x1885e1581e,0x1f8621784e,0x1885e1381e,0x1f8621781e,0x15d1f45e16c551341d,0x388de370d6,0x388de370ce,0x3f8e2378dc,0x388de358ce,0x3f8e2378d6,0x388de3589e]) else (if page<75 then [0x3f8e2378ce,0x388de3389e,0x3f8e23789e,0x3f8de358ce,0x1dd3f4de36cd53349d,0x38060,0x1886017058,0x1886017050,0x200621805c,0x1886016050,0x2006218058,0x1886016020,0x2006218050,0x1886014020,0x2006218020,0x15f1fc6016c5713c1f] else (if page<76 then [0x388e0370d8,0x388e0370d0,0x400e2380dc,0x388e0360d0,0x400e2380d8,0x388e0360a0,0x400e2380d0,0x388e0340a0,0x400e2380a0,0x1df3fce036cd733c9f,0x61,0xe1,0x621805e,0x621805a,0x6218052,0x8218860] else [0x6218022,0x621785a,0x6217852,0x821885e,0x6217822,0x6216852,0x821885a,0x6216822,0x8218852,0x6214822,0x8218822,0x584811885f1745914421,0xe2380de,0xe2380da,0xe2380d2,0x102388e0]))) else (if page<80 then (if page<78 then [0xe2380a2,0xe2378da,0xe2378d2,0x102388de,0xe2378a2,0xe2368d2,0x102388da,0xe2368a2,0x102388d2,0xe2348a2,0x78501388df374d9344a1,0x63,0xe3,0x6819864,0x6c19864,0x7419864] else (if page<79 then [0x6619044,0x6619024,0x6c1a064,0x741a064,0x6819044,0x6819024,0x741b064,0x6c19044,0x6c19024,0x7419044,0x7419024,0x58c731ac671946410c23,0xe8398e4,0xec398e4,0xf4398e4,0xe6390c4] else [0xe6390a4,0xec3a0e4,0xf43a0e4,0xe8390c4,0xe8390a4,0xf43b0e4,0xec390c4,0xec390a4,0xf4390c4,0xf4390a4,0x78cf33ace7394e430ca3,0x39866,0x1b86a19864,0x1d86a19864,0x1a86619046,0x1a86619026])) else (if page<81 then [0x1d86e19864,0x1b86619046,0x1b86619026,0x1d86619046,0x1d86619026,0x1986411826,0x1651d46d1a46611425,0x3d8ee398e4,0x3b8e6390c6,0x3b8e6390a6,0x3d8e6390c6,0x3d8e6390a6,0x398e4318a6,0x1e53d4ed3a4e6314a5,0x3a068,0x1c06a1a064] else (if page<82 then [0x1e06a1a064,0x1a86819048,0x1a86819028,0x1e0701a064,0x1c06819048,0x1c06819028,0x1e06819048,0x1e06819028,0x1a06412028,0x1671dc6f1a46811c27,0x3e0f03a0e4,0x3c0e8390c8,0x3c0e8390a8,0x3e0e8390c8,0x3e0e8390a8,0x3a0e4320a8] else [0x1e73dcef3a4e831ca7,0x1e8721a868,0x1c86a1a04a,0x1c86a1a02a,0x1e86a1a04a,0x1e86a1a02a,0x1a8681282a,0x1e8721a866,0x1c86a1984a,0x1c86a1982a,0x1e86a1984a,0x1e86a1982a,0x1a8661282a,0x1e8721a84a,0x1e8721a82a,0x1c86a1282a]))))))) else (if page<124 then (if page<103 then (if page<93 then (if page<88 then (if page<85 then (if page<84 then [0x1e86a1282a,0x1691e4711a86719449,0x1691e4711a86719429,0x1691c46a19c6512429,0x1691e46a19c6512429,0x1691e4711a86712429,0x1691e4711a86512429,0x3b06c,0x1c06e1b064,0x1f06e1b064,0x1b86c1904c,0x1b86c1902c,0x1f0701b064,0x1c06c1904c,0x1c06c1902c,0x1f06c1904c] else [0x1f06c1902c,0x1b0641302c,0x16b1ec6f1b46c12c2b,0x3c0ee3b0e4,0x3f0ee3b0e4,0x3b8ec390cc,0x3b8ec390ac,0x3f0f03b0e4,0x3c0ec390cc,0x3c0ec390ac,0x3f0ec390cc,0x3f0ec390ac,0x3b0e4330ac,0x1eb3ecef3b4ec32cab,0x3b86e,0x1f8721b86c]) else (if page<86 then [0x1c86e1b04e,0x1c86e1b02e,0x1f86e1b04e,0x1f86e1b02e,0x1b86c1382e,0x1f8721b866,0x1c86e1984e,0x1c86e1982e,0x1f8721b84e,0x1f8721b82e,0x1c86e1382e,0x1f86e1984e,0x1f86e1982e,0x1b8661382e,0x1f86e1382e,0x16d1f4711b86b1944d] else (if page<87 then [0x16d1f4711b86b1942d,0x16d1c46e1ac651342d,0x16d1f4711b86b1342d,0x16d1f46e1ac651342d,0x16d1f4711b8651342d,0x3f8f23b8ec,0x3c8ee3b0ce,0x3c8ee3b0ae,0x3f8ee3b0ce,0x3f8ee3b0ae,0x3b8ec338ae,0x3f8f23b8e6,0x3c8ee398ce,0x3c8ee398ae,0x3f8f23b8ce,0x3f8f23b8ae] else [0x3c8ee338ae,0x3f8ee398ce,0x3f8ee398ae,0x3b8e6338ae,0x3f8ee338ae,0x1ed3f4f13b8eb394cd,0x1ed3f4f13b8eb394ad,0x1ed3c4ee3ace5334ad,0x1ed3f4f13b8eb334ad,0x1ed3f4ee3ace5334ad,0x1ed3f4f13b8e5334ad,0x3c070,0x200721c06c,0x1c8701b050,0x1c8701b030,0x200721c068]))) else (if page<90 then (if page<89 then [0x1c8701a050,0x1c8701a030,0x200721c050,0x200721c030,0x1c87014030,0x200701b050,0x200701b030,0x1c06c14030,0x200701a050,0x200701a030,0x1c06814030,0x2007014030,0x16f1fc711c06b19c4f,0x16f1fc711c06b19c2f,0x16f1c4701ac6713c2f,0x16f1fc711c06b13c2f] else [0x16f1fc711c06713c2f,0x16f1fc701ac6713c2f,0x400f23c0ec,0x3c8f03b0d0,0x3c8f03b0b0,0x400f23c0e8,0x3c8f03a0d0,0x3c8f03a0b0,0x400f23c0d0,0x400f23c0b0,0x3c8f0340b0,0x400f03b0d0,0x400f03b0b0,0x3c0ec340b0,0x400f03a0d0,0x400f03a0b0]) else (if page<91 then [0x3c0e8340b0,0x400f0340b0,0x1ef3fcf13c0eb39ccf,0x1ef3fcf13c0eb39caf,0x1ef3c4f03ace733caf,0x1ef3fcf13c0eb33caf,0x1ef3fcf13c0e733caf,0x1ef3fcf03ace733caf,0x3c872,0x1c8701b86a,0x1c8701b852,0x1c8701b832,0x1c8701a852,0x1c8701a832,0x1c87014832,0x1c86e1a852] else (if page<92 then [0x1c86e1a832,0x1c86e14832,0x1c86a14832,0x171204721bc6d1a451,0x171204721bc6d1a431,0x171204721bc6d14431,0x171204721bc6914431,0x171204721b46914431,0x3c8f03b8d2,0x3c8f03b8b2,0x3c8f0348b2,0x3c8ee348b2,0x1f1404f23bced3a4d1,0x1f1404f23bced3a4b1,0x1f1404f23bced344b1,0x1f1404f23bce9344b1] else [0x1f1404f23b4e9344b1,0x3d074,0x1e0761d064,0x1f0761d064,0x1d87419054,0x1d87419034,0x1f0781d064,0x1e07419054,0x1e07419034,0x1f07419054,0x1f07419034,0x1d06415034,0x1731ec771d47414c33,0x3f0f83d8f4,0x3e0f63d0e4,0x3f0f63d0e4])))) else (if page<98 then (if page<95 then (if page<94 then [0x3d8f4390d4,0x3d8f4390b4,0x3f0f83d0e4,0x3e0f4390d4,0x3e0f4390b4,0x3f0f4390d4,0x3f0f4390b4,0x3d0e4350b4,0x1f33ecf73d4f434cb3,0x3d876,0x1f87a1d874,0x1e8761d056,0x1e8761d036,0x1f8761d056,0x1f8761d036,0x1d87415836] else [0x1f87a1d866,0x1f87a1d856,0x1f87a1d836,0x1e87619856,0x1e87619836,0x1e87615836,0x1f87619856,0x1f87619836,0x1f87615836,0x1d86615836,0x1751f4791d87319455,0x1751f4791d87319435,0x1751f4791d87315435,0x1751e4761cc6515435,0x1751f4761cc6515435,0x1751f4791d86515435]) else (if page<96 then [0x3f8fa3d8f4,0x3e8f63d0d6,0x3e8f63d0b6,0x3f8f63d0d6,0x3f8f63d0b6,0x3d8f4358b6,0x3f8fa3d8e6,0x3f8fa3d8d6,0x3f8fa3d8b6,0x3e8f6398d6,0x3e8f6398b6,0x3e8f6358b6,0x3f8f6398d6,0x3f8f6398b6,0x3f8f6358b6,0x3d8e6358b6] else (if page<97 then [0x1f53f4f93d8f3394d5,0x1f53f4f93d8f3394b5,0x1f53f4f93d8f3354b5,0x1f53e4f63cce5354b5,0x1f53f4f63cce5354b5,0x1f53f4f93d8e5354b5,0x3e078,0x2007a1e074,0x1e8781d058,0x1e8781d038,0x2007a1e068,0x2007a1e058,0x2007a1e038,0x1e8781a058,0x1e8781a038,0x1e87816038] else [0x200781d058,0x200781d038,0x1e07416038,0x200781a058,0x200781a038,0x2007816038,0x1e06816038,0x1771fc791e07319c57,0x1771fc791e07319c37,0x1771fc791e07315c37,0x1771e4781cc6715c37,0x1771fc791e06715c37,0x1771fc781cc6715c37,0x400fa3e0f4,0x3e8f83d0d8,0x3e8f83d0b8]))) else (if page<100 then (if page<99 then [0x400fa3e0e8,0x400fa3e0d8,0x400fa3e0b8,0x3e8f83a0d8,0x3e8f83a0b8,0x3e8f8360b8,0x400f83d0d8,0x400f83d0b8,0x3e0f4360b8,0x400f83a0d8,0x400f83a0b8,0x400f8360b8,0x3e0e8360b8,0x1f73fcf93e0f339cd7,0x1f73fcf93e0f339cb7,0x1f73fcf93e0f335cb7] else [0x1f73e4f83cce735cb7,0x1f73fcf93e0e735cb7,0x1f73fcf83cce735cb7,0x3e87a,0x1e8781d86a,0x1e8781d85a,0x1e8781d83a,0x1e8781a85a,0x1e8781a83a,0x1e8781683a,0x1e8761a85a,0x1e8761a83a,0x1e8761683a,0x1e86a1683a,0x1792047a1dc751a459,0x1792047a1dc751a439]) else (if page<101 then [0x1792047a1dc7516439,0x1792047a1dc6916439,0x1792047a1d46916439,0x3e8f83d8da,0x3e8f83d8ba,0x3e8f8368ba,0x1f9404fa3dcf53a4d9,0x1f9404fa3dcf53a4b9,0x1f9404fa3dcf5364b9,0x1f9404fa3dce9364b9,0x1f9404fa3d4e9364b9,0x3f07c,0x2007e1f074,0x2007e1f06c,0x2007e1f05c,0x2007e1f03c] else (if page<102 then [0x1f87c1d05c,0x1f87c1d03c,0x1f87c1b05c,0x1f87c1b03c,0x2007c1d05c,0x2007c1d03c,0x2007c1b05c,0x2007c1b03c,0x17b1fc7d1f0731ac5b,0x17b1fc7d1f0731ac3b,0x17b1fc7d1f07316c3b,0x17b1fc7d1f06b16c3b,0x17b1f47c1cc6b16c3b,0x17b1fc7c1cc6b16c3b,0x400fe3f0f4,0x400fe3f0ec] else [0x400fe3f0dc,0x400fe3f0bc,0x3f8fc3d0dc,0x3f8fc3d0bc,0x3f8fc3b0dc,0x3f8fc3b0bc,0x400fc3d0dc,0x400fc3d0bc,0x400fc3b0dc,0x400fc3b0bc,0x1fb3fcfd3f0f33acdb,0x1fb3fcfd3f0f33acbb,0x1fb3fcfd3f0f336cbb,0x1fb3fcfd3f0eb36cbb,0x1fb3f4fc3cceb36cbb,0x1fb3fcfc3cceb36cbb]))))) else (if page<113 then (if page<108 then (if page<105 then (if page<104 then [0x3f87e,0x1f87c1d86e,0x1f87c1d85e,0x1f87c1d83e,0x1f87c1b85e,0x1f87c1b83e,0x1f87c1783e,0x1f8761b85e,0x1f8761b83e,0x1f8761783e,0x1f86e1783e,0x17d2047e1ec751b45d,0x17d2047e1ec751b43d,0x17d2047e1ec751743d,0x17d2047e1ec6d1743d,0x17d2047e1d46d1743d] else [0x3f8fc3d8ee,0x3f8fc3d8de,0x3f8fc3d8be,0x3f8fc3b8de,0x3f8fc3b8be,0x3f8fc378be,0x3f8f63b8de,0x3f8f63b8be,0x3f8f6378be,0x3f8ee378be,0x1fd404fe3ecf53b4dd,0x1fd404fe3ecf53b4bd,0x1fd404fe3ecf5374bd,0x1fd404fe3eced374bd,0x1fd404fe3d4ed374bd,0x40080]) else (if page<106 then [0x2007c1e070,0x2007c1e060,0x2007c1e040,0x2007c1c060,0x2007c1c040,0x2007c18040,0x200781c060,0x200781c040,0x2007818040,0x2007018040,0x17f204801ec771bc5f,0x17f204801ec771bc3f,0x17f204801ec7717c3f,0x17f204801ec6f17c3f,0x17f204801dc6f17c3f,0x400fc3e0f0] else (if page<107 then [0x400fc3e0e0,0x400fc3e0c0,0x400fc3c0e0,0x400fc3c0c0,0x400fc380c0,0x400f83c0e0,0x400f83c0c0,0x400f8380c0,0x400f0380c0,0x1ff405003ecf73bcdf,0x1ff405003ecf73bcbf,0x1ff405003ecf737cbf,0x1ff405003ecef37cbf,0x1ff405003dcef37cbf,0x40882,0x2088018842] else [0x2087e18842,0x2087a18842,0x2087218842,0x40900388c2,0x408fe388c2,0x408fa388c2,0x408f2388c2,0x80d04,0x81a04,0x81d04,0x82a08,0x82d04,0x83a0c,0x83d04,0x84a10,0x84d04]))) else (if page<110 then (if page<109 then [0x85a14,0x85d04,0x86a18,0x81506,0x81d06,0x82d06,0x83d06,0x84d06,0x85d06,0x80d08,0x82508,0x82d08,0x83d08,0x84d08,0x85d08,0x8150a] else [0x8250a,0x82d0a,0x83d0a,0x84d0a,0x85d0a,0x8150e,0x81d0e,0x8350e,0x83d0e,0x84d0e,0x85d0e,0x80d10,0x82510,0x83510,0x83d10,0x84d10]) else (if page<111 then [0x85d10,0x81512,0x82512,0x83512,0x83d12,0x84d12,0x85d12,0x81516,0x81d16,0x82d16,0x84516,0x84d16,0x85d16,0x80d18,0x82518,0x82d18] else (if page<112 then [0x84518,0x84d18,0x85d18,0x8151a,0x8251a,0x82d1a,0x8451a,0x84d1a,0x85d1a,0x80d1c,0x81d1c,0x8351c,0x8451c,0x84d1c,0x85d1c,0x8151e] else [0x81d1e,0x8351e,0x8451e,0x84d1e,0x85d1e,0x80d20,0x82520,0x83520,0x84520,0x84d20,0x85d20,0x81526,0x81d26,0x82d26,0x83d26,0x85526])))) else (if page<118 then (if page<115 then (if page<114 then [0x85d26,0x80d28,0x82528,0x82d28,0x83d28,0x85528,0x85d28,0x8152a,0x8252a,0x82d2a,0x83d2a,0x8552a,0x85d2a,0x80d2c,0x81d2c,0x8352c] else [0x83d2c,0x8552c,0x85d2c,0x8152e,0x81d2e,0x8352e,0x83d2e,0x8552e,0x85d2e,0x80d30,0x82530,0x83530,0x83d30,0x85530,0x85d30,0x81532]) else (if page<116 then [0x82532,0x83532,0x83d32,0x85532,0x85d32,0x80d34,0x81d34,0x82d34,0x84534,0x85534,0x85d34,0x81536,0x81d36,0x82d36,0x84536,0x85536] else (if page<117 then [0x85d36,0x80d38,0x82538,0x82d38,0x84538,0x85538,0x85d38,0x8153a,0x82d3a,0x8453a,0x8553a,0x85d3a,0x80d3c,0x81d3c,0x8353c,0x8453c] else [0x8553c,0x85d3c,0x8153e,0x81d3e,0x8353e,0x8553e,0x85d3e,0x80d40,0x82540,0x83540,0x84540,0x85540,0x81542,0x82542,0x83542,0x84542]))) else (if page<121 then (if page<119 then [0x85542,0x85d42,0x81546,0x81d46,0x82d46,0x83d46,0x84d46,0x86546,0x80d48,0x82548,0x82d48,0x83d48,0x84d48,0x86548,0x8154a,0x8254a] else (if page<120 then [0x82d4a,0x83d4a,0x84d4a,0x8654a,0x80d4c,0x81d4c,0x8354c,0x83d4c,0x84d4c,0x8654c,0x8154e,0x81d4e,0x8354e,0x83d4e,0x84d4e,0x8654e] else [0x80d50,0x82550,0x83550,0x83d50,0x84d50,0x86550,0x81552,0x83552,0x83d52,0x84d52,0x86552,0x80d54,0x81d54,0x82d54,0x84554,0x84d54])) else (if page<122 then [0x86554,0x81556,0x81d56,0x82d56,0x84556,0x84d56,0x86556,0x80d58,0x82558,0x82d58,0x84558,0x84d58,0x86558,0x8155a,0x82d5a,0x8455a] else (if page<123 then [0x84d5a,0x80d5c,0x81d5c,0x8355c,0x8455c,0x84d5c,0x8155e,0x81d5e,0x8355e,0x8455e,0x84d5e,0x8655e,0x80d60,0x82560,0x83560,0x84560] else [0x84d60,0x86560,0x81562,0x82562,0x83562,0x84562,0x84d62,0x86562,0x80d64,0x81d64,0x82d64,0x83d64,0x85564,0x86564,0x81d66,0x82d66])))))) else (if page<145 then (if page<134 then (if page<129 then (if page<126 then (if page<125 then [0x83d66,0x85566,0x86566,0x80d68,0x82d68,0x83d68,0x85568,0x86568,0x8156a,0x8256a,0x82d6a,0x83d6a,0x8556a,0x8656a,0x80d6c,0x81d6c] else [0x8356c,0x83d6c,0x8556c,0x8656c,0x8156e,0x81d6e,0x8356e,0x83d6e,0x8556e,0x8656e,0x80d70,0x82570,0x83570,0x83d70,0x85570,0x86570]) else (if page<127 then [0x81572,0x82572,0x83572,0x83d72,0x85572,0x86572,0x80d74,0x81d74,0x82d74,0x84574,0x85574,0x86574,0x81576,0x81d76,0x82d76,0x84576] else (if page<128 then [0x85576,0x86576,0x80d78,0x82578,0x82d78,0x84578,0x85578,0x86578,0x8157a,0x8257a,0x82d7a,0x8457a,0x8557a,0x8657a,0x80d7c,0x81d7c] else [0x8357c,0x8457c,0x8557c,0x8657c,0x8157e,0x81d7e,0x8357e,0x8457e,0x8557e,0x8657e,0x80d80,0x82580,0x83580,0x84580,0x85580,0x86580]))) else (if page<131 then (if page<130 then [0x86d84,0x87a1c,0x87d84,0x88a20,0x88d84,0x89a24,0x89d84,0x8aa28,0x8ad84,0x8ba2c,0x8bd84,0x8ca30,0x87586,0x87d86,0x88d86,0x89d86] else [0x8ad86,0x8bd86,0x86d88,0x88588,0x88d88,0x89d88,0x8ad88,0x8bd88,0x8758a,0x8858a,0x88d8a,0x89d8a,0x8ad8a,0x8bd8a,0x8758e,0x87d8e]) else (if page<132 then [0x8958e,0x89d8e,0x8ad8e,0x8bd8e,0x86d90,0x88590,0x89590,0x89d90,0x8ad90,0x8bd90,0x87592,0x88592,0x89592,0x89d92,0x8ad92,0x8bd92] else (if page<133 then [0x87596,0x87d96,0x88d96,0x8a596,0x8ad96,0x8bd96,0x86d98,0x88598,0x88d98,0x8a598,0x8ad98,0x8bd98,0x8759a,0x8859a,0x88d9a,0x8a59a] else [0x8ad9a,0x8bd9a,0x86d9c,0x87d9c,0x8959c,0x8a59c,0x8ad9c,0x8bd9c,0x8759e,0x87d9e,0x8959e,0x8a59e,0x8ad9e,0x8bd9e,0x86da0,0x885a0])))) else (if page<139 then (if page<136 then (if page<135 then [0x895a0,0x8a5a0,0x8ada0,0x8bda0,0x875a6,0x87da6,0x88da6,0x89da6,0x8b5a6,0x8bda6,0x86da8,0x885a8,0x88da8,0x89da8,0x8b5a8,0x8bda8] else [0x875aa,0x885aa,0x88daa,0x89daa,0x8b5aa,0x8bdaa,0x86dac,0x87dac,0x895ac,0x89dac,0x8b5ac,0x8bdac,0x875ae,0x87dae,0x895ae,0x89dae]) else (if page<137 then [0x8b5ae,0x8bdae,0x86db0,0x885b0,0x895b0,0x89db0,0x8b5b0,0x8bdb0,0x86db4,0x87db4,0x88db4,0x8a5b4,0x8b5b4,0x8bdb4,0x875b6,0x87db6] else (if page<138 then [0x88db6,0x8a5b6,0x8b5b6,0x8bdb6,0x86db8,0x885b8,0x88db8,0x8a5b8,0x8b5b8,0x8bdb8,0x86dbc,0x87dbc,0x895bc,0x8a5bc,0x8b5bc,0x8bdbc] else [0x875be,0x87dbe,0x895be,0x8a5be,0x8b5be,0x8bdbe,0x86dc0,0x895c0,0x8a5c0,0x8b5c0,0x8bdc0,0x875c2,0x885c2,0x895c2,0x8a5c2,0x8b5c2]))) else (if page<142 then (if page<140 then [0x8bdc2,0x875c6,0x87dc6,0x88dc6,0x89dc6,0x8adc6,0x8c5c6,0x86dc8,0x885c8,0x88dc8,0x89dc8,0x8adc8,0x8c5c8,0x875ca,0x885ca,0x88dca] else (if page<141 then [0x89dca,0x8adca,0x8c5ca,0x86dcc,0x87dcc,0x895cc,0x89dcc,0x8adcc,0x8c5cc,0x875ce,0x87dce,0x895ce,0x89dce,0x8adce,0x8c5ce,0x86dd0] else [0x885d0,0x895d0,0x89dd0,0x8add0,0x8c5d0,0x875d2,0x885d2,0x895d2,0x89dd2,0x8add2,0x86dd4,0x87dd4,0x88dd4,0x8a5d4,0x8add4,0x8c5d4])) else (if page<143 then [0x875d6,0x87dd6,0x88dd6,0x8a5d6,0x8add6,0x8c5d6,0x86dd8,0x885d8,0x88dd8,0x8a5d8,0x8add8,0x8c5d8,0x885da,0x88dda,0x8a5da,0x8adda] else (if page<144 then [0x8c5da,0x86ddc,0x87ddc,0x895dc,0x8a5dc,0x8addc,0x8c5dc,0x875de,0x87dde,0x895de,0x8a5de,0x8adde,0x86de0,0x885e0,0x895e0,0x8a5e0] else [0x8ade0,0x8c5e0,0x875e2,0x885e2,0x895e2,0x8a5e2,0x8ade2,0x8c5e2,0x86de4,0x87de4,0x88de4,0x89de4,0x8b5e4,0x8c5e4,0x875e6,0x87de6]))))) else (if page<155 then (if page<150 then (if page<147 then (if page<146 then [0x88de6,0x89de6,0x8b5e6,0x8c5e6,0x86de8,0x885e8,0x88de8,0x89de8,0x8b5e8,0x8c5e8,0x86dec,0x87dec,0x895ec,0x89dec,0x8b5ec,0x8c5ec] else [0x875ee,0x87dee,0x895ee,0x89dee,0x8b5ee,0x8c5ee,0x86df0,0x885f0,0x895f0,0x89df0,0x8b5f0,0x8c5f0,0x875f2,0x885f2,0x895f2,0x89df2]) else (if page<148 then [0x8b5f2,0x8c5f2,0x86df4,0x87df4,0x88df4,0x8a5f4,0x8b5f4,0x8c5f4,0x875f6,0x87df6,0x88df6,0x8a5f6,0x8b5f6,0x8c5f6,0x86df8,0x885f8] else (if page<149 then [0x88df8,0x8a5f8,0x8b5f8,0x8c5f8,0x875fa,0x885fa,0x88dfa,0x8a5fa,0x8b5fa,0x8c5fa,0x86dfc,0x87dfc,0x895fc,0x8a5fc,0x8b5fc,0x8c5fc] else [0x875fe,0x87dfe,0x895fe,0x8a5fe,0x8b5fe,0x8c5fe,0x86e00,0x88600,0x89600,0x8a600,0x8b600,0x8c600,0x910440c,0x9123011,0x500c,0x2500c]))) else (if page<152 then (if page<151 then [0x23014,0x2508c,0x990640c,0x9923019,0x900c,0x2900c,0x23024,0x2908c,0xad0b40c,0xad2302d,0xaf0bc0c,0xaf2302f,0xb50d40c,0xb523035,0xb70dc0c,0xb723037] else [0x1100c,0x3100c,0x23044,0x3108c,0xc91240c,0xc923049,0xcd1340c,0xcd2304d,0xcf13c0c,0xcf2304f,0xd51540c,0xd523055,0xd715c0c,0xd723057,0xf11c40c,0xf123071]) else (if page<153 then [0xf91e40c,0xf923079,0xfd1f40c,0xfd2307d,0xff1fc0c,0xff2307f,0x9105011,0x9424411,0x2649106411,0x9109011,0xa424411,0x2b4910b411,0x2bc910bc11,0x2d4910d411,0x2dc910dc11,0x9111011] else (if page<154 then [0xc424411,0x3249112411,0x3349113411,0x33c9113c11,0x3549115411,0x35c9115c11,0x3c4911c411,0x3e4911e411,0x3f4911f411,0x3fc911fc11,0x9906414,0x9925019,0x9014,0x29014,0x25024,0x29094] else [0xad0b414,0xad2502d,0xaf0bc14,0xaf2502f,0xb50d414,0xb525035,0xb70dc14,0xb725037,0x11014,0x31014,0x25044,0x31094,0xc912414,0xc925049,0xcd13414,0xcd2504d])))) else (if page<160 then (if page<157 then (if page<156 then [0xcf13c14,0xcf2504f,0xd515414,0xd525055,0xd715c14,0xd725057,0xf11c414,0xf125071,0xf91e414,0xf925079,0xfd1f414,0xfd2507d,0xff1fc14,0xff2507f,0x9909019,0xa426419] else [0x2b4990b419,0x2bc990bc19,0x2d4990d419,0x2dc990dc19,0x9911019,0xc426419,0x3249912419,0x3349913419,0x33c9913c19,0x3549915419,0x35c9915c19,0x3c4991c419,0x3e4991e419,0x3f4991f419,0x3fc991fc19,0xad0b424]) else (if page<158 then [0xad2902d,0xaf0bc24,0xaf2902f,0xb50d424,0xb529035,0xb70dc24,0xb729037,0x11024,0x31024,0x29044,0x310a4,0xc912424,0xc929049,0xcd13424,0xcd2904d,0xcf13c24] else (if page<159 then [0xcf2904f,0xd515424,0xd529055,0xd715c24,0xd729057,0xf11c424,0xf129071,0xf91e424,0xf929079,0xfd1f424,0xfd2907d,0xff1fc24,0xff2907f,0x2bcad0bc2d,0x2d4ad0d42d,0x2dcad0dc2d] else [0xad1102d,0xc42b42d,0x324ad1242d,0x334ad1342d,0x33cad13c2d,0x354ad1542d,0x35cad15c2d,0x3c4ad1c42d,0x3e4ad1e42d,0x3f4ad1f42d,0x3fcad1fc2d,0x2d4af0d42f,0x2dcaf0dc2f,0xaf1102f,0xc42bc2f,0x324af1242f]))) else (if page<163 then (if page<161 then [0x334af1342f,0x33caf13c2f,0x354af1542f,0x35caf15c2f,0x3c4af1c42f,0x3e4af1e42f,0x3f4af1f42f,0x3fcaf1fc2f,0x2dcb50dc35,0xb511035,0xc42d435,0x324b512435,0x334b513435,0x33cb513c35,0x354b515435,0x35cb515c35] else (if page<162 then [0x3c4b51c435,0x3e4b51e435,0x3f4b51f435,0x3fcb51fc35,0xb711037,0xc42dc37,0x324b712437,0x334b713437,0x33cb713c37,0x354b715437,0x35cb715c37,0x3c4b71c437,0x3e4b71e437,0x3f4b71f437,0x3fcb71fc37,0xc912444] else [0xc931049,0xcd13444,0xcd3104d,0xcf13c44,0xcf3104f,0xd515444,0xd531055,0xd715c44,0xd731057,0xf11c444,0xf131071,0xf91e444,0xf931079,0xfd1f444,0xfd3107d,0xff1fc44])) else (if page<164 then [0xff3107f,0x334c913449,0x33cc913c49,0x354c915449,0x35cc915c49,0x3c4c91c449,0x3e4c91e449,0x3f4c91f449,0x3fcc91fc49,0x33ccd13c4d,0x354cd1544d,0x35ccd15c4d,0x3c4cd1c44d,0x3e4cd1e44d,0x3f4cd1f44d,0x3fccd1fc4d] else (if page<165 then [0x354cf1544f,0x35ccf15c4f,0x3c4cf1c44f,0x3e4cf1e44f,0x3f4cf1f44f,0x3fccf1fc4f,0x35cd515c55,0x3c4d51c455,0x3e4d51e455,0x3f4d51f455,0x3fcd51fc55,0x3c4d71c457,0x3e4d71e457,0x3f4d71f457,0x3fcd71fc57,0x3e4f11e471] else [0x3f4f11f471,0x3fcf11fc71,0x3f4f91f479,0x3fcf91fc79,0x3fcfd1fc7d]))))))))
    let code := pg[k]?.getD 0
    ((List.range 8).foldl (fun (st : Nat × Nat) _ =>
      if st.1 == 0 then st else (st.1 >>> 10, st.2 ||| (1 <<< ((st.1 &&& 1023) - 1)))) (code, 0)).2)

set_option maxRecDepth 65536 in
def idxTree : Idx4 := (.node (.node (.node (.node (.node (.tip 0) (.tip 1) (.tip 0) (.tip 0)) (.node (.tip 4) (.tip 7) (.tip 4) (.tip 4)) (.node (.tip 8) (.tip 11) (.tip 8) (.tip 8)) (.tip 16)) (.node (.node (.tip 20) (.tip 23) (.tip 20) (.tip 20)) (.node (.tip 24) (.tip 26) (.tip 24) (.tip 24)) (.node (.tip 29) (.tip 31) (.tip 29) (.tip 29)) (.tip 46)) (.node (.node (.tip 52) (.tip 53) (.tip 52) (.tip 52)) (.node (.tip 54) (.tip 56) (.tip 54) (.tip 54)) (.tip 61) (.tip 69)) (.node (.node (.tip 71) (.tip 73) (.tip 71) (.tip 71)) (.node (.tip 75) (.tip 77) (.tip 75) (.tip 75)) (.tip 79) (.tip 112))) (.node (.node (.node (.tip 113) (.tip 114) (.tip 113) (.tip 113)) (.node (.tip 115) (.tip 117) (.tip 115) (.tip 115)) (.node (.tip 120) (.tip 122) (.tip 120) (.tip 120)) (.tip 136)) (.node (.node (.tip 138) (.tip 144) (.tip 138) (.tip 138)) (.node (.tip 147) (.tip 148) (.tip 147) (.tip 147)) (.node (.tip 151) (.tip 169) (.tip 151) (.tip 151)) (.tip 178)) (.node (.node (.tip 179) (.tip 191) (.tip 179) (.tip 179)) (.node (.tip 192) (.tip 193) (.tip 192) (.tip 192)) (.tip 203) (.tip 204)) (.node (.node (.tip 206) (.tip 207) (.tip 206) (.tip 206)) (.node (.tip 208) (.tip 210) (.tip 208) (.tip 208)) (.tip 212) (.tip 214))) (.node (.node (.node (.tip 219) (.tip 225) (.tip 219) (.tip 219)) (.node (.tip 235) (.tip 244) (.tip 235) (.tip 235)) (.node (.tip 245) (.tip 249) (.tip 245) (.tip 245)) (.tip 250)) (.node (.node (.tip 251) (.tip 262) (.tip 251) (.tip 251)) (.node (.tip 287) (.tip 288) (.tip 287) (.tip 287)) (.node (.tip 289) (.tip 290) (.tip 289) (.tip 289)) (.tip 299)) (.node (.node (.tip 300) (.tip 301) (.tip 300) (.tip 300)) (.node (.tip 302) (.tip 303) (.tip 302) (.tip 302)) (.tip 318) (.tip 326)) (.node (.node (.tip 332) (.tip 333) (.tip 332) (.tip 332)) (.node (.tip 343) (.tip 344) (.tip 343) (.tip 343)) (.tip 345) (.tip 357))) (.node (.node (.node (.tip 364) (.tip 367) (.tip 364) (.tip 364)) (.node (.tip 368) (.tip 371) (.tip 368) (.tip 368)) (.node (.tip 372) (.tip 375) (.tip 372) (.tip 372)) (.tip 377)) (.node (.node (.tip 379) (.tip 381) (.tip 379) (.tip 379)) (.node (.tip 398) (.tip 401) (.tip 398) (.tip 398)) (.node (.tip 409) (.tip 422) (.tip 409) (.tip 409)) (.tip 425)) (.node (.node (.tip 435) (.tip 436) (.tip 435) (.tip 435)) (.node (.tip 463) (.tip 464) (.tip 463) (.tip 463)) (.tip 468) (.tip 486)) (.node (.node (.tip 514) (.tip 516) (.tip 514) (.tip 514)) (.node (.tip 518) (.tip 523) (.tip 518) (.tip 518)) (.tip 524) (.tip 555)))) (.node (.node (.node (.node (.tip 592) (.tip 600) (.tip 592) (.tip 592)) (.node (.tip 601) (.tip 631) (.tip 601) (.tip 601)) (.node (.tip 634) (.tip 635) (.tip 634) (.tip 634)) (.tip 639)) (.node (.node (.tip 656) (.tip 657) (.tip 656) (.tip 656)) (.node (.tip 665) (.tip 673) (.tip 665) (.tip 665)) (.node (.tip 676) (.tip 708) (.tip 676) (.tip 676)) (.tip 713)) (.node (.node (.tip 717) (.tip 724) (.tip 717) (.tip 717)) (.node (.tip 727) (.tip 729) (.tip 727) (.tip 727)) (.tip 730) (.tip 732)) (.node (.node (.tip 733) (.tip 735) (.tip 733) (.tip 733)) (.node (.tip 736) (.tip 738) (.tip 736) (.tip 736)) (.tip 764) (.tip 765))) (.node (.node (.node (.tip 766) (.tip 773) (.tip 766) (.tip 766)) (.node (.tip 774) (.tip 796) (.tip 774) (.tip 774)) (.node (.tip 797) (.tip 800) (.tip 797) (.tip 797)) (.tip 802)) (.node (.node (.tip 803) (.tip 804) (.tip 803) (.tip 803)) (.node (.tip 805) (.tip 807) (.tip 805) (.tip 805)) (.node (.tip 809) (.tip 811) (.tip 809) (.tip 809)) (.tip 822)) (.node (.node (.tip 838) (.tip 842) (.tip 838) (.tip 838)) (.node (.tip 868) (.tip 886) (.tip 868) (.tip 868)) (.tip 889) (.tip 890)) (.node (.node (.tip 897) (.tip 898) (.tip 897) (.tip 897)) (.node (.tip 900) (.tip 911) (.tip 900) (.tip 900)) (.tip 920) (.tip 933))) (.node (.node (.node (.tip 936) (.tip 938) (.tip 936) (.tip 936)) (.node (.tip 952) (.tip 953) (.tip 952) (.tip 952)) (.node (.tip 958) (.tip 966) (.tip 958) (.tip 958)) (.tip 994)) (.node (.node (.tip 995) (.tip 996) (.tip 995) (.tip 995)) (.node (.tip 1055) (.tip 1059) (.tip 1055) (.tip 1055)) (.node (.tip 1074) (.tip 1076) (.tip 1074) (.tip 1074)) (.tip 1077)) (.node (.node (.tip 1079) (.tip 1091) (.tip 1079) (.tip 1079)) (.node (.tip 1094) (.tip 1117) (.tip 1094) (.tip 1094)) (.tip 1118) (.tip 1120)) (.node (.node (.tip 1151) (.tip 1155) (.tip 1151) (.tip 1151)) (.node (.tip 1162) (.tip 1167) (.tip 1162) (.tip 1162)) (.tip 1171) (.tip 1172))) (.node (.node (.node (.tip 1174) (.tip 1178) (.tip 1174) (.tip 1174)) (.node (.tip 1181) (.tip 1183) (.tip 1181) (.tip 1181)) (.node (.tip 1185) (.tip 1189) (.tip 1185) (.tip 1185)) (.tip 1191)) (.node (.node (.tip 1193) (.tip 1197) (.tip 1193) (.tip 1193)) (.node (.tip 1200) (.tip 1201) (.tip 1200) (.tip 1200)) (.node (.tip 1204) (.tip 1205) (.tip 1204) (.tip 1204)) (.tip 1206)) (.node (.node (.tip 1207) (.tip 1208) (.tip 1207) (.tip 1207)) (.node (.tip 1210) (.tip 1211) (.tip 1210) (.tip 1210)) (.tip 1227) (.tip 1228)) (.node (.node (.tip 1231) (.tip 1232) (.tip 1231) (.tip 1231)) (.node (.tip 1235) (.tip 1236) (.tip 1235) (.tip 1235)) (.tip 1242) (.tip 1243)))) (.node (.node (.node (.node (.tip 1244) (.tip 1259) (.tip 1244) (.tip 1244)) (.node (.tip 1263) (.tip 1267) (.tip 1263) (.tip 1263)) (.node (.tip 1270) (.tip 1272) (.tip 1270) (.tip 1270)) (.tip 1277)) (.node (.node (.tip 1295) (.tip 1313) (.tip 1295) (.tip 1295)) (.node (.tip 1319) (.tip 1325) (.tip 1319) (.tip 1319)) (.node (.tip 1332) (.tip 1341) (.tip 1332) (.tip 1332)) (.tip 1343)) (.node (.node (.tip 1351) (.tip 1397) (.tip 1351) (.tip 1351)) (.node (.tip 1403) (.tip 1405) (.tip 1403) (.tip 1403)) (.tip 1406) (.tip 1412)) (.node (.node (.tip 1441) (.tip 1444) (.tip 1441) (.tip 1441)) (.node (.tip 1448) (.tip 1461) (.tip 1448) (.tip 1448)) (.tip 1463) (.tip 1482))) (.node (.node (.node (.tip 1489) (.tip 1497) (.tip 1489) (.tip 1489)) (.node (.tip 1498) (.tip 1504) (.tip 1498) (.tip 1498)) (.node (.tip 1505) (.tip 1531) (.tip 1505) (.tip 1505)) (.tip 1536)) (.node (.node (.tip 1542) (.tip 1544) (.tip 1542) (.tip 1542)) (.node (.tip 1545) (.tip 1549) (.tip 1545) (.tip 1545)) (.node (.tip 1550) (.tip 1551) (.tip 1550) (.tip 1550)) (.tip 1569)) (.node (.node (.tip 1570) (.tip 1573) (.tip 1570) (.tip 1570)) (.node (.tip 1587) (.tip 1600) (.tip 1587) (.tip 1587)) (.tip 1601) (.tip 1609)) (.node (.node (.tip 1610) (.tip 1659) (.tip 1610) (.tip 1610)) (.node (.tip 1706) (.tip 1707) (.tip 1706) (.tip 1706)) (.tip 1709) (.tip 1712))) (.node (.node (.node (.tip 1713) (.tip 1714) (.tip 1713) (.tip 1713)) (.node (.tip 1715) (.tip 1717) (.tip 1715) (.tip 1715)) (.node (.tip 1719) (.tip 1720) (.tip 1719) (.tip 1719)) (.tip 1722)) (.node (.node (.tip 1723) (.tip 1724) (.tip 1723) (.tip 1723)) (.node (.tip 1726) (.tip 1727) (.tip 1726) (.tip 1726)) (.node (.tip 1728) (.tip 1729) (.tip 1728) (.tip 1728)) (.tip 1730)) (.node (.node (.tip 1741) (.tip 1762) (.tip 1741) (.tip 1741)) (.node (.tip 1764) (.tip 1765) (.tip 1764) (.tip 1764)) (.tip 1766) (.tip 1772)) (.node (.node (.tip 1781) (.tip 1783) (.tip 1781) (.tip 1781)) (.node (.tip 1784) (.tip 1786) (.tip 1784) (.tip 1784)) (.tip 1813) (.tip 1849))) (.node (.node (.node (.tip 1861) (.tip 1903) (.tip 1861) (.tip 1861)) (.node (.tip 1905) (.tip 1906) (.tip 1905) (.tip 1905)) (.node (.tip 1908) (.tip 1913) (.tip 1908) (.tip 1908)) (.tip 1915)) (.node (.node (.tip 1916) (.tip 1918) (.tip 1916) (.tip 1916)) (.node (.tip 1919) (.tip 1937) (.tip 1919) (.tip 1919)) (.node (.tip 1938) (.tip 1939) (.tip 1938) (.tip 1938)) (.tip 1941)) (.node (.node (.tip 1970) (.tip 1972) (.tip 1970) (.tip 1970)) (.node (.tip 1973) (.tip 1974) (.tip 1973) (.tip 1973)) (.tip 1975) (.tip 1980)) (.node (.node (.tip 1996) (.tip 2016) (.tip 1996) (.tip 1996)) (.node (.tip 2017) (.tip 2018) (.tip 2017) (.tip 2017)) (.tip 2020) (.tip 2021)))) (.node (.node (.node (.node (.tip 2042) (.tip 2044) (.tip 2042) (.tip 2042)) (.node (.tip 2053) (.tip 2056) (.tip 2053) (.tip 2053)) (.node (.tip 2065) (.tip 2067) (.tip 2065) (.tip 2065)) (.tip 2069)) (.node (.node (.tip 2071) (.tip 2073) (.tip 2071) (.tip 2071)) (.node (.tip 2075) (.tip 2095) (.tip 2075) (.tip 2075)) (.node (.tip 2096) (.tip 2100) (.tip 2096) (.tip 2096)) (.tip 2106)) (.node (.node (.tip 2107) (.tip 2108) (.tip 2107) (.tip 2107)) (.node (.tip 2109) (.tip 2110) (.tip 2109) (.tip 2109)) (.tip 2111) (.tip 2113)) (.node (.node (.tip 2114) (.tip 2115) (.tip 2114) (.tip 2114)) (.node (.tip 2125) (.tip 2126) (.tip 2125) (.tip 2125)) (.tip 2127) (.tip 2129))) (.node (.node (.node (.tip 2130) (.tip 2131) (.tip 2130) (.tip 2130)) (.node (.tip 2132) (.tip 2133) (.tip 2132) (.tip 2132)) (.node (.tip 2154) (.tip 2156) (.tip 2154) (.tip 2154)) (.tip 2157)) (.node (.node (.tip 2162) (.tip 2163) (.tip 2162) (.tip 2162)) (.node (.tip 2164) (.tip 2165) (.tip 2164) (.tip 2164)) (.node (.tip 2173) (.tip 2174) (.tip 2173) (.tip 2173)) (.tip 2184)) (.node (.node (.tip 2185) (.tip 2187) (.tip 2185) (.tip 2185)) (.node (.tip 2191) (.tip 2192) (.tip 2191) (.tip 2191)) (.tip 2193) (.tip 2196)) (.node (.node (.tip 2199) (.tip 2219) (.tip 2199) (.tip 2199)) (.node (.tip 2221) (.tip 2222) (.tip 2221) (.tip 2221)) (.tip 2223) (.tip 2237))) (.node (.node (.node (.tip 2238) (.tip 2239) (.tip 2238) (.tip 2238)) (.node (.tip 2240) (.tip 2241) (.tip 2240) (.tip 2240)) (.node (.tip 2242) (.tip 2250) (.tip 2242) (.tip 2242)) (.tip 2255)) (.node (.node (.tip 2257) (.tip 2258) (.tip 2257) (.tip 2257)) (.node (.tip 2259) (.tip 2273) (.tip 2259) (.tip 2259)) (.node (.tip 2276) (.tip 2278) (.tip 2276) (.tip 2276)) (.tip 2281)) (.node (.node (.tip 2282) (.tip 2309) (.tip 2282) (.tip 2282)) (.node (.tip 2337) (.tip 2338) (.tip 2337) (.tip 2337)) (.tip 2344) (.tip 2361)) (.node (.node (.tip 2372) (.tip 2373) (.tip 2372) (.tip 2372)) (.node (.tip 2374) (.tip 2375) (.tip 2374) (.tip 2374)) (.tip 2376) (.tip 2377))) (.node (.node (.node (.tip 2390) (.tip 2392) (.tip 2390) (.tip 2390)) (.node (.tip 2393) (.tip 2398) (.tip 2393) (.tip 2393)) (.node (.tip 2409) (.tip 2413) (.tip 2409) (.tip 2409)) (.tip 2417)) (.node (.node (.tip 2448) (.tip 2460) (.tip 2448) (.tip 2448)) (.node (.tip 2465) (.tip 2469) (.tip 2465) (.tip 2465)) (.tip 2473) (.tip 2475)) (.node (.node (.tip 2501) (.tip 2520) (.tip 2501) (.tip 2501)) (.node (.tip 2545) (.tip 2558) (.tip 2545) (.tip 2545)) (.tip 2570) (.tip 2581)) (.node (.node (.tip 2592) (.tip 2594) (.tip 2592) (.tip 2592)) (.node (.tip 2596) (.tip 2598) (.tip 2596) (.tip 2596)) (.tip 2600) (.tip 2604)))))

def s0 : Store4 := build4 bankFn idxTree

set_option maxRecDepth 65536 in
theorem idx_ok : allLt 2645 idxTree = true := by decide +kernel

set_option maxRecDepth 65536 in
def p0 : Prog := (q (q (q (q (pg 4 0x3421b2c36505a10d8e1b182d086c30d84168435f86be03421eac3d505b50f5614a81e287a70f4c16d43d3812a078a1e8c3d101b50f4610a8162879f0f3c06d43cf802a058a1e6c3cd01b50f360f681628797003400243c983ca07ea1e3c04500090f160d281fa87870c940fd43c1804a07ea1dfc18503f50ef618280048777041400243b9850a00121dbc08500090ed610281fa876705ec16d43b185f60b6a1d7c0fb05b50eb613d82da875701ec16d43a983b60b6a1d3c15b01b50e9607982d0874709cc06843a180e603421cfc0ab04010e761158200873700ac1004399831608021cbc30b00010e5614581e28727022c0b143918416058a1c7c00b02c50e3602182d08717068c1684389864603421c3c23904010e1601c8200870706640004381863200021bfc1f105a10df60b882d086f70bc4168437981e20b421bbc27105a10dd603882d086e70744168437182a203421b7c16904010db6174820086d703a4000436984d200021b3c06900010d96044820086c708241004361801208021afc1e100010d760a0820086b703040004359848200021abc04100010d560d0800086a70c840004351824200021a7c2a100010d360508000869708840004349804208021a3c18104010d1618080008687040400043418502000219fc0810001) (pg 4 0x11061138136882b105403b43cb8796060a1e5c3cb02050f2e1e5818c887f041c00f443d886a07ba21dc43b066d10ee08380768873029c0fb4437860e0ada21ac107032d10ce1838433841e0dda218c431042d10c60c38246885f0fe4217c1ab036510b61138296885710a40234429860e04ba213c307062d10960ca80868847029c1574421804e08ba20dc3d908370b8420d441f822a0d1220ec13504e9106e20d82c888370d440e5441980ba0e9a20bc4170689105e0da8334882b041c0e7434d87ae0d361a68412869b0d34098441387ae0ac2208c25b05b5103e02d82da881b06ec16d440b86760b6a204c13b05b5101e15d82da880b02ec16d44038476036a200c03b01b50ffe0cd80da87fb046c16d43fb85360b6a1fcc09b05b50fde10d82da87eb006c06d43f383e6036a1f8c17301b50e7e1cf8004873b0e74002439b873600121ccc39900090e5e1cb81fa87df0b8c0f143ed81c6078a1f5c26303c50fa603181e287cf070c0f143e58286058a1f1c2c302c50f86061816287bf090c0b14387870e00121c2c38500090e0e1c181fa87030e040fd43dd87ba078a1eec11905b50f6e1ed81e287b70a6416d43d987b2058a1ecc09901b50f5e1eb816287af086406d436f86de0b421b6c36d05a10dae1b580d086d30da4068436786ce)) (q (pg 4 0x59225ec0b501a912ee0da81d4897308d403a44b7804e08da25ac4b502b112d605c84b5857202a2259c3d105c912c61778394895f089c05b44ad87aa0732255c135053912a60c382ce894f04d411e44a584ba0e9a251c187094700bc0ac44a189420672250c19504a9127e1378394893b009c063449b81ba0e9a24cc2350679125e09a81bc892b0f740e44493844e0b1a248c427008d123e194848d87ba0522245c0a7028d12261ed8050890f06d407a4485816a0272241c187005d1206186847688ff06d40aa447d87e602ca23dc3db04a111e6211815888ef0f54036447587aa11d612681cc88730f5421cc3db0873024421cc30d087310e4128445988b204f2239c195027911c605c846f804e11be117815888db009c04b446b88d6033a235c30701cd11a6234839488d311a41734469830e03ba233c0a703cd11961e78465865a053221cc43903cd118e1ed81b088c302e40ac445f830e0b9a22ec3e301bd116e0c380f688b3065410e445787d6115e05c818288ab0fac22ac0b902050d961b0836586ca115622a811e88ab0fac22ac0b901f1114e02582ca88a303bc1ca444f83720b6221cc43900d9113611a800688970f54225c30d0897112c036444b8896060a225c44904ed112618380ce888f061c10b4445879e0532221c22700ad) (pg 4 0x137a1b3c36706d30da4209435386a6137a1a9c353039514561ed8450899f130c23d435586aa133a1aac35509a1144e1cd8513873209aa1e1c19f0787042c1e1c13f0787097c1a243a187420f0e1e1851386260e5a288c09108f5143e1c282d88a1b05f425f450b85ee11da284c0c50965141e0be84b28a0b06b425645038a061142281c3e90a070fbc260435f805212521b5c435034d0e0e1c1836a872f0e5c1af438786de0e1a265c36f09951406013818e89ff061c18744fd830e019a270c23509c113ee18381d689f30c1c06b44f7860e013a27ac307038d13ce18382a689cf041c27344f1820e06ba277c107021d13b60838326874f04d41d344e3826a138a1a2c135068913ae09a82d486e306541b8441f862a107a274c31502390ece12b83b2872b05bc1ca4377851e0dda273c00f06ed0ed60ee83b4874f0b741d344e582ba0e9a1b8c2f506e1138e02a82c0868b0ad41a244e1806a0d1226fc3d706610dae1b5800286bf0d7c17544dd87b203221c0c3810671136e1e9816c89b30d8411444d786c202a226ac3d301d9134e1e982ec89a30f6416444cf87b20922266c3cd04d90e1e1c3808289970e1c10143cf879e0b32264c3d70161131e1eb8130870b0e1402c44c586ce0842261c36d05210d8e1b181a88983023c1bb44bf87a2))) (q (q (pg 4 0x12d61b084b48a530f4c29443c7878e09921a0c34306830d041efc3df07cb0f941b8453b87f214ee1fe84c28a73051425944ad858a12ca20ac41509591476103851c8a6f034c165453585560b2a28dc0b90a350dae1b5848c8a6702341e7434b89560d2e253834b82560d2e1a581ca8a63098429844cb89960a8a208c3f5074d10ae21582f8885710ac24a44d380ca136a1e3c3c709a50f1e1e384da8717042426843a581c20e9600884de869f0fac1ca434b86960d3e1a782128937100424d44d589aa057a26ac30d05fd0d9e243836786ce105a1bec21f06fb0df4228437d86fa13521bec37d09b50df61be83a5874a0e2e1c5841086ff0dfc24645318622131a297c39b0a5f0e64297c06b00fd14b6106847686ef101c1bbc40f06ed14ae02684ac8a530f742584527855200ca1c1c1e909bd0f261e4838288231044260436382ee12b21aec17708ed0dfe1bf835d86ba0d8a292c22d079d147628e83ce8703144c03f4359803a0d660ba835986b2088a1acc35900450d661ac83808a4702341da45218062131a28fc28309611476096851d815a0ed228dc0af02b1138608584e0882f042c20b434582160d1220fc10b083d0ed608583b48a33102416945178556072a23cc479022d0d4e0b0835288270e64209c39f08270ccc17f436982c2) (pg 4 0xe6c1bfc31b06ff10041bfc37f02fd0dfe1b8837f836e0dfe1bf82d286ff00b4222437187320dc61cd837089db13b41c044ed89da07ba276c4ed022d13b6276837f89160dfe233837f86fe12221b8c46d04d5100e20184be8807100c0be440387a2100e28283908a0b0e7c282c39b0a0b0c6c282c4010a0b14140bf434b833e0d2e1a584be86970d2c07e434b869605f21a5c25f069704fc1a5c34b0807100c1a2440388060dc2201c40307ff0ffc1a0437187a20e461c883a687cb110c1694505835a141621d8504887710ec16943df833e0f7e12f83df827e0f7e17083df80c2107a1bec06106fb04a426e441b88360d121b3c39906cf0e6c1b3c36708ed0d9e1b382f686cf11b40354343835a1462261c39d09870e64261c029052510361ce840d87361036206819289830f74260c3eb0961105620a81228a6f004429bc32b0a6f14dc26443ed82c20fb6130841687cf0f9c1f6c3ed09810dee1bd84c2874307f41d0c0bd07430c741d0c3cd07430fd41d0c3a109c90e861d081ea87430e8425944d3881a134a19fc23f067f0a7c19fc33f06870d0c1b34499893200f21b4c01106d1139e1f484e787de139a288c51104f91446288817c8a23144420f451189561446275841a88d70244235c46b0a2111ae235845686c30d841bec3d306f9)) (q (pg 4 0x137220dc41b0a190e261c483c88a3b148c28e4369883a0da61b4834487db067c1f64511833e1442270c19f09c1105e0cf8416868b067c1a2441f833e107a1a6c19f06990dfe0cf837f89d60dfe1c5834487170b841c5437b82660dea1a5c3f10695106e0cf841b8956106e275841a86a7067c1a9c4ab06a710741a9c35306890d3620e834d869a0d121adc35b02950d6e1ad84c6894b0f5c252436b873a0dae1cd836b86d600ca206c06508190d0e1cf834387360d0a1a5c2ab0565100e1f0815e86bb11041ae444d87ea11361e8844d82d61136089844d868e11360df844d877a113622684be889b11340be444d889a0bf2226c44d0807100c1a5c34b03fd0d2e1a5837f86fe01fa1bfc37f06e30dc41d3437187ae0dc61ec837180320dc61b8805e86e30dc401f437186e211121b8c37107010dc6016837186e2122e24580168917122c08b448b888e122e0b3848b849e122e037848b836e122e279848b8916146628c846588ca05fa232c46506f30de40ef437987a60de61bc84ec86f30de4294437986f211ea1bcc3790997132c24a44cb89961232265c4cb06c1132e26584d6899707e4265c4c109970fa42654519873e14661cd851886ff0d2c1bfc37f00fd0dfe201837f86fe07fa1bfc37f097d0dfe1bf82fc86ff11341bfc39f06ff) (q (pg 4 0x111221ec39b087b097c21ec39f087b10f40ff443d844a10f6052843d87c610f621e80de887b02e421ec43d095b12b407f44ad895a147628e85328a3b1474204c4090769102601684098812077a204c22d081310242274409881205fa204c409015d102620483e4887b10f4206443d887a14ba29cc53906cb0fac1b24445888a1432222c207088b0e6c222c39f088b11140ff4445888a0b7a222c225088b111420dc41b02fd106e204841b8836149629283ce8a4b00b4292c52505a5149629c81b68837097c20d436586ca12ca1b2c0c506c9112e048844a8a47148c29545238a720bda29cc46d0a5d0d9e26a836686a70d4c228436587a60d9604f836586ca12c21b2c3ad09b511a61ed846887cf0f9c228447388e60aca222c25f0889106e046841a888b11140ff44a387c6128e251811e894702e4251c4a306c9128e251832e888b081c222c4450a7305f429cc5390a47148c20d45238a46149220dc17d083714e420dc41b0a19106e05283b4888b0894222c2ad0889144628880928a2309e4149436388860d8a291c28d0a450d4e22d852a86b710741adc4ab06b70d6c1a9435b84c20d6a299c2070a6714cc1da43c987921442269c04d09a50dc61b8841a879301841e4437180c20dc61e4850c879312ac1e4c4eb07930f240a543c986ae) (pg 4 0x9841b9c16106890d4e1ea835287a70f4c1b9c37306eb0dd4238c4710a050dde238837687cf11c41f344e788e2139a219c4710865121e243833f867e137a1b4c07908a1126e1f9849b879a126a298c41d0a6314c41b4447187c611c623880be88e30f84238c471057d11c6238836e88e311c40a7436f86de0db61b68454887b10f403f43f187e21266155849989320d2a24cc49904250d6e152835b86b614321d1c44302a50f2e27d83cb88920f2a1a6c34d01bd0d361af827e87db10741f6c3ed06990fb60e084c689b70c441a243c7809a0f1e10f83c782ae0f1e1e384da885f024421743c181960f02200c3cd08010f061e0815e867f0cfc1f643c5878a0e8e1d1839689f313e412244b5824e12d612384b48803100420844b5896a125221ec399087b0e6c07543c184b20f061e0850c87830f0421e43c1878213ba1e0c07d078303341e0c3c106cd0f061f983c182f20f0614383c182fa0f060fa83c187c60f061e084b287830f0406f43c187820efe1df8538877f0efc09243bf805a0efe02683bf877e0e3e1c781de871f0e3c266438f871e0e261c4835889df13bc21e44ef869213be1dc84ef8a4613be1f184ef89de14ba277c4ef01bd13be27781ee89df13bc08b44ef817213be27784458846143a21ec43d0a1910f60be843d887a))))) (q (q (q (pg 4 0xbfa252c4d5094b0d9c252c4a506b912962528480894b129403f44b987c212e625c83c089730e4c25c44e58726139626184e589ca07fa272c50509cb13941ad44e58972139225cc3f309730f5c25cc25f097304fc25c44e589ca0d6a272c4c309cb13940ff44e587c21396272815e89cb1414272c39309cb0f5c272c39f09cb0e64272c25f09cb139417f44e589aa1396272835c89cb129424044a585e612962528176894b129427244a5888212962528486894b07a402944b98972129225cc4b909c912e625c84e189c2121a270c41309c30044270435b87c20f061e0807e86870bcc1a1c3f3068713541ae443b873e10ee1cd843b887611d221dc24d08750d8e1b1817e86c70d8c1a14363835a0d8a209c2610827110c26344438986110e22181fe88870444221c19108870c44221c44302fd110e22181de88870e7c221c39b0887110c23a4443849a110e22181768887110c0e9435d86ba104a261c3e10987130c0af44c389860d6a261c4c3022d130e21184c387c6130e23080de86b70d6c297435b84be0d6e09f835a892312441af44918922130a218c431007d10c62188512886310c424a43a5883a0e961d283ec874b0e9426d445988b20d2a250c4a107151286250837582560dd6084821289470f84251c4a3063d0d0e1a1817e86e7) (pg 4 0x14040ff45018772140612f8501827e14061a485018a02077a280c5010709140629885018a02142e26a850a896f04e425bc4c3096f12dc0ff44b784be12de09f84b7896e12ba25bc4b70a4512de1b984b7883a12de29084b7896e077a25bc4b70a5512de25b8176896f110425bc4b705ed12de25b853788b614de1f08537877214de1cf8537873214de07285378a6e0f4229bc31b0a6f14dc1e345378a6e0e0e1c182fe870713541c1c38300a514de18d853784be14de09f853786e614de20e8537895614de1ce8537873614de29b844388860f0a221c4430a4f092c293c52709c50f461e88343868612ba1a1c3e10687130c1a1c34303fd0d0e1eb834386860e9a291c4c30a47148c0ff45238a4610b61f0842d885a057a216c4c3085b10b40ff442d885a01fa216c42d06cd10b621684ae885b10b4297442d885a11b60bb846d88da11da236c46d022d11b6211846d88da0e961ea83a584be0e9609f83a5874a077a1d2c3a507bb0f7401f43dd87ba147e28f8158895f0f84257c4af02bd12be25783e387c6146e28d80de895f12bc272c4e50725139618d84e589ca142628480fe8a1305f4284c39d0a130e6c284c50903250e4e1c984b9898612e625c81fe89730f8425cc4b902bd12e61eb84b9873e12e61cc84b984be12e625c84a5894a)) (q (pg 4 0x148a1b9c373083b1074261c4c307af0f5c0ff43d787c20f5e1eb815e87af0f5c209c39f08270e64209c41309ab135417f44d589aa1106220835c88831104240444187f2110622081768883110403b4441888209fa220c441087f10fc200c40109a7134c02944d389a603fa269c1e909a7134c26444d389a612de02684b7822212de25b84148827104c25744138826148a209c41308f9104e008841388260f0a209c41d082511f623e852088fb097c23ec13f08fb11f4257447d88fa148a23ec37308fb107423ec4ab08fb11f4264447d832211f623e834488fb0cac23ec47d092d11f612982ca892f097c24bc13f092f125c2574497892e148a24bc373092f125c2904497883a125e24b84c8892f064424bc4970689125e1958497892e11f2290c4c30a430d8c0ff453184be14c609f85318a6212ba298c5310a4514c61b98531883a14c626185318a6207fa298c3e10a630e7c298c39b0a6314c4290c52107530ea426343a989aa0ea61d4835c87530ea423b43a9875205fa1d4c11107530ea41d1c3a302ed12de25184b7898612de25b81fe896f0f8425bc4b702bd12de1ea84b7896e0eb61d6817e875b0eb428043ad875a11d21d6c3ad08750eb622d83ad875a1016202840b88160f9a280c5010a45140628084ae8a030f84280c4c30a03) (pg 4 0x13d408b44f589ea109e213846188ce1186211846188c211ea230c4610a7714ec0ac453b8a7614421cdc39b08b90e6e1cd84ab895610f2255c4ab022d12ae21184a188c2100a1cdc3f507370f641cdc39b08b90e6e298839b8736017a1cdc39d0737097c1cdc13f07370e6c250c2a509431284255c4ab03fd12ae255847f82fa11fe23f84b288ff031423fc3e108ff11fc0af447f817211fe1f5847f889611fe23f82fe88ff0aac23fc47f074111fe23f84bb897613162628416898b13141aa44c580c213161be84c58612131626284dc898b131407f44c5898a0d5e154835786ae12a62548232895312a429a44a9895200da254c4a9043912a6254847289570a94255c4ab03fd12ae255845c895714c4255c4ab00bd12ae12f84ab827e12ae25584eb89d61036206837e881b0184206c40d09b910361ab840d8a6a103620682fe881b0f84206c40d02bd103605c840d87d6112a23cc479087912a6254840d88b61036206845c881b14c4206c40d00bd1036106840d881a115a206c477081b0244206c40d03fd103608682fe872314141c8c3cd072110d621a840c886b10d424f43b187620f4e1d784b08947128c1e9437789460dda273c4a309cd10ce25184328a6314c429045318a620dce1b981de86e7097c1b9c13f06e70dcc257437386e6))) (q (q (pg 4 0xdc61e4837186e211721b8c3eb06e302e41b8c53106e30dc402f437187b60dc61cf8371876e0dc61de837186e213c6278807e89e313c41c044f189e207ba278c4f1002d13c6278811689e3111c278c4f109f7112427dc43709f713ec233c467085f108c217c42f09470634251c4a30911128e25180d88947128c18144a38146128e251838686e30e6c1b8c371007d0dc612f8371827e0dc21e4c3d507930f2401f43c984be0f2609f83c9879212fa1e4c3c902f90f261e485148793111c1e4c3c90879145628a845c8a2b0fac28ac5310a2b145402f439b873600fa1cdc39b08b90e6e1cd844b889609fa225c44b0739112e152844b889607fa225c44b0805112e225845c88970fac225c5310897112c02f444b8172112e22583f387e60bfa1f9c3f307b30f641ce43d987aa0f661ec83cd879a0d4e1ed835384be0d4e09f835386a60d8a1a9c353086b10d4282c50501fd14162828485890a126a242c4850831121624284bd897a0df61ef837d86fa0d461a884d086a30d44229435186a2107a21ac3eb086b02e421ac531086b10d402f443587b610d621a83b9877211421dcc3b906930d2427fc4ff0a1f120c28744358a6210d621a805e886b0f6c21a439d8a620e761ce805e873b0e7427ac34709eb0e6427ac4f5087913d627a801689eb) (pg 4 0x5ac274c44d09d313a425f44e989d209f2274c4e902f913a627480fc89d313a4253c4a7084b109427cc4f9078913e614484f989f2125227cc4f9085513e627c8046878b0fd41e2c447078b0f1403f43c58a620f161e2805e878b0f1422e43c5878a084a1e2c3c500250f1615583c5878a11ae23582fe88d711ac266446b841a11aa223c4470735111e0248447888e144a223c4470847108c08b4423884612d625a845c896b12d421844b5805212d60c484b5896a100a1cdc39b08050e6e1cd837186e20f261e4803e87930f241efc3df03fd0f7e1ef827e87bf0f7c23c43df87be10de2988437886e017a21bc43708b3039c23d43df8a620f7e1ef805e87bf07a41efc09107bf0f7c22c43df87be0bfa1efc3df069704341a5c2bd069510de21b8449889213de27b84f389e610a6214839f873e11721cfc3eb073f02e41cfc531073f0e7c02f439f873e0ef61a383bd876e0ef61de839987320fee1fd83ca87f70fec08143fb87f606ca1fdc3fb07ef0fdc26cc4d908d311a407c446988d20e361c68462871b0e34219c433070d10ce118843288d310dc234c39908d30e7c234c469036511a61d784698a6211a6234805e88b314c422cc45900bd11660f484598122116622c82fe88b3043422cc4590a2d11e623c845c88f302e423c43718736)) (q (pg 4 0x14c422dc45b00bd116e1ed845b88b60bda22dc45b093b12741b4c36908dd0eee1dd845c87770eec1cd43bb87760fae0ec83eb87d609fa1f5c3eb06990fae1f583f887d70fac24843eb87d60ec624e83b087770eec1fac3f505bd0fd60e283f587ea0e461c885068777111c1ddc3bb00fd0eee07283bb8a620eee1dd805e87770eec1cd43bb877611721ddc1d907770eec1dbc3b70927124c241c48301fd120e241835f848e0d7e197835f85ae0d7e1af83e187c20d321f0c24507c30f8422643e1854a0f861f081fe87c30f8421cc43902bd10e605c843987d610e621c852d88de14b629682f88a5b14b417f452d82ce14b617b852d851214b6296847a8a5b14b41f8c1e907e10da61b484948907120c22e448389061282249c5310927124c02f449387b6124e249848e89270ca4249c493034d124e24983ab87560daa1d5c3ab080f101c207c40f09cf139c1ca43f983b20fe629883f987f2017a1fcc34707f30fe413f43f987f20d321fcc3f909210fe61fc824687f30fe41fec3fd09fb13f422fc45f099d13a629884e989d2017a274c4e9073513a6274845c89d30764274c3db09d313a41d7c3af04fd0ebe1d7834c875f0ebc24843af89260ebe1d7834e89d313a422e44e987d613a605c84e981ca13a6274839a89d30eec274c3b709d3) (q (pg 2 0x13a40ff44e9854a13a627484028a6314c41edc3db00bd0f6e1ed839a87b70f6c22e43db87b60d1e1a383d587aa0eee1dd845b88b603fa22dc45b0843108423b44218842130613384c182ce1306260847a898313041bdc37b09610dee1bd83e987d20fbe1f7837786ee0eca210c42108b9108621084a088b7) (pg 0 0x22385318a6201fa298c53109d3))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem bank_eval_ok : (runProg 5 (evenMask 5) (s0, get4 s0 0) p0).2 = 65133057097842430435941059765205380256478898343088359723368442465397768192000 := by decide +kernel

end ZH5BoolLeaf

open ReplayFast ZH5BoolLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
  have hb : Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.zh5BankH2 = bankFn := Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.zh5BankH2
  have hs0 : Good4 f s0 := by
    unfold s0
    rw [← hb]
    exact good4_build4 hf idxTree idx_ok
  have res : Sat f 65133057097842430435941059765205380256478898343088359723368442465397768192000 := finish_target 5 5 hs0 p0 bank_eval_ok
  obtain ⟨k, hk, hok⟩ := res
  have hlo : k < 256 := by
    by_contra! hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 65133057097842430435941059765205380256478898343088359723368442465397768192000 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) hge))] at hk
    contradiction
  have hc := (show ∀ z : Fin 256, (65133057097842430435941059765205380256478898343088359723368442465397768192000 : Nat).testBit z.val = true → z.val = 48 ∨ z.val = 56 ∨ z.val = 61 ∨ z.val = 80 ∨ z.val = 88 ∨ z.val = 108 ∨ z.val = 113 ∨ z.val = 125 ∨ z.val = 136 ∨ z.val = 169 ∨ z.val = 176 ∨ z.val = 184 ∨ z.val = 190 ∨ z.val = 195 ∨ z.val = 208 ∨ z.val = 216 ∨ z.val = 232 ∨ z.val = 252 ∨ z.val = 255 by decide +kernel) ⟨k, hlo⟩ hk
  dsimp only at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · rw [h0] at hok; exact Bool.noConfusion (j8.symm.trans hok)
  · rw [h1] at hok; exact Bool.noConfusion (j6.symm.trans hok)
  · rw [h2] at hok; exact Bool.noConfusion (j13.symm.trans hok)
  · rw [h3] at hok; exact Bool.noConfusion (j16.symm.trans hok)
  · rw [h4] at hok; exact Bool.noConfusion (j17.symm.trans hok)
  · rw [h5] at hok; exact Bool.noConfusion (j12.symm.trans hok)
  · rw [h6] at hok; exact Bool.noConfusion (j7.symm.trans hok)
  · rw [h7] at hok; exact Bool.noConfusion (j11.symm.trans hok)
  · rw [h8] at hok; exact Bool.noConfusion (j9.symm.trans hok)
  · rw [h9] at hok; exact Bool.noConfusion (j0.symm.trans hok)
  · rw [h10] at hok; exact Bool.noConfusion (j4.symm.trans hok)
  · rw [h11] at hok; exact Bool.noConfusion (j5.symm.trans hok)
  · rw [h12] at hok; exact Bool.noConfusion (j15.symm.trans hok)
  · rw [h13] at hok; exact Bool.noConfusion (j18.symm.trans hok)
  · rw [h14] at hok; exact Bool.noConfusion (j2.symm.trans hok)
  · rw [h15] at hok; exact Bool.noConfusion (j3.symm.trans hok)
  · rw [h16] at hok; exact Bool.noConfusion (j1.symm.trans hok)
  · rw [h17] at hok; exact Bool.noConfusion (j10.symm.trans hok)
  · rw [h18] at hok; exact Bool.noConfusion (j14.symm.trans hok)
