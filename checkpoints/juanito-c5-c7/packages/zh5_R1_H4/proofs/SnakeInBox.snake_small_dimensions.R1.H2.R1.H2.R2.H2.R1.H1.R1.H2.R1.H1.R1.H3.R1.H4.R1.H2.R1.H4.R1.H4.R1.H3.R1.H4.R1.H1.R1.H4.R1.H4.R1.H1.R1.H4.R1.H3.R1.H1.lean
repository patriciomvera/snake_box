import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
    let pg : List Nat := (if page<84 then (if page<42 then (if page<21 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then [0x3,0x83,0x801804,0xc01804,0x1401804,0x2401804,0x4401804,0xc02004,0x1402004,0x2402004,0x4402004,0x40c4308c1302c0701404,0x8821884,0x8c21884,0x9421884,0xa421884] else [0xc421884,0x8c22084,0x9422084,0xa422084,0xc422084,0x60cc328c9322c8721484,0x21806,0x380a01804,0x580a01804,0x980a01804,0x1180a01804,0x580e01804,0x980e01804,0x1180e01804,0x981601804,0x1181601804]) else (if page<3 then [0x1182601804,0x105114250540d02406,0x2388a21884,0x2588a21884,0x2988a21884,0x3188a21884,0x2588e21884,0x2988e21884,0x3188e21884,0x2989621884,0x3189621884,0x318a621884,0x185314a52548d22486,0x22008,0x400a02004,0x600a02004] else (if page<4 then [0xa00a02004,0x1200a02004,0x601002004,0xa01002004,0x1201002004,0xa01802004,0x1201802004,0x1202802004,0x10711c2705c0f02408,0x2408a22084,0x2608a22084,0x2a08a22084,0x3208a22084,0x2609022084,0x2a09022084,0x3209022084] else [0x2a09822084,0x3209822084,0x320a822084,0x18731ca725c8f22488,0x2280a,0x681202808,0xa81202808,0x1281202808,0xa81a02808,0x1281a02808,0x1282a02808,0x681202806,0xa81202806,0x1281202806,0xa81a02806,0x1281a02806]))) else (if page<7 then (if page<6 then [0x1282a02806,0xa81a0480a,0x1281a0480a,0x1282a0480a,0x1282a0680a,0x1090a4190440a01c05,0x109124190440a01c05,0x109124290440a01c05,0x109124290640a01c05,0x109124290641102807,0x109124290641102805,0x2689222888,0x3289222888,0x3289a22888,0x2689222886,0x3289222886] else [0x3289a22886,0x3289a2488a,0x1892a4992448a21c85,0x189324992448a21c85,0x189324a92448a21c85,0x189324a92648a21c85,0x189324a92649122887,0x189324a92649122885,0x2300c,0x700e03004,0x701003004,0xb01c03004,0x1301c03004,0x2708e23084,0x2709023084,0x2b09c23084]) else (if page<8 then [0x3309c23084,0x2380e,0x781203806,0xb81203806,0x1381203806,0xb81e0480e,0x1381e0480e,0x1382e0480e,0xb81e03806,0x1381e03806,0x1382e03806,0x1382e0780e,0x10d0b41d0440e02c05,0x10d1341d0440e02c05,0x10d1342d0440e02c05,0x10d1342d074110380b] else (if page<9 then [0x10d1342d0740e02c05,0x2789223886,0x2b89223886,0x3389223886,0x2b89e2488e,0x3389e2488e,0x338ae2488e,0x2b89e23886,0x3389e23886,0x338ae23886,0x338ae2788e,0x18d2b49d2448e22c85,0x18d3349d2448e22c85,0x18d334ad2448e22c85,0x18d334ad274912388b,0x18d334ad2748e22c85] else [0x24010,0x801204008,0xc01204008,0x1401204008,0xc02004810,0x1402004810,0x1403004810,0xc02004008,0x1402004008,0x1403004008,0x1403008010,0x10f0bc1f0441002c07,0x10f13c1f0441002c07,0x10f13c2f0441002c07,0x10f13c2f07c110400b,0x10f13c2f07c1002c07])))) else (if page<15 then (if page<12 then (if page<11 then [0x2809224088,0x2c09224088,0x3409224088,0x2c0a024890,0x340a024890,0x340b024890,0x2c0a024088,0x340a024088,0x340b024088,0x340b028090,0x18f2bc9f2449022c87,0x18f33c9f2449022c87,0x18f33caf2449022c87,0x18f33caf27c912408b,0x18f33caf27c9022c87,0x24812] else [0x48100380a,0xc8120400e,0x148120400e,0xc8120400a,0x148120400a,0x1483204810,0xc8120380a,0x148120380a,0x1110c4210480f03409,0x111144210480f03409,0x111144310841203c0d,0x111144310841203c09,0x111144310841203409,0x248902388a,0x348922408e,0x348922408a]) else (if page<13 then [0x1912c4a12488f23489,0x191344a12488f23489,0x191344b12849223c8d,0x191344b12849223c89,0x191344b12849223489,0x25014,0x701605004,0x701805004,0xd01c05004,0x1501c05004,0x2709625084,0x2709825084,0x2d09c25084,0x3509c25084,0x25816,0x781a05806] else (if page<14 then [0xd81e06816,0x1581e06816,0xd81a05806,0x1581a05806,0x1583606816,0xd81e05806,0x1581e05806,0x1583607816,0x1583605806,0x1150d41d0641604c05,0x1151541d0641604c05,0x115154350741905813,0x115154350641604c05,0x115154350741604c05,0x2789a25886,0x2d89e26896] else [0x3589e26896,0x2d89a25886,0x3589a25886,0x358b626896,0x2d89e25886,0x3589e25886,0x358b627896,0x358b625886,0x1952d49d2649624c85,0x1953549d2649624c85,0x195354b52749925893,0x195354b52649624c85,0x195354b52749624c85,0x26018,0x801a06008,0xe02006818]))) else (if page<18 then (if page<16 then [0x1602006818,0xe01a06008,0x1601a06008,0x1603806818,0xe02006008,0x1602006008,0x1603808018,0x1603806008,0x1170dc1f0641804c07,0x11715c1f0641804c07,0x11715c3707c1906013,0x11715c370641804c07,0x11715c3707c1804c07,0x2809a26088,0x2e0a026898,0x360a026898] else (if page<17 then [0x2e09a26088,0x3609a26088,0x360b826898,0x2e0a026088,0x360a026088,0x360b828098,0x360b826088,0x1972dc9f2649824c87,0x19735c9f2649824c87,0x19735cb727c9926093,0x19735cb72649824c87,0x19735cb727c9824c87,0x2681a,0x68180580a,0xe81a06016,0x1681a06016] else [0x1681a0600a,0x1683a06818,0xe81a0580a,0x1681a0580a,0x1683a0680a,0x1190e4210681705409,0x119164210681705409,0x119164390841a05c15,0x119164390841a05c09,0x119164390841a05409,0x268982588a,0x2e89a26096,0x3689a26096,0x2e89a2608a,0x3689a2608a,0x2e89a2588a])) else (if page<19 then [0x3689a2588a,0x368ba2688a,0x1992e4a12689725489,0x199364a12689725489,0x199364b92849a25c95,0x199364b92849a25c89,0x199364b92849a25489,0x1b,0x9b,0x200781c,0x1e07014,0x1e0700c,0x3c0781c,0x5c0781c,0x2007014,0x200700c] else (if page<20 then [0x3c0801c,0x5c0801c,0x3c07014,0x5c07014,0x3c0700c,0x5c0700c,0x5c0f01c,0x46c5b0ec1f0741c04c0b,0xa02789c,0x9e27094,0x9e2708c,0xbc2789c,0xdc2789c,0xa027094,0xa02708c,0xbc2809c] else [0xdc2809c,0xbc27094,0xdc27094,0xbc2708c,0xdc2708c,0xdc2f09c,0x66cdb2ec9f2749c24c8b,0x2781e,0x781c0580e,0xf81e07016,0x1781e07016,0xf81e0700e,0x1781e0700e,0x1783e0781c,0x11d1743d0841e0540d,0x2789c2588e]))))) else (if page<31 then (if page<26 then (if page<23 then (if page<22 then [0x2f89e27096,0x3789e27096,0x2f89e2708e,0x3789e2708e,0x378be2789c,0x19d374bd2849e2548d,0x28020,0x801c06010,0x1002007018,0x1802007018,0x1002007010,0x1802007010,0x180400801c,0x11f17c3f0842005c0f,0x2809c26090,0x300a027098] else [0x380a027098,0x300a027090,0x380a027090,0x380c02809c,0x19f37cbf284a025c8f,0x28822,0x1884208820,0x188420881e,0x188420881a,0x1884208812,0x388c2288a0,0x388c22889e,0x388c22889a,0x388c228892,0x29024,0x1902609004]) else (if page<24 then [0x1902809004,0x1902c09004,0x1903409004,0x390a629084,0x390a829084,0x390ac29084,0x390b429084,0x29826,0xd82e0a826,0xb82a09806,0x1982e0a826,0xd82a09806,0x198360a826,0x1982a09806,0xd82e09806,0x198360b826] else (if page<25 then [0x1982e09806,0x1983609806,0x1250d42d0a42608c05,0x125194350b42909823,0x1251942d0a42608c05,0x125194350a42608c05,0x125194350b42608c05,0x2d8ae29886,0x398b62b8a6,0x398ae29886,0x398b629886,0x1a52d4ad2a4a628c85,0x1a5394b52b4a9298a3,0x1a5394ad2a4a628c85,0x1a5394b52a4a628c85,0x1a5394b52b4a628c85] else [0x2a028,0xe0300a828,0xc02a0a008,0x1a0300a828,0xe02a0a008,0x1a0380a828,0x1a02a0a008,0xe0300a008,0x1a0380c028,0x1a0300a008,0x1a0380a008,0x1270dc2f0a42808c07,0x12719c370bc290a023,0x12719c2f0a42808c07,0x12719c370a42808c07,0x12719c370bc2808c07]))) else (if page<28 then (if page<27 then [0x2e0b02a088,0x3a0b82c0a8,0x3a0b02a088,0x3a0b82a088,0x1a72dcaf2a4a828c87,0x1a739cb72bca92a0a3,0x1a739caf2a4a828c87,0x1a739cb72a4a828c87,0x1a739cb72bca828c87,0xc82a0a026,0xe82a0a026,0xa8280980a,0x1a82a0a026,0xc82a0a00a,0x1a8320a828,0xe82a0a00a] else [0x1a83a0a828,0x1a82a0a00a,0xc82a0980a,0x1a8320a826,0xe82a0980a,0x1a83a0a826,0x1a82a0980a,0x1a8320a80a,0x1a83a0a80a,0x1290e4310a82709409,0x1291a4390c42a09c25,0x1291a4310a82709409,0x1291a4390a82709409,0x1291a4390c42a09c09,0x1291a4390c42a09409,0x2b02c]) else (if page<29 then [0xf0300b82c,0x1b0300b82c,0x1b03c0b82c,0x1b03c0c02c,0x12b0ec2f0b42c08c0b,0x12b1ac2f0b42c08c0b,0x12b1ac3b0b42c08c0b,0x12b1ac3b0bc2c08c0b,0x2f0b02b8ac,0x3b0b02b8ac,0x3b0bc2b8ac,0x3b0bc2c0ac,0x1ab2ecaf2b4ac28c8b,0x1ab3acaf2b4ac28c8b,0x1ab3acbb2b4ac28c8b,0x1ab3acbb2bcac28c8b] else (if page<30 then [0x2b82e,0xc82e0b026,0xc82e0b00e,0xf82e0b026,0xb82c0980e,0x1b82e0b026,0xf82e0b00e,0x1b83e0b82c,0x1b82e0b00e,0xc82e0980e,0x1b8320b826,0x1b8320b80e,0xf82e0980e,0x1b83e0b826,0x1b82e0980e,0x1b83e0b80e] else [0x12d0f4310b82b0940d,0x12d1b43d0c42e0ac25,0x12d1b4310b82b0940d,0x12d1b43d0c42e0ac0d,0x12d1b43d0b82b0940d,0x12d1b43d0c42e0940d,0x2f8ae2b0a6,0x2b8ac2988e,0x3b8ae2b0a6,0x2f8ae2b08e,0x3b8be2b8ac,0x3b8ae2b08e,0x2f8ae2988e,0x3b8be2b8a6,0x3b8ae2988e,0x3b8be2b88e])))) else (if page<36 then (if page<33 then (if page<32 then [0x1ad2f4b12b8ab2948d,0x1ad3b4bd2c4ae2aca5,0x1ad3b4b12b8ab2948d,0x1ad3b4bd2c4ae2ac8d,0x1ad3b4bd2b8ab2948d,0x1ad3b4bd2c4ae2948d,0x2c030,0xc8300b028,0xc8300b010,0x1c0320c02c,0xc8300a010,0x1c0320c028,0x1c0320c010,0x100300b028,0xc02c0a010,0x1c0300b028] else [0x100300b010,0x1c0400c02c,0x1c0300b010,0x100300a010,0x1c0400c028,0x1c0300a010,0x1c0400c010,0x12f0fc310c02b09c0f,0x12f1bc3f0c4300ac27,0x12f1bc310c02b09c0f,0x12f1bc3f0c4300ac0f,0x12f1bc3f0c43009c0f,0x12f1bc3f0c02b09c0f,0x300b02b0a8,0x2c0ac2a090,0x3c0b02b0a8]) else (if page<34 then [0x300b02b090,0x3c0c02c0ac,0x3c0b02b090,0x300b02a090,0x3c0c02c0a8,0x3c0b02a090,0x3c0c02c090,0x1af2fcb12c0ab29c8f,0x1af3bcbf2c4b02aca7,0x1af3bcb12c0ab29c8f,0x1af3bcbf2c4b02ac8f,0x1af3bcbf2c4b029c8f,0x1af3bcbf2c0ab29c8f,0x108320c02e,0x108320c02a,0x108320c012] else (if page<35 then [0x1c8420c830,0x108320b82a,0x108320b812,0x1c8420c82e,0x108320a812,0x1c8420c82a,0x1c8420c812,0x1311c4320bc2d0a411,0x2d034,0xf0380d834,0x1d0380d834,0x1d03c0d834,0x1d03c0e034,0x1330ec370d43408c13,0x1331cc370d43408c13,0x1331cc3b0d43408c13] else [0x1331cc3b0dc3408c13,0x2f0b82d8b4,0x3d0b82d8b4,0x3d0bc2d8b4,0x3d0bc2e0b4,0x1b32ecb72d4b428c93,0x1b33ccb72d4b428c93,0x1b33ccbb2d4b428c93,0x1b33ccbb2dcb428c93,0x2d836,0x1d83a0d834,0xf8360d026,0xf8360d016,0x1d83e0d834,0xd83409816,0x1d8360d026]))) else (if page<39 then (if page<37 then [0x1d8360d016,0xe83609816,0x1d83a0d826,0x1d83a0d816,0xf83609816,0x1d83e0d826,0x1d83e0d816,0x1d83609816,0x1350f4390d83309415,0x1351d43d0e4360cc25,0x1351d43d0e4360cc15,0x1351d4390d83309415,0x1351d43d0d83309415,0x1351d43d0e43609415,0x2e8b62d0a6,0x2e8b62d096] else (if page<38 then [0x3d8ba2d8b4,0x2f8b62d0a6,0x2f8b62d096,0x3d8be2d8b4,0x2d8b429896,0x3d8b62d0a6,0x3d8b62d096,0x2e8b629896,0x3d8ba2d8a6,0x3d8ba2d896,0x2f8b629896,0x3d8be2d8a6,0x3d8be2d896,0x3d8b629896,0x1b52f4b92d8b329495,0x1b53d4bd2e4b62cca5] else [0x1b53d4bd2e4b62cc95,0x1b53d4b92d8b329495,0x1b53d4bd2d8b329495,0x1b53d4bd2e4b629495,0x2e038,0xe8380a018,0x1e03a0e028,0x1e03a0e018,0x100380d028,0x100380d018,0x1e0400e034,0xe0340a018,0x1e0380d028,0x1e0380d018,0x100380a018,0x1e0400e028])) else (if page<40 then [0x1e0400e018,0x1e0380a018,0x1370fc390e03309c17,0x1371dc3f0e4380cc27,0x1371dc3f0e4380cc17,0x1371dc390e03309c17,0x1371dc3f0e43809c17,0x1371dc3f0e03309c17,0x2e8b82d0a8,0x2e8b82d098,0x3e0ba2e0b4,0x2e8b82a098,0x3e0ba2e0a8,0x3e0ba2e098,0x300b82d0a8,0x300b82d098] else (if page<41 then [0x3e0c02e0b4,0x2e0b42a098,0x3e0b82d0a8,0x3e0b82d098,0x3e0c02e0a8,0x3e0c02e098,0x3e0b82a098,0x1b72fcb92e0b329c97,0x1b73dcbf2e4b82cca7,0x1b73dcbf2e4b82cc97,0x1b73dcb92e0b329c97,0x1b73dcbf2e4b829c97,0x1b73dcbf2e0b329c97,0x2e83a,0x1083a0e036,0x1083a0e02a] else [0x1083a0e01a,0x1e8420e838,0x1083a0d82a,0x1083a0d81a,0x1e8420e836,0x1083a0a81a,0x1e8420e82a,0x1e8420e81a,0x1391e43a0dc350a419,0x308ba2e0b6,0x308ba2e09a,0x3e8c22e8b8,0x308ba2d89a,0x3e8c22e8b6,0x3e8c22e89a,0x1b93e4ba2dcb52a499])))))) else (if page<63 then (if page<52 then (if page<47 then (if page<44 then (if page<43 then [0x2f03c,0xf83c0d01c,0xf83c0b01c,0x1f03e0f01c,0x1003c0d01c,0x1003c0b01c,0x1f0400f01c,0xf0340b01c,0x1f03c0d01c,0x1f03c0b01c,0x13b1ec3f0f43c0cc2b,0x2f8bc2d09c,0x2f8bc2b09c,0x3f0be2f09c,0x300bc2d09c,0x300bc2b09c] else [0x3f0c02f09c,0x2f0b42b09c,0x3f0bc2d09c,0x3f0bc2b09c,0x1bb3ecbf2f4bc2ccab,0x2f83e,0x1083e0f036,0x1083e0f02e,0x1f8420f83c,0x1083e0d82e,0x1083e0d81e,0x1f8420f836,0x1083e0b81e,0x1f8420f82e,0x1f8420f81e,0x13d1f43e0ec350b41d]) else (if page<45 then [0x308be2f0b6,0x308be2f0ae,0x3f8c22f8bc,0x308be2d8ae,0x308be2d89e,0x3f8c22f8b6,0x308be2b89e,0x3f8c22f8ae,0x3f8c22f89e,0x1bd3f4be2ecb52b49d,0x30040,0x108400f038,0x108400f030,0x200421003c,0x108400e030,0x108400e020] else (if page<46 then [0x2004210038,0x108400c020,0x2004210030,0x2004210020,0x13f1fc400ec370bc1f,0x308c02f0b8,0x308c02f0b0,0x400c2300bc,0x308c02e0b0,0x308c02e0a0,0x400c2300b8,0x308c02c0a0,0x400c2300b0,0x400c2300a0,0x1bf3fcc02ecb72bc9f,0x41] else [0xc1,0x421003e,0x421003a,0x4210032,0x4210022,0x8210840,0x420f83a,0x420f832,0x420f822,0x821083e,0x420e832,0x420e822,0x821083a,0x420c822,0x8210832,0x504811083f0f4390c421]))) else (if page<49 then (if page<48 then [0xc2300be,0xc2300ba,0xc2300a2,0x102308c0,0xc22f8ba,0xc22f8a2,0x102308be,0xc22e8a2,0x102308ba,0x102308a2,0x70501308bf2f4b92c4a1,0x31044,0x1904611004,0x1904811004,0x1904c11004,0x1905411004] else [0x390c631084,0x390c831084,0x390cc31084,0x390d431084,0x31846,0x1584e12846,0x1984e12846,0x1384a11806,0x1985612846,0x1584a11806,0x1984a11806,0x1985613846,0x1584e11806,0x1984e11806,0x1985611806,0x145194551344911843]) else (if page<50 then [0x1451544d1244610c05,0x1451944d1244610c05,0x145194551244610c05,0x145194551344610c05,0x358ce328c6,0x398ce328c6,0x338ca31886,0x398d6328c6,0x358ca31886,0x398ca31886,0x398d6338c6,0x358ce31886,0x398ce31886,0x398d631886,0x1c5394d5334c9318c3,0x1c5354cd324c630c85] else (if page<51 then [0x1c5394cd324c630c85,0x1c5394d5324c630c85,0x1c5394d5334c630c85,0x32048,0x1605012848,0x1a05012848,0x1404a12008,0x1a05812848,0x1604a12008,0x1a04a12008,0x1a05814048,0x1605012008,0x1a05012008,0x1a05812008,0x14719c5713c4912043,0x14715c4f1244810c07] else [0x14719c4f1244810c07,0x14719c571244810c07,0x14719c5713c4810c07,0x360d0328c8,0x3a0d0328c8,0x340ca32088,0x3a0d8328c8,0x360ca32088,0x3a0ca32088,0x3a0d8340c8,0x360d032088,0x3a0d032088,0x3a0d832088,0x1c739cd733cc9320c3,0x1c735ccf324c830c87,0x1c739ccf324c830c87])))) else (if page<57 then (if page<54 then (if page<53 then [0x1c739cd7324c830c87,0x1c739cd733cc830c87,0x3284a,0x1484a12046,0x1684a12046,0x1a84a12046,0x128481180a,0x1a85212848,0x1484a1200a,0x1a85a12848,0x1684a1200a,0x1a84a1200a,0x1a85212846,0x1484a1180a,0x1a85a12846,0x1684a1180a] else [0x1a84a1180a,0x1a8521280a,0x1a85a1280a,0x1491a4591444a11c45,0x149164511284711409,0x1491a4511284711409,0x1491a4591284711409,0x1491a4591444a11c09,0x1491a4591444a11409,0x348ca320c6,0x368ca320c6,0x3a8ca320c6,0x328c83188a,0x3a8d2328c8,0x348ca3208a,0x3a8da328c8]) else (if page<55 then [0x368ca3208a,0x3a8ca3208a,0x3a8d2328c6,0x348ca3188a,0x3a8da328c6,0x368ca3188a,0x3a8ca3188a,0x3a8d23288a,0x3a8da3288a,0x1c93a4d9344ca31cc5,0x1c9364d1328c731489,0x1c93a4d1328c731489,0x1c93a4d9328c731489,0x1c93a4d9344ca31c89,0x1c93a4d9344ca31489,0x3304c] else (if page<56 then [0x170501384c,0x1b0501384c,0x1b05c1384c,0x1b05c1404c,0x14b16c4f1344c10c0b,0x14b1ac4f1344c10c0b,0x14b1ac5b1344c10c0b,0x14b1ac5b13c4c10c0b,0x370d0338cc,0x3b0d0338cc,0x3b0dc338cc,0x3b0dc340cc,0x1cb36ccf334cc30c8b,0x1cb3accf334cc30c8b,0x1cb3acdb334cc30c8b,0x1cb3acdb33ccc30c8b] else [0x3384e,0x1484e1300e,0x1784e13046,0x1b84e13046,0x1384c1180e,0x1b85e1384c,0x1784e1300e,0x1b84e1300e,0x1b85213846,0x1484e1180e,0x1b8521380e,0x1b85e13846,0x1784e1180e,0x1b84e1180e,0x1b85e1380e,0x14d1b45d1444e12c45]))) else (if page<60 then (if page<58 then [0x14d174511384b1140d,0x14d1b4511384b1140d,0x14d1b45d1444e12c0d,0x14d1b45d1384b1140d,0x14d1b45d1444e1140d,0x378ce330c6,0x3b8ce330c6,0x338cc3188e,0x3b8de338cc,0x378ce3308e,0x3b8ce3308e,0x3b8d2338c6,0x348ce3188e,0x3b8de338c6,0x378ce3188e,0x3b8ce3188e] else (if page<59 then [0x3b8de3388e,0x1cd3b4dd344ce32cc5,0x1cd374d1338cb3148d,0x1cd3b4d1338cb3148d,0x1cd3b4dd344ce32c8d,0x1cd3b4dd338cb3148d,0x1cd3b4dd344ce3148d,0x34050,0x1485013048,0x1c0521404c,0x1485013010,0x1c05214048,0x1485012010,0x1c05214010,0x1805013048,0x1c05013048] else [0x1404c12010,0x1c0601404c,0x1805013010,0x1c05013010,0x1c06014048,0x1805012010,0x1c05012010,0x1c06014010,0x14f1bc5f1445012c47,0x14f17c511404b11c0f,0x14f1bc511404b11c0f,0x14f1bc5f1445012c0f,0x14f1bc5f1445011c0f,0x14f1bc5f1404b11c0f,0x348d032090,0x380d0330c8])) else (if page<61 then [0x3c0d0330c8,0x340cc32090,0x3c0e0340cc,0x380d033090,0x3c0d033090,0x3c0e0340c8,0x380d032090,0x3c0d032090,0x3c0e034090,0x1cf3bcdf344d032cc7,0x1cf37cd1340cb31c8f,0x1cf3bcd1340cb31c8f,0x1cf3bcdf344d032c8f,0x1cf3bcdf344d031c8f,0x1cf3bcdf340cb31c8f,0x34852] else (if page<62 then [0x188521404e,0x188521404a,0x1c86214850,0x1885214012,0x188521384a,0x1c8621484e,0x1885213812,0x1c8621484a,0x1885212812,0x1c86214812,0x1511c45213c4d12411,0x388d2340ce,0x388d2340ca,0x3c8e2348d0,0x388d234092,0x388d2338ca] else [0x3c8e2348ce,0x388d233892,0x3c8e2348ca,0x388d232892,0x3c8e234892,0x1d13c4d233ccd32491,0x35054,0x1705815854,0x1d05815854,0x1d05c15854,0x1d05c16054,0x15316c571545410c13,0x1531cc571545410c13,0x1531cc5b1545410c13,0x1531cc5b15c5410c13,0x370d8358d4]))))) else (if page<73 then (if page<68 then (if page<65 then (if page<64 then [0x3d0d8358d4,0x3d0dc358d4,0x3d0dc360d4,0x1d336cd7354d430c93,0x1d33ccd7354d430c93,0x1d33ccdb354d430c93,0x1d33ccdb35cd430c93,0x35856,0x1d85a15854,0x1685615016,0x1785615046,0x1d85e15854,0x1785615016,0x1d85615046,0x1585411816,0x1d85615016] else [0x1d85a15846,0x1685611816,0x1d85a15816,0x1d85e15846,0x1785611816,0x1d85e15816,0x1d85611816,0x1551d45d1645614c45,0x155174591585311415,0x1551d45d1645614c15,0x1551d4591585311415,0x1551d45d1585311415,0x1551d45d1645611415,0x378d6350c6,0x3d8de358d4,0x378d635096]) else (if page<66 then [0x3d8d6350c6,0x358d431896,0x3d8d635096,0x3d8da358c6,0x368d631896,0x3d8de358c6,0x378d631896,0x3d8de35896,0x3d8d631896,0x1d53d4dd364d634cc5,0x1d5374d9358d331495,0x1d53d4dd364d634c95,0x1d53d4d9358d331495,0x1d53d4dd358d331495,0x1d53d4dd364d631495,0x36058] else (if page<67 then [0x1685815048,0x1e05a16054,0x1685815018,0x1e05a16048,0x1685812018,0x1e05a16018,0x1805815048,0x1e06016054,0x1805815018,0x1e05815048,0x1605412018,0x1e05815018,0x1e06016048,0x1805812018,0x1e06016018,0x1e05812018] else [0x1571dc5f1645814c47,0x15717c591605311c17,0x1571dc5f1645814c17,0x1571dc591605311c17,0x1571dc5f1645811c17,0x1571dc5f1605311c17,0x368d8350c8,0x3e0da360c8,0x3e0da36098,0x380d8350c8,0x3e0e0360d4,0x380d835098,0x3e0d8350c8,0x360d432098,0x3e0d835098,0x3e0e0360c8]))) else (if page<70 then (if page<69 then [0x380d832098,0x3e0e036098,0x3e0d832098,0x1d73dcdf364d834cc7,0x1d737cd9360d331c97,0x1d73dcdf364d834c97,0x1d73dcd9360d331c97,0x1d73dcdf364d831c97,0x1d73dcdf360d331c97,0x3685a,0x1885a16056,0x1885a1604a,0x1e86216858,0x1885a1601a,0x1885a1584a,0x1e86216856] else [0x1885a1581a,0x1e8621684a,0x1885a1281a,0x1e8621681a,0x1591e45a15c5512419,0x388da360d6,0x388da360ca,0x3e8e2368d8,0x388da3609a,0x388da358ca,0x3e8e2368d6,0x388da3589a,0x3e8e2368ca,0x388da3289a,0x3e8e23689a,0x1d93e4da35cd532499]) else (if page<71 then [0x3705c,0x1785c1501c,0x1785c1301c,0x1f05e1701c,0x1805c1501c,0x1805c1301c,0x1f0601701c,0x170541301c,0x1f05c1501c,0x1f05c1301c,0x15b1ec5f1745c14c4b,0x378dc3509c,0x378dc3309c,0x3f0de3709c,0x380dc3509c,0x380dc3309c] else (if page<72 then [0x3f0e03709c,0x370d43309c,0x3f0dc3509c,0x3f0dc3309c,0x1db3ecdf374dc34ccb,0x3785e,0x1885e17056,0x1885e1704e,0x1f8621785c,0x1885e1584e,0x1f86217856,0x1885e1581e,0x1f8621784e,0x1885e1381e,0x1f8621781e,0x15d1f45e16c551341d] else [0x388de370d6,0x388de370ce,0x3f8e2378dc,0x388de358ce,0x3f8e2378d6,0x388de3589e,0x3f8e2378ce,0x388de3389e,0x3f8e23789e,0x3f8de358ce,0x1dd3f4de36cd53349d,0x38060,0x1886017058,0x1886017050,0x200621805c,0x1886016050])))) else (if page<78 then (if page<75 then (if page<74 then [0x2006218058,0x1886016020,0x2006218050,0x1886014020,0x2006218020,0x15f1fc6016c5713c1f,0x388e0370d8,0x388e0370d0,0x400e2380dc,0x388e0360d0,0x400e2380d8,0x388e0360a0,0x400e2380d0,0x388e0340a0,0x400e2380a0,0x1df3fce036cd733c9f] else [0x61,0xe1,0x621805e,0x621805a,0x6218052,0x8218860,0x6218022,0x621785a,0x6217852,0x821885e,0x6217822,0x6216852,0x821885a,0x6216822,0x8218852,0x6214822]) else (if page<76 then [0x8218822,0x584811885f1745914421,0xe2380de,0xe2380da,0xe2380d2,0x102388e0,0xe2380a2,0xe2378da,0xe2378d2,0x102388de,0xe2378a2,0xe2368d2,0x102388da,0xe2368a2,0x102388d2,0xe2348a2] else (if page<77 then [0x78501388df374d9344a1,0x63,0xe3,0x6819864,0x6c19864,0x7419864,0x6619044,0x6619024,0x6c1a064,0x741a064,0x6819044,0x6819024,0x741b064,0x6c19044,0x6c19024,0x7419044] else [0x7419024,0x58c731ac671946410c23,0xe8398e4,0xec398e4,0xf4398e4,0xe6390c4,0xe6390a4,0xec3a0e4,0xf43a0e4,0xe8390c4,0xe8390a4,0xf43b0e4,0xec390c4,0xec390a4,0xf4390c4,0xf4390a4]))) else (if page<81 then (if page<79 then [0x78cf33ace7394e430ca3,0x39866,0x1b86a19864,0x1d86a19864,0x1a86619046,0x1a86619026,0x1d86e19864,0x1b86619046,0x1b86619026,0x1d86619046,0x1d86619026,0x1986411826,0x1651d46d1a46611425,0x3b8ea398e4,0x3d8ea398e4,0x3a8e6390c6] else (if page<80 then [0x3a8e6390a6,0x3d8ee398e4,0x3b8e6390c6,0x3b8e6390a6,0x3d8e6390c6,0x3d8e6390a6,0x398e4318a6,0x1e53d4ed3a4e6314a5,0x3a068,0x1c06a1a064,0x1e06a1a064,0x1a86819048,0x1a86819028,0x1e0701a064,0x1c06819048,0x1c06819028] else [0x1e06819048,0x1e06819028,0x1a06412028,0x1671dc6f1a46811c27,0x3c0ea3a0e4,0x3e0ea3a0e4,0x3a8e8390c8,0x3a8e8390a8,0x3e0f03a0e4,0x3c0e8390c8,0x3c0e8390a8,0x3e0e8390c8,0x3e0e8390a8,0x3a0e4320a8,0x1e73dcef3a4e831ca7,0x3a86a])) else (if page<82 then [0x1e8721a868,0x1c86a1a04a,0x1c86a1a02a,0x1e86a1a04a,0x1e86a1a02a,0x1a8681282a,0x1e8721a866,0x1c86a1984a,0x1c86a1982a,0x1e86a1984a,0x1e86a1982a,0x1a8661282a,0x1e8721a84a,0x1e8721a82a,0x1c86a1282a,0x1e86a1282a] else (if page<83 then [0x1691e4711a86719449,0x1691e4711a86719429,0x1691c46a19c6512429,0x1691e46a19c6512429,0x1691e4711a86712429,0x1691e4711a86512429,0x3e8f23a8e8,0x3c8ea3a0ca,0x3e8ea3a0ca,0x3e8f23a8e6,0x3c8ea398ca,0x3e8ea398ca,0x3e8f23a8ca,0x1e93e4f13a8e7394c9,0x1e93e4f13a8e7394a9,0x1e93c4ea39ce5324a9] else [0x1e93e4ea39ce5324a9,0x1e93e4f13a8e7324a9,0x1e93e4f13a8e5324a9,0x3b06c,0x1c06e1b064,0x1f06e1b064,0x1b86c1904c,0x1b86c1902c,0x1f0701b064,0x1c06c1904c,0x1c06c1902c,0x1f06c1904c,0x1f06c1902c,0x1b0641302c,0x16b1ec6f1b46c12c2b,0x3c0ee3b0e4]))))))) else (if page<126 then (if page<105 then (if page<94 then (if page<89 then (if page<86 then (if page<85 then [0x3f0ee3b0e4,0x3b8ec390cc,0x3b8ec390ac,0x3f0f03b0e4,0x3c0ec390cc,0x3c0ec390ac,0x3f0ec390cc,0x3f0ec390ac,0x3b0e4330ac,0x1eb3ecef3b4ec32cab,0x3b86e,0x1f8721b86c,0x1c86e1b04e,0x1c86e1b02e,0x1f86e1b04e,0x1f86e1b02e] else [0x1b86c1382e,0x1f8721b866,0x1c86e1984e,0x1c86e1982e,0x1f8721b84e,0x1f8721b82e,0x1c86e1382e,0x1f86e1984e,0x1f86e1982e,0x1b8661382e,0x1f86e1382e,0x16d1f4711b86b1944d,0x16d1f4711b86b1942d,0x16d1c46e1ac651342d,0x16d1f4711b86b1342d,0x16d1f46e1ac651342d]) else (if page<87 then [0x16d1f4711b8651342d,0x3f8f23b8ec,0x3c8ee3b0ce,0x3c8ee3b0ae,0x3f8ee3b0ce,0x3f8ee3b0ae,0x3b8ec338ae,0x3f8f23b8e6,0x3c8ee398ce,0x3c8ee398ae,0x3f8f23b8ce,0x3f8f23b8ae,0x3c8ee338ae,0x3f8ee398ce,0x3f8ee398ae,0x3b8e6338ae] else (if page<88 then [0x3f8ee338ae,0x1ed3f4f13b8eb394cd,0x1ed3f4f13b8eb394ad,0x1ed3c4ee3ace5334ad,0x1ed3f4ee3ace5334ad,0x1ed3f4f13b8e5334ad,0x3c070,0x200721c06c,0x1c8701b050,0x1c8701b030,0x200721c068,0x1c8701a050,0x1c8701a030,0x200721c050,0x200721c030,0x1c87014030] else [0x200701b050,0x200701b030,0x1c06c14030,0x200701a050,0x200701a030,0x1c06814030,0x2007014030,0x16f1fc711c06b19c4f,0x16f1fc711c06b19c2f,0x16f1c4701ac6713c2f,0x16f1fc711c06b13c2f,0x16f1fc711c06713c2f,0x16f1fc701ac6713c2f,0x400f23c0ec,0x3c8f03b0d0,0x3c8f03b0b0]))) else (if page<91 then (if page<90 then [0x400f23c0e8,0x3c8f03a0d0,0x3c8f03a0b0,0x400f23c0d0,0x400f23c0b0,0x3c8f0340b0,0x400f03b0d0,0x400f03b0b0,0x3c0ec340b0,0x400f03a0d0,0x400f03a0b0,0x3c0e8340b0,0x400f0340b0,0x1ef3fcf13c0eb39ccf,0x1ef3fcf13c0eb39caf,0x1ef3c4f03ace733caf] else [0x1ef3fcf13c0eb33caf,0x1ef3fcf13c0e733caf,0x1ef3fcf03ace733caf,0x3c872,0x1c8701b86a,0x1c8701b852,0x1c8701b832,0x1c8701a852,0x1c8701a832,0x1c86e1a852,0x1c86e1a832,0x1c86e14832,0x1c86a14832,0x171204721bc6d1a451,0x171204721bc6d1a431,0x171204721bc6d14431]) else (if page<92 then [0x171204721bc6914431,0x171204721b46914431,0x3c8f03b8ea,0x3c8f03b8d2,0x3c8f03a8d2,0x3c8ee3a8d2,0x1f1404f23bced3a4d1,0x1f1404f23bced3a4b1,0x1f1404f23bced344b1,0x1f1404f23bce9344b1,0x1f1404f23b4e9344b1,0x3d074,0x1e0761d064,0x1f0761d064,0x1d87419054,0x1d87419034] else (if page<93 then [0x1f0781d064,0x1e07419054,0x1e07419034,0x1f07419054,0x1f07419034,0x1d06415034,0x1731ec771d47414c33,0x3e0f63d0e4,0x3f0f63d0e4,0x3d8f4390d4,0x3d8f4390b4,0x3f0f83d0e4,0x3e0f4390d4,0x3e0f4390b4,0x3f0f4390d4,0x3f0f4390b4] else [0x3d0e4350b4,0x1f33ecf73d4f434cb3,0x3d876,0x1f87a1d874,0x1e8761d056,0x1e8761d036,0x1f8761d056,0x1f8761d036,0x1d87415836,0x1f87a1d866,0x1f87a1d856,0x1f87a1d836,0x1e87619856,0x1e87619836,0x1e87615836,0x1f87619856])))) else (if page<99 then (if page<96 then (if page<95 then [0x1f87619836,0x1f87615836,0x1d86615836,0x1751f4791d87319455,0x1751f4791d87319435,0x1751f4791d87315435,0x1751e4761cc6515435,0x1751f4761cc6515435,0x1751f4791d86515435,0x3f8fa3d8f4,0x3e8f63d0d6,0x3e8f63d0b6,0x3f8f63d0d6,0x3f8f63d0b6,0x3d8f4358b6,0x3f8fa3d8e6] else [0x3f8fa3d8d6,0x3f8fa3d8b6,0x3e8f6398d6,0x3e8f6398b6,0x3e8f6358b6,0x3f8f6398d6,0x3f8f6398b6,0x3f8f6358b6,0x3d8e6358b6,0x1f53f4f93d8f3394d5,0x1f53f4f93d8f3394b5,0x1f53f4f93d8f3354b5,0x1f53e4f63cce5354b5,0x1f53f4f63cce5354b5,0x1f53f4f93d8e5354b5,0x3e078]) else (if page<97 then [0x2007a1e074,0x1e8781d058,0x1e8781d038,0x2007a1e068,0x2007a1e058,0x2007a1e038,0x1e8781a058,0x1e8781a038,0x1e87816038,0x200781d058,0x200781d038,0x1e07416038,0x200781a058,0x200781a038,0x2007816038,0x1e06816038] else (if page<98 then [0x1771fc791e07319c57,0x1771fc791e07319c37,0x1771fc791e07315c37,0x1771e4781cc6715c37,0x1771fc791e06715c37,0x1771fc781cc6715c37,0x400fa3e0f4,0x3e8f83d0d8,0x3e8f83d0b8,0x400fa3e0e8,0x400fa3e0d8,0x400fa3e0b8,0x3e8f83a0d8,0x3e8f83a0b8,0x3e8f8360b8,0x400f83d0d8] else [0x400f83d0b8,0x3e0f4360b8,0x400f83a0d8,0x400f83a0b8,0x400f8360b8,0x3e0e8360b8,0x1f73fcf93e0f339cd7,0x1f73fcf93e0f339cb7,0x1f73fcf93e0f335cb7,0x1f73e4f83cce735cb7,0x1f73fcf93e0e735cb7,0x1f73fcf83cce735cb7,0x3e87a,0x1e8781d86a,0x1e8781d85a,0x1e8781d83a]))) else (if page<102 then (if page<100 then [0x1e8781a85a,0x1e8781a83a,0x1e8781683a,0x1e8761a85a,0x1e8761a83a,0x1e8761683a,0x1e86a1683a,0x1792047a1dc751a459,0x1792047a1dc751a439,0x1792047a1dc7516439,0x1792047a1dc6916439,0x1792047a1d46916439,0x3e8f83d8ea,0x3e8f83d8da,0x3e8f83d8ba,0x3e8f83a8da] else (if page<101 then [0x3e8f83a8ba,0x3e8f8368ba,0x3e8f63a8da,0x3e8f63a8ba,0x3e8f6368ba,0x3e8ea368ba,0x1f9404fa3dcf53a4d9,0x1f9404fa3dcf53a4b9,0x1f9404fa3dcf5364b9,0x1f9404fa3dce9364b9,0x1f9404fa3d4e9364b9,0x3f07c,0x2007e1f074,0x2007e1f06c,0x2007e1f05c,0x2007e1f03c] else [0x1f87c1d05c,0x1f87c1d03c,0x1f87c1b05c,0x1f87c1b03c,0x2007c1d05c,0x2007c1d03c,0x2007c1b05c,0x2007c1b03c,0x17b1fc7d1f0731ac5b,0x17b1fc7d1f0731ac3b,0x17b1fc7d1f07316c3b,0x17b1fc7d1f06b16c3b,0x17b1f47c1cc6b16c3b,0x17b1fc7c1cc6b16c3b,0x400fe3f0f4,0x400fe3f0ec])) else (if page<103 then [0x400fe3f0dc,0x400fe3f0bc,0x3f8fc3d0dc,0x3f8fc3d0bc,0x3f8fc3b0dc,0x3f8fc3b0bc,0x400fc3d0dc,0x400fc3d0bc,0x400fc3b0dc,0x400fc3b0bc,0x1fb3fcfd3f0f33acdb,0x1fb3fcfd3f0f33acbb,0x1fb3fcfd3f0f336cbb,0x1fb3fcfd3f0eb36cbb,0x1fb3f4fc3cceb36cbb,0x1fb3fcfc3cceb36cbb] else (if page<104 then [0x3f87e,0x1f87c1d86e,0x1f87c1d85e,0x1f87c1d83e,0x1f87c1b85e,0x1f87c1b83e,0x1f87c1783e,0x1f8761b85e,0x1f8761b83e,0x1f8761783e,0x1f86e1783e,0x17d2047e1ec751b45d,0x17d2047e1ec751b43d,0x17d2047e1ec751743d,0x17d2047e1ec6d1743d,0x17d2047e1d46d1743d] else [0x3f8fc3d8ee,0x3f8fc3d8de,0x3f8fc3d8be,0x3f8fc3b8de,0x3f8fc3b8be,0x3f8fc378be,0x3f8f63b8de,0x3f8f63b8be,0x3f8f6378be,0x3f8ee378be,0x1fd404fe3ecf53b4dd,0x1fd404fe3ecf53b4bd,0x1fd404fe3ecf5374bd,0x1fd404fe3eced374bd,0x1fd3f8fb3d4ed374bd,0x1fd404fe3d4ed374bd]))))) else (if page<115 then (if page<110 then (if page<107 then (if page<106 then [0x40080,0x2007c1e070,0x2007c1e060,0x2007c1e040,0x2007c1c060,0x2007c1c040,0x2007c18040,0x200781c060,0x200781c040,0x2007818040,0x2007018040,0x17f204801ec771bc5f,0x17f204801ec771bc3f,0x17f204801ec7717c3f,0x17f204801ec6f17c3f,0x17f204801dc6f17c3f] else [0x400fc3e0f0,0x400fc3e0e0,0x400fc3e0c0,0x400fc3c0e0,0x400fc3c0c0,0x400fc380c0,0x400f83c0e0,0x400f83c0c0,0x400f8380c0,0x400f0380c0,0x1ff405003ecf73bcdf,0x1ff405003ecf73bcbf,0x1ff405003ecf737cbf,0x1ff405003ecef37cbf,0x1ff405003dcef37cbf,0x40882]) else (if page<108 then [0x2088018842,0x2087e18842,0x2087a18842,0x2087218842,0x40900388c2,0x408fe388c2,0x408fa388c2,0x408f2388c2,0x80d04,0x81a04,0x81d04,0x82a08,0x82d04,0x83a0c,0x83d04,0x84a10] else (if page<109 then [0x84d04,0x85a14,0x85d04,0x86a18,0x81506,0x81d06,0x82d06,0x83d06,0x84d06,0x85d06,0x80d08,0x82508,0x82d08,0x83d08,0x84d08,0x85d08] else [0x8150a,0x8250a,0x82d0a,0x83d0a,0x84d0a,0x85d0a,0x8150e,0x81d0e,0x8350e,0x83d0e,0x84d0e,0x85d0e,0x80d10,0x82510,0x83510,0x83d10]))) else (if page<112 then (if page<111 then [0x84d10,0x85d10,0x81512,0x82512,0x83512,0x83d12,0x84d12,0x85d12,0x81516,0x81d16,0x82d16,0x84516,0x84d16,0x85d16,0x80d18,0x82518] else [0x82d18,0x84518,0x84d18,0x85d18,0x8151a,0x8251a,0x82d1a,0x8451a,0x84d1a,0x85d1a,0x80d1c,0x81d1c,0x8351c,0x8451c,0x84d1c,0x85d1c]) else (if page<113 then [0x8151e,0x81d1e,0x8351e,0x8451e,0x84d1e,0x85d1e,0x80d20,0x82520,0x83520,0x84520,0x84d20,0x85d20,0x81526,0x81d26,0x82d26,0x83d26] else (if page<114 then [0x85526,0x85d26,0x80d28,0x82528,0x82d28,0x83d28,0x85528,0x85d28,0x8152a,0x8252a,0x82d2a,0x83d2a,0x8552a,0x85d2a,0x80d2c,0x81d2c] else [0x8352c,0x83d2c,0x8552c,0x85d2c,0x8152e,0x81d2e,0x8352e,0x83d2e,0x8552e,0x85d2e,0x80d30,0x82530,0x83530,0x83d30,0x85530,0x85d30])))) else (if page<120 then (if page<117 then (if page<116 then [0x81532,0x82532,0x83532,0x83d32,0x85532,0x85d32,0x80d34,0x81d34,0x82d34,0x84534,0x85534,0x85d34,0x81536,0x81d36,0x82d36,0x84536] else [0x85536,0x85d36,0x80d38,0x82538,0x82d38,0x84538,0x85538,0x85d38,0x8153a,0x82d3a,0x8453a,0x8553a,0x85d3a,0x80d3c,0x81d3c,0x8353c]) else (if page<118 then [0x8453c,0x8553c,0x85d3c,0x8153e,0x81d3e,0x8353e,0x8453e,0x8553e,0x85d3e,0x80d40,0x82540,0x83540,0x84540,0x85540,0x85d40,0x81542] else (if page<119 then [0x82542,0x83542,0x84542,0x85542,0x85d42,0x81546,0x81d46,0x82d46,0x83d46,0x84d46,0x86546,0x80d48,0x82548,0x82d48,0x83d48,0x84d48] else [0x86548,0x8154a,0x8254a,0x82d4a,0x83d4a,0x84d4a,0x8654a,0x80d4c,0x81d4c,0x8354c,0x83d4c,0x84d4c,0x8654c,0x8154e,0x81d4e,0x8354e]))) else (if page<123 then (if page<121 then [0x83d4e,0x84d4e,0x8654e,0x80d50,0x82550,0x83550,0x83d50,0x84d50,0x86550,0x81552,0x82552,0x83552,0x84d52,0x86552,0x80d54,0x81d54] else (if page<122 then [0x82d54,0x84554,0x84d54,0x86554,0x81556,0x81d56,0x82d56,0x84556,0x84d56,0x86556,0x80d58,0x82558,0x82d58,0x84558,0x84d58,0x86558] else [0x8155a,0x8255a,0x82d5a,0x8455a,0x84d5a,0x8655a,0x80d5c,0x81d5c,0x8355c,0x8455c,0x84d5c,0x8655c,0x8155e,0x81d5e,0x8355e,0x8455e])) else (if page<124 then [0x84d5e,0x8655e,0x80d60,0x82560,0x83560,0x84560,0x84d60,0x86560,0x81562,0x82562,0x83562,0x84562,0x84d62,0x86562,0x80d64,0x81d64] else (if page<125 then [0x82d64,0x83d64,0x85564,0x86564,0x81566,0x81d66,0x82d66,0x83d66,0x85566,0x86566,0x80d68,0x82568,0x82d68,0x83d68,0x85568,0x86568] else [0x8156a,0x8256a,0x82d6a,0x83d6a,0x8556a,0x8656a,0x80d6c,0x81d6c,0x8356c,0x83d6c,0x8556c,0x8656c,0x8156e,0x81d6e,0x8356e,0x83d6e])))))) else (if page<147 then (if page<136 then (if page<131 then (if page<128 then (if page<127 then [0x8556e,0x8656e,0x80d70,0x82570,0x83570,0x83d70,0x85570,0x86570,0x81572,0x82572,0x83572,0x83d72,0x85572,0x86572,0x80d74,0x81d74] else [0x82d74,0x84574,0x85574,0x86574,0x81576,0x81d76,0x82d76,0x84576,0x85576,0x86576,0x80d78,0x82578,0x82d78,0x84578,0x85578,0x86578]) else (if page<129 then [0x8157a,0x8257a,0x82d7a,0x8457a,0x8557a,0x8657a,0x80d7c,0x81d7c,0x8357c,0x8457c,0x8557c,0x8657c,0x8157e,0x81d7e,0x8357e,0x8457e] else (if page<130 then [0x8557e,0x8657e,0x80d80,0x82580,0x83580,0x84580,0x85580,0x86580,0x86d84,0x87a1c,0x87d84,0x88a20,0x88d84,0x89a24,0x89d84,0x8aa28] else [0x8ad84,0x8ba2c,0x8bd84,0x8ca30,0x87586,0x87d86,0x88d86,0x89d86,0x8ad86,0x8bd86,0x86d88,0x88588,0x88d88,0x89d88,0x8ad88,0x8bd88]))) else (if page<133 then (if page<132 then [0x8758a,0x8858a,0x88d8a,0x89d8a,0x8ad8a,0x8bd8a,0x8758e,0x87d8e,0x8958e,0x89d8e,0x8ad8e,0x8bd8e,0x86d90,0x88590,0x89590,0x89d90] else [0x8ad90,0x8bd90,0x87592,0x88592,0x89592,0x89d92,0x8ad92,0x8bd92,0x87596,0x87d96,0x88d96,0x8a596,0x8ad96,0x8bd96,0x86d98,0x88598]) else (if page<134 then [0x88d98,0x8a598,0x8ad98,0x8bd98,0x8759a,0x8859a,0x88d9a,0x8a59a,0x8ad9a,0x8bd9a,0x86d9c,0x87d9c,0x8959c,0x8a59c,0x8ad9c,0x8bd9c] else (if page<135 then [0x8759e,0x87d9e,0x8959e,0x8a59e,0x8ad9e,0x8bd9e,0x86da0,0x885a0,0x895a0,0x8a5a0,0x8ada0,0x8bda0,0x875a6,0x87da6,0x88da6,0x89da6] else [0x8b5a6,0x8bda6,0x86da8,0x885a8,0x88da8,0x89da8,0x8b5a8,0x8bda8,0x86dac,0x87dac,0x895ac,0x89dac,0x8b5ac,0x8bdac,0x875ae,0x87dae])))) else (if page<141 then (if page<138 then (if page<137 then [0x895ae,0x89dae,0x8b5ae,0x8bdae,0x86db0,0x885b0,0x895b0,0x89db0,0x8b5b0,0x8bdb0,0x86db4,0x87db4,0x88db4,0x8a5b4,0x8b5b4,0x8bdb4] else [0x875b6,0x87db6,0x88db6,0x8a5b6,0x8b5b6,0x8bdb6,0x86db8,0x885b8,0x88db8,0x8a5b8,0x8b5b8,0x8bdb8,0x885ba,0x88dba,0x8a5ba,0x8b5ba]) else (if page<139 then [0x8bdba,0x86dbc,0x87dbc,0x895bc,0x8a5bc,0x8b5bc,0x8bdbc,0x875be,0x87dbe,0x895be,0x8a5be,0x8b5be,0x8bdbe,0x86dc0,0x885c0,0x895c0] else (if page<140 then [0x8a5c0,0x8b5c0,0x8bdc0,0x875c2,0x885c2,0x895c2,0x8a5c2,0x8b5c2,0x8bdc2,0x875c6,0x87dc6,0x88dc6,0x89dc6,0x8adc6,0x8c5c6,0x86dc8] else [0x885c8,0x88dc8,0x89dc8,0x8adc8,0x8c5c8,0x875ca,0x885ca,0x88dca,0x89dca,0x8adca,0x8c5ca,0x86dcc,0x87dcc,0x895cc,0x89dcc,0x8adcc]))) else (if page<144 then (if page<142 then [0x8c5cc,0x875ce,0x87dce,0x895ce,0x89dce,0x8adce,0x8c5ce,0x86dd0,0x885d0,0x895d0,0x89dd0,0x8add0,0x8c5d0,0x875d2,0x885d2,0x895d2] else (if page<143 then [0x89dd2,0x8add2,0x86dd4,0x87dd4,0x88dd4,0x8a5d4,0x8add4,0x8c5d4,0x875d6,0x87dd6,0x88dd6,0x8a5d6,0x8add6,0x8c5d6,0x86dd8,0x885d8] else [0x88dd8,0x8a5d8,0x8add8,0x8c5d8,0x885da,0x88dda,0x8a5da,0x8adda,0x86ddc,0x87ddc,0x895dc,0x8a5dc,0x8addc,0x8c5dc,0x875de,0x87dde])) else (if page<145 then [0x895de,0x8a5de,0x8adde,0x8c5de,0x86de0,0x885e0,0x895e0,0x8a5e0,0x8ade0,0x8c5e0,0x875e2,0x885e2,0x895e2,0x8a5e2,0x8ade2,0x8c5e2] else (if page<146 then [0x86de4,0x87de4,0x88de4,0x89de4,0x8b5e4,0x8c5e4,0x87de6,0x88de6,0x89de6,0x8b5e6,0x8c5e6,0x86de8,0x885e8,0x88de8,0x89de8,0x8b5e8] else [0x8c5e8,0x875ea,0x885ea,0x88dea,0x89dea,0x8b5ea,0x8c5ea,0x86dec,0x87dec,0x895ec,0x89dec,0x8b5ec,0x8c5ec,0x875ee,0x87dee,0x895ee]))))) else (if page<157 then (if page<152 then (if page<149 then (if page<148 then [0x89dee,0x8b5ee,0x8c5ee,0x86df0,0x885f0,0x895f0,0x89df0,0x8b5f0,0x8c5f0,0x875f2,0x885f2,0x895f2,0x89df2,0x8b5f2,0x8c5f2,0x86df4] else [0x87df4,0x88df4,0x8a5f4,0x8b5f4,0x8c5f4,0x875f6,0x87df6,0x88df6,0x8a5f6,0x8b5f6,0x8c5f6,0x86df8,0x885f8,0x88df8,0x8a5f8,0x8b5f8]) else (if page<150 then [0x8c5f8,0x875fa,0x885fa,0x88dfa,0x8a5fa,0x8b5fa,0x8c5fa,0x86dfc,0x87dfc,0x895fc,0x8a5fc,0x8b5fc,0x8c5fc,0x875fe,0x87dfe,0x895fe] else (if page<151 then [0x8a5fe,0x8b5fe,0x8c5fe,0x86e00,0x88600,0x89600,0x8a600,0x8b600,0x8c600,0x910440c,0x9123011,0x500c,0x2500c,0x23014,0x2508c,0x990640c] else [0x9923019,0x900c,0x2900c,0x23024,0x2908c,0xa90a40c,0xa923029,0xad0b40c,0xad2302d,0xaf0bc0c,0xaf2302f,0xb50d40c,0xb523035,0xb70dc0c,0xb723037,0x1100c]))) else (if page<154 then (if page<153 then [0x3100c,0x23044,0x3108c,0xc91240c,0xc923049,0xcd1340c,0xcd2304d,0xcf13c0c,0xcf2304f,0xd51540c,0xd523055,0xd715c0c,0xd723057,0xf11c40c,0xf123071,0xf91e40c] else [0xf923079,0xfd1f40c,0xfd2307d,0xff1fc0c,0xff2307f,0x9105011,0x9424411,0x2649106411,0x9109011,0xa424411,0x2a4910a411,0x2b4910b411,0x2bc910bc11,0x2d4910d411,0x2dc910dc11,0x9111011]) else (if page<155 then [0xc424411,0x3249112411,0x3349113411,0x33c9113c11,0x3549115411,0x35c9115c11,0x3c4911c411,0x3e4911e411,0x3f4911f411,0x3fc911fc11,0x9906414,0x9925019,0x9014,0x29014,0x25024,0x29094] else (if page<156 then [0xa90a414,0xa925029,0xad0b414,0xad2502d,0xaf0bc14,0xaf2502f,0xb50d414,0xb525035,0xb70dc14,0xb725037,0x11014,0x31014,0x25044,0x31094,0xc912414,0xc925049] else [0xcd13414,0xcd2504d,0xcf13c14,0xcf2504f,0xd515414,0xd525055,0xd715c14,0xd725057,0xf11c414,0xf125071,0xf91e414,0xf925079,0xfd1f414,0xfd2507d,0xff1fc14,0xff2507f])))) else (if page<162 then (if page<159 then (if page<158 then [0x9909019,0xa426419,0x2a4990a419,0x2b4990b419,0x2bc990bc19,0x2d4990d419,0x2dc990dc19,0x9911019,0xc426419,0x3249912419,0x3349913419,0x33c9913c19,0x3549915419,0x35c9915c19,0x3c4991c419,0x3e4991e419] else [0x3f4991f419,0x3fc991fc19,0xa90a424,0xa929029,0xad0b424,0xad2902d,0xaf0bc24,0xaf2902f,0xb50d424,0xb529035,0xb70dc24,0xb729037,0x11024,0x31024,0x29044,0x310a4]) else (if page<160 then [0xc912424,0xc929049,0xcd13424,0xcd2904d,0xcf13c24,0xcf2904f,0xd515424,0xd529055,0xd715c24,0xd729057,0xf11c424,0xf129071,0xf91e424,0xf929079,0xfd1f424,0xfd2907d] else (if page<161 then [0xff1fc24,0xff2907f,0x2b4a90b429,0x2bca90bc29,0x2d4a90d429,0x2dca90dc29,0xa911029,0xc42a429,0x324a912429,0x334a913429,0x33ca913c29,0x354a915429,0x35ca915c29,0x3c4a91c429,0x3e4a91e429,0x3f4a91f429] else [0x3fca91fc29,0x2bcad0bc2d,0x2d4ad0d42d,0x2dcad0dc2d,0xad1102d,0xc42b42d,0x324ad1242d,0x334ad1342d,0x33cad13c2d,0x354ad1542d,0x35cad15c2d,0x3c4ad1c42d,0x3e4ad1e42d,0x3f4ad1f42d,0x3fcad1fc2d,0x2d4af0d42f]))) else (if page<165 then (if page<163 then [0x2dcaf0dc2f,0xaf1102f,0xc42bc2f,0x324af1242f,0x334af1342f,0x33caf13c2f,0x354af1542f,0x35caf15c2f,0x3c4af1c42f,0x3e4af1e42f,0x3f4af1f42f,0x3fcaf1fc2f,0x2dcb50dc35,0xb511035,0xc42d435,0x324b512435] else (if page<164 then [0x334b513435,0x33cb513c35,0x354b515435,0x35cb515c35,0x3c4b51c435,0x3e4b51e435,0x3f4b51f435,0x3fcb51fc35,0xb711037,0xc42dc37,0x324b712437,0x334b713437,0x33cb713c37,0x354b715437,0x35cb715c37,0x3c4b71c437] else [0x3e4b71e437,0x3f4b71f437,0x3fcb71fc37,0xc912444,0xc931049,0xcd13444,0xcd3104d,0xcf13c44,0xcf3104f,0xd515444,0xd531055,0xd715c44,0xd731057,0xf11c444,0xf131071,0xf91e444])) else (if page<166 then [0xf931079,0xfd1f444,0xfd3107d,0xff1fc44,0xff3107f,0x334c913449,0x33cc913c49,0x354c915449,0x35cc915c49,0x3c4c91c449,0x3e4c91e449,0x3f4c91f449,0x3fcc91fc49,0x33ccd13c4d,0x354cd1544d,0x35ccd15c4d] else (if page<167 then [0x3c4cd1c44d,0x3e4cd1e44d,0x3f4cd1f44d,0x3fccd1fc4d,0x354cf1544f,0x35ccf15c4f,0x3c4cf1c44f,0x3e4cf1e44f,0x3f4cf1f44f,0x3fccf1fc4f,0x35cd515c55,0x3c4d51c455,0x3e4d51e455,0x3f4d51f455,0x3fcd51fc55,0x3c4d71c457] else [0x3e4d71e457,0x3f4d71f457,0x3fcd71fc57,0x3e4f11e471,0x3f4f11f471,0x3fcf11fc71,0x3f4f91f479,0x3fcf91fc79,0x3fcfd1fc7d]))))))))
    let code := pg[k]?.getD 0
    ((List.range 8).foldl (fun (st : Nat × Nat) _ =>
      if st.1 == 0 then st else (st.1 >>> 10, st.2 ||| (1 <<< ((st.1 &&& 1023) - 1)))) (code, 0)).2)

set_option maxRecDepth 65536 in
def idxTree : Idx4 := (.node (.node (.node (.node (.node (.tip 0) (.tip 1) (.tip 0) (.tip 0)) (.node (.tip 11) (.tip 14) (.tip 11) (.tip 11)) (.node (.tip 18) (.tip 27) (.tip 18) (.tip 18)) (.node (.tip 28) (.tip 31) (.tip 28) (.tip 28))) (.node (.node (.tip 50) (.tip 51) (.tip 50) (.tip 50)) (.node (.tip 52) (.tip 62) (.tip 52) (.tip 52)) (.node (.tip 66) (.tip 97) (.tip 66) (.tip 66)) (.node (.tip 107) (.tip 108) (.tip 107) (.tip 107))) (.node (.node (.tip 113) (.tip 115) (.tip 113) (.tip 113)) (.node (.tip 116) (.tip 118) (.tip 116) (.tip 116)) (.node (.tip 119) (.tip 139) (.tip 119) (.tip 119)) (.tip 143)) (.node (.node (.tip 147) (.tip 165) (.tip 147) (.tip 147)) (.node (.tip 187) (.tip 188) (.tip 187) (.tip 187)) (.node (.tip 194) (.tip 195) (.tip 194) (.tip 194)) (.tip 196))) (.node (.node (.node (.tip 202) (.tip 203) (.tip 202) (.tip 202)) (.node (.tip 204) (.tip 205) (.tip 204) (.tip 204)) (.node (.tip 215) (.tip 216) (.tip 215) (.tip 215)) (.node (.tip 217) (.tip 246) (.tip 217) (.tip 217))) (.node (.node (.tip 247) (.tip 268) (.tip 247) (.tip 247)) (.node (.tip 292) (.tip 293) (.tip 292) (.tip 292)) (.node (.tip 295) (.tip 296) (.tip 295) (.tip 295)) (.tip 311)) (.node (.node (.tip 313) (.tip 317) (.tip 313) (.tip 313)) (.node (.tip 321) (.tip 322) (.tip 321) (.tip 321)) (.node (.tip 358) (.tip 359) (.tip 358) (.tip 358)) (.tip 361)) (.node (.node (.tip 364) (.tip 365) (.tip 364) (.tip 364)) (.node (.tip 366) (.tip 367) (.tip 366) (.tip 366)) (.node (.tip 368) (.tip 369) (.tip 368) (.tip 368)) (.tip 370))) (.node (.node (.node (.tip 371) (.tip 372) (.tip 371) (.tip 371)) (.node (.tip 373) (.tip 374) (.tip 373) (.tip 373)) (.node (.tip 376) (.tip 377) (.tip 376) (.tip 376)) (.node (.tip 379) (.tip 380) (.tip 379) (.tip 379))) (.node (.node (.tip 397) (.tip 400) (.tip 397) (.tip 397)) (.node (.tip 404) (.tip 423) (.tip 404) (.tip 404)) (.node (.tip 441) (.tip 442) (.tip 441) (.tip 441)) (.tip 445)) (.node (.node (.tip 446) (.tip 447) (.tip 446) (.tip 446)) (.node (.tip 455) (.tip 462) (.tip 455) (.tip 455)) (.node (.tip 480) (.tip 535) (.tip 480) (.tip 480)) (.tip 536)) (.node (.node (.tip 537) (.tip 538) (.tip 537) (.tip 537)) (.node (.tip 554) (.tip 569) (.tip 554) (.tip 554)) (.node (.tip 574) (.tip 584) (.tip 574) (.tip 574)) (.tip 585))) (.node (.node (.node (.tip 586) (.tip 589) (.tip 586) (.tip 586)) (.node (.tip 607) (.tip 608) (.tip 607) (.tip 607)) (.node (.tip 611) (.tip 612) (.tip 611) (.tip 611)) (.node (.tip 616) (.tip 627) (.tip 616) (.tip 616))) (.node (.node (.tip 628) (.tip 629) (.tip 628) (.tip 628)) (.node (.tip 647) (.tip 649) (.tip 647) (.tip 647)) (.node (.tip 676) (.tip 677) (.tip 676) (.tip 676)) (.tip 694)) (.node (.node (.tip 695) (.tip 697) (.tip 695) (.tip 695)) (.node (.tip 698) (.tip 699) (.tip 698) (.tip 698)) (.node (.tip 709) (.tip 715) (.tip 709) (.tip 709)) (.tip 717)) (.node (.node (.tip 719) (.tip 720) (.tip 719) (.tip 719)) (.node (.tip 723) (.tip 735) (.tip 723) (.tip 723)) (.node (.tip 736) (.tip 737) (.tip 736) (.tip 736)) (.tip 744)))) (.node (.node (.node (.node (.tip 751) (.tip 757) (.tip 751) (.tip 751)) (.node (.tip 762) (.tip 766) (.tip 762) (.tip 762)) (.node (.tip 773) (.tip 776) (.tip 773) (.tip 773)) (.node (.tip 777) (.tip 788) (.tip 777) (.tip 777))) (.node (.node (.tip 800) (.tip 801) (.tip 800) (.tip 800)) (.node (.tip 802) (.tip 803) (.tip 802) (.tip 802)) (.node (.tip 804) (.tip 807) (.tip 804) (.tip 804)) (.node (.tip 808) (.tip 832) (.tip 808) (.tip 808))) (.node (.node (.tip 833) (.tip 834) (.tip 833) (.tip 833)) (.node (.tip 851) (.tip 852) (.tip 851) (.tip 851)) (.node (.tip 855) (.tip 856) (.tip 855) (.tip 855)) (.tip 874)) (.node (.node (.tip 877) (.tip 887) (.tip 877) (.tip 877)) (.node (.tip 889) (.tip 895) (.tip 889) (.tip 889)) (.node (.tip 896) (.tip 912) (.tip 896) (.tip 896)) (.tip 929))) (.node (.node (.node (.tip 930) (.tip 932) (.tip 930) (.tip 930)) (.node (.tip 934) (.tip 963) (.tip 934) (.tip 934)) (.node (.tip 968) (.tip 969) (.tip 968) (.tip 968)) (.node (.tip 999) (.tip 1000) (.tip 999) (.tip 999))) (.node (.node (.tip 1031) (.tip 1033) (.tip 1031) (.tip 1031)) (.node (.tip 1036) (.tip 1050) (.tip 1036) (.tip 1036)) (.node (.tip 1051) (.tip 1052) (.tip 1051) (.tip 1051)) (.tip 1053)) (.node (.node (.tip 1072) (.tip 1076) (.tip 1072) (.tip 1072)) (.node (.tip 1098) (.tip 1099) (.tip 1098) (.tip 1098)) (.node (.tip 1102) (.tip 1113) (.tip 1102) (.tip 1102)) (.tip 1114)) (.node (.node (.tip 1116) (.tip 1117) (.tip 1116) (.tip 1116)) (.node (.tip 1118) (.tip 1135) (.tip 1118) (.tip 1118)) (.node (.tip 1139) (.tip 1141) (.tip 1139) (.tip 1139)) (.tip 1142))) (.node (.node (.node (.tip 1145) (.tip 1146) (.tip 1145) (.tip 1145)) (.node (.tip 1147) (.tip 1155) (.tip 1147) (.tip 1147)) (.node (.tip 1156) (.tip 1158) (.tip 1156) (.tip 1156)) (.node (.tip 1162) (.tip 1163) (.tip 1162) (.tip 1162))) (.node (.node (.tip 1164) (.tip 1167) (.tip 1164) (.tip 1164)) (.node (.tip 1168) (.tip 1169) (.tip 1168) (.tip 1168)) (.node (.tip 1180) (.tip 1183) (.tip 1180) (.tip 1180)) (.tip 1184)) (.node (.node (.tip 1185) (.tip 1190) (.tip 1185) (.tip 1185)) (.node (.tip 1194) (.tip 1197) (.tip 1194) (.tip 1194)) (.node (.tip 1201) (.tip 1202) (.tip 1201) (.tip 1201)) (.tip 1207)) (.node (.node (.tip 1210) (.tip 1216) (.tip 1210) (.tip 1210)) (.node (.tip 1217) (.tip 1218) (.tip 1217) (.tip 1217)) (.node (.tip 1233) (.tip 1234) (.tip 1233) (.tip 1233)) (.tip 1235))) (.node (.node (.node (.tip 1236) (.tip 1239) (.tip 1236) (.tip 1236)) (.node (.tip 1240) (.tip 1248) (.tip 1240) (.tip 1240)) (.node (.tip 1263) (.tip 1278) (.tip 1263) (.tip 1263)) (.node (.tip 1288) (.tip 1291) (.tip 1288) (.tip 1288))) (.node (.node (.tip 1292) (.tip 1293) (.tip 1292) (.tip 1292)) (.node (.tip 1320) (.tip 1323) (.tip 1320) (.tip 1320)) (.node (.tip 1327) (.tip 1332) (.tip 1327) (.tip 1327)) (.tip 1334)) (.node (.node (.tip 1335) (.tip 1336) (.tip 1335) (.tip 1335)) (.node (.tip 1343) (.tip 1344) (.tip 1343) (.tip 1343)) (.node (.tip 1345) (.tip 1350) (.tip 1345) (.tip 1345)) (.tip 1352)) (.node (.node (.tip 1354) (.tip 1355) (.tip 1354) (.tip 1354)) (.node (.tip 1356) (.tip 1357) (.tip 1356) (.tip 1356)) (.node (.tip 1361) (.tip 1362) (.tip 1361) (.tip 1361)) (.tip 1363)))) (.node (.node (.node (.node (.tip 1365) (.tip 1366) (.tip 1365) (.tip 1365)) (.node (.tip 1398) (.tip 1403) (.tip 1398) (.tip 1398)) (.node (.tip 1405) (.tip 1430) (.tip 1405) (.tip 1405)) (.node (.tip 1431) (.tip 1433) (.tip 1431) (.tip 1431))) (.node (.node (.tip 1434) (.tip 1436) (.tip 1434) (.tip 1434)) (.node (.tip 1456) (.tip 1469) (.tip 1456) (.tip 1456)) (.node (.tip 1471) (.tip 1479) (.tip 1471) (.tip 1471)) (.node (.tip 1490) (.tip 1495) (.tip 1490) (.tip 1490))) (.node (.node (.tip 1496) (.tip 1504) (.tip 1496) (.tip 1496)) (.node (.tip 1505) (.tip 1507) (.tip 1505) (.tip 1505)) (.node (.tip 1513) (.tip 1515) (.tip 1513) (.tip 1513)) (.tip 1519)) (.node (.node (.tip 1520) (.tip 1521) (.tip 1520) (.tip 1520)) (.node (.tip 1523) (.tip 1533) (.tip 1523) (.tip 1523)) (.node (.tip 1535) (.tip 1546) (.tip 1535) (.tip 1535)) (.tip 1547))) (.node (.node (.node (.tip 1550) (.tip 1558) (.tip 1550) (.tip 1550)) (.node (.tip 1561) (.tip 1563) (.tip 1561) (.tip 1561)) (.node (.tip 1565) (.tip 1579) (.tip 1565) (.tip 1565)) (.node (.tip 1580) (.tip 1596) (.tip 1580) (.tip 1580))) (.node (.node (.tip 1608) (.tip 1609) (.tip 1608) (.tip 1608)) (.node (.tip 1610) (.tip 1611) (.tip 1610) (.tip 1610)) (.node (.tip 1612) (.tip 1613) (.tip 1612) (.tip 1612)) (.tip 1614)) (.node (.node (.tip 1615) (.tip 1616) (.tip 1615) (.tip 1615)) (.node (.tip 1617) (.tip 1620) (.tip 1617) (.tip 1617)) (.node (.tip 1621) (.tip 1631) (.tip 1621) (.tip 1621)) (.tip 1646)) (.node (.node (.tip 1648) (.tip 1661) (.tip 1648) (.tip 1648)) (.node (.tip 1665) (.tip 1670) (.tip 1665) (.tip 1665)) (.node (.tip 1671) (.tip 1672) (.tip 1671) (.tip 1671)) (.tip 1674))) (.node (.node (.node (.tip 1675) (.tip 1676) (.tip 1675) (.tip 1675)) (.node (.tip 1677) (.tip 1679) (.tip 1677) (.tip 1677)) (.node (.tip 1680) (.tip 1693) (.tip 1680) (.tip 1680)) (.node (.tip 1694) (.tip 1695) (.tip 1694) (.tip 1694))) (.node (.node (.tip 1709) (.tip 1712) (.tip 1709) (.tip 1709)) (.node (.tip 1713) (.tip 1715) (.tip 1713) (.tip 1713)) (.node (.tip 1716) (.tip 1717) (.tip 1716) (.tip 1716)) (.tip 1718)) (.node (.node (.tip 1720) (.tip 1721) (.tip 1720) (.tip 1720)) (.node (.tip 1722) (.tip 1723) (.tip 1722) (.tip 1722)) (.node (.tip 1724) (.tip 1725) (.tip 1724) (.tip 1724)) (.tip 1726)) (.node (.node (.tip 1727) (.tip 1728) (.tip 1727) (.tip 1727)) (.node (.tip 1729) (.tip 1730) (.tip 1729) (.tip 1729)) (.node (.tip 1731) (.tip 1762) (.tip 1731) (.tip 1731)) (.tip 1763))) (.node (.node (.node (.tip 1765) (.tip 1766) (.tip 1765) (.tip 1765)) (.node (.tip 1767) (.tip 1771) (.tip 1767) (.tip 1767)) (.node (.tip 1788) (.tip 1789) (.tip 1788) (.tip 1788)) (.node (.tip 1790) (.tip 1816) (.tip 1790) (.tip 1790))) (.node (.node (.tip 1817) (.tip 1818) (.tip 1817) (.tip 1817)) (.node (.tip 1819) (.tip 1820) (.tip 1819) (.tip 1819)) (.node (.tip 1821) (.tip 1822) (.tip 1821) (.tip 1821)) (.tip 1826)) (.node (.node (.tip 1829) (.tip 1830) (.tip 1829) (.tip 1829)) (.node (.tip 1832) (.tip 1853) (.tip 1832) (.tip 1832)) (.node (.tip 1854) (.tip 1856) (.tip 1854) (.tip 1854)) (.tip 1862)) (.node (.node (.tip 1889) (.tip 1890) (.tip 1889) (.tip 1889)) (.node (.tip 1891) (.tip 1905) (.tip 1891) (.tip 1891)) (.node (.tip 1906) (.tip 1907) (.tip 1906) (.tip 1906)) (.tip 1908)))) (.node (.node (.node (.node (.tip 1909) (.tip 1910) (.tip 1909) (.tip 1909)) (.node (.tip 1911) (.tip 1912) (.tip 1911) (.tip 1911)) (.node (.tip 1914) (.tip 1918) (.tip 1914) (.tip 1914)) (.node (.tip 1920) (.tip 1940) (.tip 1920) (.tip 1920))) (.node (.node (.tip 1941) (.tip 1942) (.tip 1941) (.tip 1941)) (.node (.tip 1943) (.tip 1946) (.tip 1943) (.tip 1943)) (.node (.tip 1950) (.tip 1978) (.tip 1950) (.tip 1950)) (.tip 1979)) (.node (.node (.tip 1980) (.tip 1981) (.tip 1980) (.tip 1980)) (.node (.tip 1982) (.tip 1986) (.tip 1982) (.tip 1982)) (.node (.tip 1987) (.tip 2026) (.tip 1987) (.tip 1987)) (.tip 2028)) (.node (.node (.tip 2029) (.tip 2037) (.tip 2029) (.tip 2029)) (.node (.tip 2060) (.tip 2064) (.tip 2060) (.tip 2060)) (.node (.tip 2066) (.tip 2070) (.tip 2066) (.tip 2066)) (.tip 2071))) (.node (.node (.node (.tip 2073) (.tip 2075) (.tip 2073) (.tip 2073)) (.node (.tip 2077) (.tip 2079) (.tip 2077) (.tip 2077)) (.node (.tip 2081) (.tip 2083) (.tip 2081) (.tip 2081)) (.node (.tip 2104) (.tip 2105) (.tip 2104) (.tip 2104))) (.node (.node (.tip 2116) (.tip 2117) (.tip 2116) (.tip 2116)) (.node (.tip 2132) (.tip 2133) (.tip 2132) (.tip 2132)) (.node (.tip 2134) (.tip 2135) (.tip 2134) (.tip 2134)) (.tip 2136)) (.node (.node (.tip 2137) (.tip 2159) (.tip 2137) (.tip 2137)) (.node (.tip 2165) (.tip 2171) (.tip 2165) (.tip 2165)) (.node (.tip 2182) (.tip 2183) (.tip 2182) (.tip 2182)) (.tip 2192)) (.node (.node (.tip 2193) (.tip 2194) (.tip 2193) (.tip 2193)) (.node (.tip 2196) (.tip 2197) (.tip 2196) (.tip 2196)) (.node (.tip 2198) (.tip 2228) (.tip 2198) (.tip 2198)) (.tip 2229))) (.node (.node (.node (.tip 2231) (.tip 2236) (.tip 2231) (.tip 2231)) (.node (.tip 2242) (.tip 2244) (.tip 2242) (.tip 2242)) (.node (.tip 2248) (.tip 2250) (.tip 2248) (.tip 2248)) (.node (.tip 2253) (.tip 2259) (.tip 2253) (.tip 2253))) (.node (.node (.tip 2260) (.tip 2266) (.tip 2260) (.tip 2260)) (.node (.tip 2281) (.tip 2303) (.tip 2281) (.tip 2281)) (.node (.tip 2310) (.tip 2313) (.tip 2310) (.tip 2310)) (.tip 2316)) (.node (.node (.tip 2320) (.tip 2323) (.tip 2320) (.tip 2320)) (.node (.tip 2325) (.tip 2340) (.tip 2325) (.tip 2325)) (.node (.tip 2374) (.tip 2379) (.tip 2374) (.tip 2374)) (.tip 2386)) (.node (.node (.tip 2389) (.tip 2390) (.tip 2389) (.tip 2389)) (.node (.tip 2392) (.tip 2398) (.tip 2392) (.tip 2392)) (.node (.tip 2399) (.tip 2403) (.tip 2399) (.tip 2399)) (.tip 2405))) (.node (.node (.node (.tip 2412) (.tip 2454) (.tip 2412) (.tip 2412)) (.node (.tip 2478) (.tip 2479) (.tip 2478) (.tip 2478)) (.node (.tip 2481) (.tip 2483) (.tip 2481) (.tip 2481)) (.node (.tip 2487) (.tip 2489) (.tip 2487) (.tip 2487))) (.node (.node (.tip 2492) (.tip 2495) (.tip 2492) (.tip 2492)) (.node (.tip 2497) (.tip 2499) (.tip 2497) (.tip 2497)) (.node (.tip 2501) (.tip 2503) (.tip 2501) (.tip 2501)) (.tip 2509)) (.node (.node (.tip 2511) (.tip 2531) (.tip 2511) (.tip 2511)) (.node (.tip 2533) (.tip 2537) (.tip 2533) (.tip 2533)) (.node (.tip 2545) (.tip 2547) (.tip 2545) (.tip 2545)) (.tip 2553)) (.node (.node (.tip 2559) (.tip 2584) (.tip 2559) (.tip 2559)) (.node (.tip 2590) (.tip 2653) (.tip 2590) (.tip 2590)) (.node (.tip 2655) (.tip 2659) (.tip 2655) (.tip 2655)) (.tip 2680)))))

def s0 : Store4 := build4 bankFn idxTree

set_option maxRecDepth 65536 in
theorem idx_ok : allLt 2681 idxTree = true := by decide +kernel

set_option maxRecDepth 65536 in
def p0 : Prog := (q (q (q (q (pg 4 0xb8a221c44300a5110e0da8178888311040294441866a05e221fc43f00a510fe09a8178887b10f40d9443d856a0be221dc43b036510ee05a82f8887310e40d94439846a0be221bc32505e510d609280f288670a94079443183b60bca217c35b05e510b60ad82f288570b6c179442981b60bca213c25b01e5109602d80f2884706ec0794421867603ca20fc23b05e5107601d82f288370e6c179441983360bca20bc31b01e5105608d82f288270a6c179441181360bca207c21b05e5103600d82f2881707cc179440986e60bca203c17301e510161398052880701cc029440183a6014a1ffc35300a50ff60a981b287f70b4c0d943f981a606ca1fbc25303650fd60b5832887e70bac19443f1850600021f7c08302f10fb6101817887d7000c17c43e983f20be21f3c37905f10f9619c812887c704e409443e1852208021efc09104010f76108820087b7004410043d983d200021ebc36900010f560b4800087a70ba400043d185920ca21e7c0c906510f3612483288797012419443c9835204a21e3c28904010f1604482008787082410043c1801208021dfc3a100010ef60d080008777048410043b9854208021dbc0a100010ed611080008767008400043b1870200021d7c18100010eb618080008757040410043a9850208021d3c0810001) (pg 4 0x4ba25dc443005912e61aa837c896f035c20944b5851e0d3a259c123058512c60f783ee895f0b5418344ad841e01ba255c4ab04dd12ae04781768953003c1bb44a7878a129e14c819e894b0b5402e44a3841e02da250c0750179127e1c182aa893b0d5403e449b88b2126e132811889331124070449786aa08f224ac055074d124e12a8166875f0ebc028449185aa0b72247c48f074d123e0ba82f4891b003c0b7448b8266014a244c2b30365121e05981b2890b08cc0d94483806606ca240c31300a511fe089805288fb0a4c029447b812606ca23cc213036511de00981b288eb07ac0d9447381d6014a238c26b00a511be035805288db072c029446b8696014a234c14b0365119e16581b288cb032c0d943f187e203ca231c0f905f1118613c82f888bf01e417c445d83b20be222dc35905f111660ac817888af0b6417c445581b20be2229c25905f1114602c82f8889f06e417c43e187c20bca1efc3df05e50f761ee82f287b70f6c17943d987b203ca1ebc3d701e50f561ea80f287a70f4c079444d889a05e2226c26900a5112e2258178889701a4029444988920be2224c1c90365111e22382f8888f0d240d94445888a0be2222c14903650f1e1e38328878b0f1419443c387860ca21e0c3c106510efe1df8128877b0ef409443f587ea)) (q (pg 4 0xfaa1e4c19d079114a608e83c8874f09d41d3452783aa0e9a292c155074d148e06a83a6894f0f0425345218872065228fc43907290efe1df82628a3b10ec136451b87ba0ac228cc3db006110fe21f80348a2f10e418a451588820052289c44103d914462208094889b11340b0450f888602b2286c4410429142e2208294877b0ef406844db887a136a284c28f006d10be217830a8a0f01d400e449d893a0faa24ec49d09bd141603a81868a070a3c11b441f88920b821ddc3bb083f107c021450181ea049a202c1b7080913fe221822c89fb03d400343ef802e0fba27dc175027913e627c829489f313e41f744f989f20bda27cc20f06dd13de047826e87eb10bc1fa44f5863a0f22279c00f09e7015c20944f1864e0ff2277c07d07d513b616a826689d70a3c11744e984fa0faa273c1a707f913960db84e588961012271c355044d138622582a889bf0444028449d893a08f226ec44d03c1136e08280a489b310f405244d784c2135e226836089ab01d40fe44d389a60caa269c4d30255134e23e802289a305d404e44cf84aa0a9a266c2d5004d12ce1ef82d089971214265c4cb0965132e26583fc8997132c1be44cb86aa0c9a264c4c900c51326263832e898f0a3c08b44c588ce12ca261c10f035d1306187804e897f112c05444bd811e) (pg 4 0x914296456f8ade0cba28fc4610a3d15be27584d68adb0c44028456b87ba15ae1ef835087b30d741ecc3d903e10f661ec856981e214b22b3c45307d5143629384f4885710ac286442b8856142a297c03f0a5d149e01f85268a4b00fc292448f807e123a1d3c03f074d148e01f8522892b00fc24a452d807e14b2203c03f080d159622c82988ac7040c1a14561878215861e38561825604fa2afc12301850ede006851e87670ecc1dbc3b7049515761e2855d878615760b2855d801a157615c839e8ab7156c031455b8ab6070a2adc41501450fd61fa820a893f0f0424fc3c7093f127c05f4559807e156604f83a6877f11e41dfc0c5077f115c28e43bd8a7a1262265c46709950f5e1eb83bc87e30fc41df4413851e104a2abc28f05ad155614780968aa70a3c10b4551851e0b3a2a7c28f019d1536147824e8a970a3c1c7452780ea149a2a4c075020d14961aa85248a8f0d540ae4545861e0bba298c20f0a61150e10780f68a83083c0ab453f801e0d5a1fec0f507f90f2607a83c8874f03d41d3453d81ea0872291c2d50a4514ee16a8286880f0954203449584aa125229cc255010d14de12a833c8827095c2094535866e0cca299c137066514c615b8192880f031c203452f828e101a296c2c7080d0ff602383fc8a57091c1fe43eb81fa))) (q (q (pg 4 0x107a264c4c909c1127e0218062883b119c0a144f9888213e2286c3d50a190f761ee841c88d711ac24f442b88c210aa2acc01f0ab10f7e1ef856b87ba15ae2b581d08ad7042c2b544d78642135a1edc07b07b700141edc20507b70f6c1af445588ce11560d1845487b70f6c03f43db84ca0f6a2c4c4810809161e120841e8aeb114c2ba4585800a01fa21ac43506e110d621a8218887f02c40d8444d84c211322a3c54704b9108621084d8880f0a14203442d885a0b8a1dbc461076d10ae243842b801a145a214c34d085310a4215442988521452214c3ff085310a421f4573891615ca22ac029049513ce0a2850e883b10dc20ec41d09e5113e227845588aa13d21dbc487076d160e0a0841e880310040d5440188020caa1dac3b50931160628385818b0212622c0c581083d160603085818182149a2bfc57f037d15fe132819e8afb130c25f457b891a15e61e18579878a0ae2255c469028512ee1a284bb841a12ea1ebc32d07af04b429644bf878612fe1e084be899711dc265c1030995109606e8425837a10962128150884b10941eb43e587ca0f5a1f0c321047d0f6e1ed807e87b711641edc3db07c30f84255c4ab00fd12ae2558098895712ac2bbc4590aef12042854575822207c2286c0b10a1b117c286c45b0a1915ce112843e8ae3) (pg 4 0x1418f457b8af612fa2bdc57b073d15ee2bd80ae8af70a342bd4517830a145a27cc30509f30e1420943b9877207421dcc3b90a35142e237850b84ca143a2c0c5810a150f4e1e984f989f207fa27cc4f901fd13e622c84f984ca13e610284f989f20dfa27cc48109f10f4e00280fe87ab0f541e9c3d30661101e23a840788f613d2228c45107d5108e241842388460fc220ec1a3083915ae23784be875f0ebc2b544998a7a1262285c47709cd124e24980e687db0fb4285442d828210921f9c0e30415136e0e384da8abf11a42af449f862e127e14b849e8b03007c2c0444f803e113a286c01f0a1914a600f852889eb007c27a4527803e149a292c01f0a49123e00f848e874f007c1d34523803e148a24ac01f09290f2600f83c88abf11dc2af43ff87fe0fce1cb83f3832e0fce1f9800a87e70fcc04543f387e610b6145842c8abf040c05544b9850a1362233c48508cf048c233c4670973040c25cc4b90abd12e625c82fc897312e4203c4cf080f0d1c203c4070095101e07d8407880e1362203c38b080f0dec203449980c212622c7c123083916360c1834289c303c4270c365007115de03d85768adf15bc27044dd8642137228bc025082510ce219851689f301ec27c458b857a06c227cc44b09f10ee61dc81d087730ee4138456b8a7a)) (q (pg 4 0x12b4231c4a308c71234231c51908c7118c2bc44638936118e1c6846388c6067a231c4630ac1118e2328462892b1254292c5250a3b0e1c28ec51d0a51141e28384e68b2701b42c9c593033d164e2bf859288c7118c26f446388c61272231c4630579118e231845d88ba11ee23d83fc880705dc201c4410807100c258440388061442283c5070b050fb622083ed82ee0fb61f68404893b114c24e451d821208aa249c4930a39124e249852087a710b4033442d89f6137a1f1c35d07c711241f1c45307c704441f1c3e30acd0f8e1f1857487c70f8c21643b58212006223ac45308eb0444216446b81de11aa1d7c26100e10f260d683c9809a0f222c0c4650b010f561ea83ae899311c426445898882162227bc4f7033d138623084e08867079c219c4330a5d126629e8499893211d62c383a688f711ec23ac47507910ebe29e83af875e06c21d7c3af076b0ed41d344f788e213de27b83d289ef13dc2c844f789ee142a27bc29f09ef0aec27bc0bb09ef099427bc45909ef13dc25344f789ee073a27bc4f70a8b1514214c4a9085305dc214c277085310a425dc4bb096d142e132859388b2164e2c9850a8b27164c0eb4593895a129a2c8c591037d114622d845088d71164235c3c50531160624285818892160223ec47d017d11f623e846a8b23) (q (pg 4 0x131e2aa84c78aa6131e26383bb89820eee1dd82be87770f441ddc3cd07770f141ddc3a90777027c1ddc3c30777112c1ddc44107770eec05c43bb877614d629a833e8a6b14d42c4c58908ff11fc202447f88fe02fa23fc47f0b03160409f45818b02156a2c0c58107ab0c8410f44d788e2135e26b857b8af6017a250c4a109d1128625083d489af10e426bc02f09af135c283c50707bd141e1b585078902141e23f85078a0e087a283c507067d141e28380be8a0f141c09f45078892141e243850788ca141a1efc02f07bf135c1efc43907bf11c41efc44b07bf0e5c1efc14f07bf063c1efc44107bf0f7c20243df87260f7e1ef846388c615761d4855d879615762ae84be8abb15742c9455d8aba087a2aec55d067d15761a0855d8aba0cba2aec55d015d1576261855d891a157603b855d8aba15e22aec55d09e713cc28744f389e614060868501834a14060e2850180ca140628084128a03140409f450188ca140628083e387c60fce1f980be87e701ec1f945018a7a140628083b387660ef21d9c58707670ecc2ac446388e2118e22084638896118e231840488c70e4c231c02f08c7135c231c43908c70aec231c3a908c70f04231c463097d118e231821e88c7118c19f446388c60cba231c463055d118e23180ae88c71124231c54d08c7) (pg 4 0x128622484a188c2128226bc17709af135c18f44d789ae114622885778aee067a2bbc57708b3116427b445988b2067a22cc45908730d9c21cc1770873081421cc07b087310e428a4439855a10e6215817e88a3135c228c43d08a31124228c451087310e4263443988de10e621c847588ea144e03d85138a2602fa289c4810a27144c1f645138916017a26bc43d09af0d7426bc2bd09af112426bc1a509af099426bc4d7033d131e26385138a260fd61fa857487eb0fd426d43f5887a0fd622483f588a20fd608883f588a60fd621c83f588ea0fd61fa842487eb01ec1fac3f506fd0fd602083f489b7131c26dc17709b7136c0cf44db8aee136e26d84f689b7136c2b3c20505fd144e21e8513898e144e2248513822a144e28984f68a27144c18f45138222144e229851388a2144e28984248a2711d4289c0410a2701ec289c3f5017d0fd624083f582ee0fd61cb83f5832e0fd61fa8512887310e42b3c4610acd131e0d284c784ca131e263819e898f10f4263c35d098f0af4263c449098f135c18f45758aea09fa2bac4db01fd135e08884d789ae159a26bc4d70ae9135e0cc833088e311c408f447188e20c7a238c471073d11c623884d789ae131e263857a898f10e4263c115098f11c4263c4c7097d131e26380ae898f1234263c4c7065d))))) (q (q (q (pg 4 0xf8418f43e187560f861e183e187520f861e083e187960f861f084be87c30f8410f43e187c215362a6832e8a9b1534157454d89861536260854d89d615362a5854d8a9a15be2a7856f896a15be256856f894615be03b856f8ade11f623e84dc88fb11f415f447d808211f623e81c088fb058c23ec47d0a33146409f45198a32106a28cc2bb0a3302ec28cc5190a37146c24dc49b085b10b40cf442d885a0f4e1e9854788a6151e0888547813e151e0fd854785f6151e2a384d88a8f02142a3c2850a8f151c29745478a8e07422a3c0f10a8f01142a3c2510a8f151c0f845478a8e054220dc46f0837106c264441b883613fa20dc41b093d14f62b5853c8ad712f42b5453d8a7a047a29ec53d09ad14f629e844188921106237844188821262220c441063d11062208583813e160e1e085838b06161e2c384a1894202fa250c4a1074d128624084a181621286250846b88d6067a235c57d08d5128621e84a18222128622984a1894204c2250c07b0943125c250c4a107d9128625084ee8943122c250c46100bd1106220831e8883110424c44418882135a220c1f7088311bc220c44109430994250c4a1033d128625084e589ca017a272c48b09cb13942b944e581da139224cc49909ad126604f849989320afa24cc499063d128622984a1887a) (pg 4 0x125c27dc4fb09db13b4248c49108430d1c210c42109b110862108453800a114e1ed845383f6114e22982de88a7114c252c4a5086b10d420bc4170431105e20b852e882f105c1624417882e12aa252c453094b12942b644a5892e12961a384a588421296252803c894b129429bc537073914de29b83b186220ec621e83b187620fee1d683fb87f60d0a1fdc3fb02a10fee1fd83e587ca1272223c4fd088f10740ef456388d2158a222c445088f111c1fcc3f907930f24249445788ae12e60e384b984f612e625c85718ae21196232856888cb0b9c232c43d08cb119423cc479077d11e623c850d86121436084850d82f61436286852c8a1b0e2c286c0cd0a1b0934286c50d07cd1436058850d8a1a0fae1f5849487d711141f543e787ce14b21f3c1e507cf115c1f3c57107cf0f9c2b443e787ce0f621f3c17107cf07741f3c3e704710f9e1f3839887cf00a41f3456986ba15a62b482188ad315a400c4569872215a22b8c3a50ae10f9e22d83e788ae0f9e17383e787ce0efa1f3c35d07cf0f9c1ec43e787ce14b21f3c19107cf03c41f3c24d07cf149c1f3c3e708bf117c1dac3b509e915fe1e2857f878215fe036857f8afe067a2bfc57f0ac914f629e856b8ad611c229ec53d023d10c621883b88a7b14f4237c31908df11bc1f0c24307c3)) (q (pg 4 0x10be181842f854610be191842f891e10be293842f885e121e243805e890f121c230c46107af00341ebc3d7076d0f5e1eb842a87af0f5c213c427086710cc0df4433886614ba219c433080f101c2bf44078716101e0a68407880e1382203c2cd080f0e24203c407092910be239842f885e12fa217c42f015d10be254842f885e0aba217c543085f10bc197442f8a0610be25e842f889610be221842f87a210be1e7842f891610be2178404885f1204217c42f0ae510be112842f885e073221fc43f02f910fe04f843f887e15b62b685228adb15b408f456d89fa15b615e856d8ada0c7a21fc43f073d10fe27e843f857a10fe21f811e89fb13f419f44fd89fa04fa27ec53d09fb13f411f44fd88d213f604f84fd89fa163620e858c88231044206c40d0aaf11cc2abc557097d155e2ab832e8aaf155c1f4c53d027515f62be83e985e20fa607783e98afe164221dc43b07d311841f4c3e90a3d0fa61f4836687d30fa41fe444589d6113229ec53d0b210fa61f484448b1b16341d345858b0a097a2c2c585088d16162c280de8b0b14f42c24447888e057a223c44707b5111e22384df857a137e26f80de87b70f6c16f43db87b6037a223c44701bd111e074844789fa111e0c68447888e125e24b83a6892f125c2b644978622125e24b803c892f) (pg 4 0x13041eec3dd015d0f761e783dd87ba12da1eec3dd08331064259c4b3075d140e2c2850388e6140e28184be8a07130c281c0770a071044281c50309fd140e281850e8a0710dc281c503015d140e29f85038a060cba281c5030aab15541d5c53d07570eac205c40b0917103c245c0e309170e8c245c48b0619122e24584f989f20c2a2a5c5850a9711cc2a5c54b097d152e261854b80ee152e208854b8a9613fa2a5c54b0a1d152e21b854b8a960aba2a5c5410a97152c197454b8aa6152e25a854b8aa2152e2a58573898215ce25e85738ae602ba2b9c44b0ae714f42b9c4430ae70f3c2b9c3cb0ae70ea42b9c57307ff088c1ffc3ff096d0ffe1ee83ff88320ffe2be83ff87fe0b921ffc48107ff0d041ffc4b307ff0ffc20243ff87fe01c22b9c4730ae715cc25f4573898615ce03b8573882215ce2b984fe8ae715cc2874573886e15ce2b980ae8ae712a42b9c53f0ae715cc15745738a8615ce1e88573879e10262048573838a15ce2b9830c8ae707342b94411882212b6256839e895b11cc256c4ad097d12b625682ae895b12b421fc43f067d10fe21f813e887f14f421fc43f047d10fe234843f813e10fe27e843f83ba10fe1b3843f887e163e2c7841d883a10be2b1842f885e0d0a217c42f028510be21782be885f10bc05f442f8306))) (q (q (pg 4 0x14fe29f80ae8a7f14fc2a0c541055d15062a085098a120cba284c509096b154c25ac4b50a9f153c22bc44b08af14f422bc44308af0ea422bc457081f103c242440f8446103e20785178a2e0c3228bc5170afb15f4218c43107dd10c621882e488630db4218c16d086310c40f144858b0a1216242833e890b12a4242c485057d121624284c18a7a1306260823e898311cc260c4c1097d130626184c180ee130620884c1898213fa260c4c10a1d130621b84c1834a13060b284c189820e7a260c4c1079b12f41e6c44b079b0f3409f43cd88d20f3622183cd87a20f361e6853388ae14ce29984b68a670234299c53300bd14ce2998481820a1206240840489030dac240c481087710ec0df445788e6115e22b84be88af130c22bc07708af104422bc4570a1d115e22b839e88af115c19f445788ae04fa22bc09f08af071422bc0e508af115c0df445788ae067a22bc457023d115e27e8456895311cc254c4a9097d12a626184a980ee12a620884a9895213fa254c4a90a1d12a621b84a9895202ba254c4a90a8714fc2a1c543055d150e2a183cf87a20f3e1e785038a06102620485518b0a154628185518aa2152a2a8c4730aa3154425f45518986154603b8551882215462a884fe8aa315442874551886e15462a8832e8aa312d42a8c55107bb) (pg 4 0x11dc25ec473097b12f425f44bd898612f603b84bd882212f625e850e897b069425ec469097b12f4282c50509cd141628284f08a0b14142a4c54909c7138c1f8c0fb07e30fc41b143f187e200aa1f8c18b07e112f62c284bd88e612f625e84be897b130c25ec077097b104425ec4bd0a1d12f625e82ae897b12f4225c44b0887110c1e8c3d107970f2c201c3930807100c2024403880614c2201c36d080703b4201c2ed0805112621e84498a7a1126224823e88931614224c449017d1126224813e8893040c224c4770893112419f444988d2112622484d58996135626a84d189a2107a268c4d106e9134626881f489a3134429cc539084712bc211c4230a55108e211836289ab112426ac43d09ab14f426ac4d5047d13562c284d589aa02fa26ac4d5027d135608184d58452135623984d589aa12fa26ac4c309ab01dc26ac41109ab135428744d5834a135626a839e89ab135419f44d588d2135604f84d58182135616084d589aa122226ac4d50907120c293448383460b0a244c477091311a4244c0a709130a74244c48909cd1226244855e89131224241c483089f113c0c4444f889e116e22d84f488b7116c27445858b0a12a62548437886e0afa21bc473086f10dc25f4437898610de03b8437882210de21b84fe886f10dc2874437886e)) (q (pg 4 0x8c427ec4fd023d13f627e858a8b0b14f42c2c585047d16162c28411882202fa208c411027d1046081841188e6104620884be8823130c208c07708231044234c4690a1d11a60d2846988d20cfa234c46907ef0fdc233c46708ef11dc2b1c17d0ac511de23b84af895e1336266853b8a760fc2233c467027d119e29e846788ce08fa233c58508cf119c05f446788e6119e23384be88cf130c233c07708cf1044233c46709fd119e0b2846788ce0cfa233c09f08cd0fde1fb843c87ef0fdc224c449027d112629e8449889208fa224c5850893112405f4449820611262398449889212fa224c4c3089301dc224c411089311242874449834a112622484fe88930594224c449073d1126224833e8893027c224c04108931124267c4cf057d133e26784c4899f133c17e44cf899e081a267c4cf02f9133e2678455899a115622a83ad875a157a1d6c3ad091d11262248445888a087a222c473088b111425f4445888a0cba21ec449087b10f410f443d887a13ae29e84eb89d608fa275c58509d713ac05f44eb88e613ae27584be89d713ac19744eb89d6132e265833e8997132c09f44cb8996113622682be889b113425e444d8082113225ec4bd027d12f629e84bd897a08fa25ec4bd067d12f621e84bd8b0a12f625e80be897b132c25ec103097b) (q (pg 2 0x11b6236847288db11b41e3c3c707830f041d4c3a90987130c25f44c389860cba261c4c3055d130e26185538aa6128e251841580ee105620a84d2882b10542004415882a143a2c8c59108e51646032859088e711cc2c2447388e6123624684be891b1234057448d891a0f161e283c3878613f627e80b889fb) (pg 0 0x29e85918b22))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem bank_eval_ok : (runProg 5 (evenMask 5) (s0, get4 s0 0) p0).2 = 906392544258050636835053552037061492994256608328156880539154151813387911424 := by decide +kernel

end ZH5BoolLeaf

open ReplayFast ZH5BoolLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22
  have hb : Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4 = bankFn := Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4
  have hs0 : Good4 f s0 := by
    unfold s0
    rw [← hb]
    exact good4_build4 hf idxTree idx_ok
  have res : Sat f 906392544258050636835053552037061492994256608328156880539154151813387911424 := finish_target 5 5 hs0 p0 bank_eval_ok
  obtain ⟨k, hk, hok⟩ := res
  have hlo : k < 250 := by
    by_contra! hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 906392544258050636835053552037061492994256608328156880539154151813387911424 < 2^250 by decide +kernel) (Nat.pow_le_pow_right (by decide) hge))] at hk
    contradiction
  have hc := (show ∀ z : Fin 250, (906392544258050636835053552037061492994256608328156880539154151813387911424 : Nat).testBit z.val = true → z.val = 8 ∨ z.val = 18 ∨ z.val = 46 ∨ z.val = 48 ∨ z.val = 56 ∨ z.val = 80 ∨ z.val = 104 ∨ z.val = 109 ∨ z.val = 113 ∨ z.val = 138 ∨ z.val = 147 ∨ z.val = 153 ∨ z.val = 168 ∨ z.val = 172 ∨ z.val = 175 ∨ z.val = 176 ∨ z.val = 184 ∨ z.val = 190 ∨ z.val = 194 ∨ z.val = 208 ∨ z.val = 214 ∨ z.val = 240 ∨ z.val = 249 by decide +kernel) ⟨k, hlo⟩ hk
  dsimp only at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22
  · rw [h0] at hok; exact Bool.noConfusion (j21.symm.trans hok)
  · rw [h1] at hok; exact Bool.noConfusion (j8.symm.trans hok)
  · rw [h2] at hok; exact Bool.noConfusion (j9.symm.trans hok)
  · rw [h3] at hok; exact Bool.noConfusion (j4.symm.trans hok)
  · rw [h4] at hok; exact Bool.noConfusion (j12.symm.trans hok)
  · rw [h5] at hok; exact Bool.noConfusion (j2.symm.trans hok)
  · rw [h6] at hok; exact Bool.noConfusion (j5.symm.trans hok)
  · rw [h7] at hok; exact Bool.noConfusion (j16.symm.trans hok)
  · rw [h8] at hok; exact Bool.noConfusion (j17.symm.trans hok)
  · rw [h9] at hok; exact Bool.noConfusion (j20.symm.trans hok)
  · rw [h10] at hok; exact Bool.noConfusion (j22.symm.trans hok)
  · rw [h11] at hok; exact Bool.noConfusion (j7.symm.trans hok)
  · rw [h12] at hok; exact Bool.noConfusion (j0.symm.trans hok)
  · rw [h13] at hok; exact Bool.noConfusion (j18.symm.trans hok)
  · rw [h14] at hok; exact Bool.noConfusion (j11.symm.trans hok)
  · rw [h15] at hok; exact Bool.noConfusion (j1.symm.trans hok)
  · rw [h16] at hok; exact Bool.noConfusion (j6.symm.trans hok)
  · rw [h17] at hok; exact Bool.noConfusion (j14.symm.trans hok)
  · rw [h18] at hok; exact Bool.noConfusion (j19.symm.trans hok)
  · rw [h19] at hok; exact Bool.noConfusion (j3.symm.trans hok)
  · rw [h20] at hok; exact Bool.noConfusion (j13.symm.trans hok)
  · rw [h21] at hok; exact Bool.noConfusion (j15.symm.trans hok)
  · rw [h22] at hok; exact Bool.noConfusion (j10.symm.trans hok)
