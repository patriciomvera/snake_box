import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
def idxTree : Idx4 := (.node (.node (.node (.node (.node (.tip 0) (.tip 1) (.tip 0) (.tip 0)) (.node (.tip 5) (.tip 9) (.tip 5) (.tip 5)) (.node (.tip 13) (.tip 14) (.tip 13) (.tip 13)) (.tip 15)) (.node (.node (.tip 16) (.tip 21) (.tip 16) (.tip 16)) (.node (.tip 35) (.tip 39) (.tip 35) (.tip 35)) (.node (.tip 42) (.tip 50) (.tip 42) (.tip 42)) (.tip 52)) (.node (.node (.tip 60) (.tip 61) (.tip 60) (.tip 60)) (.node (.tip 64) (.tip 65) (.tip 64) (.tip 64)) (.tip 68) (.tip 81)) (.node (.node (.tip 83) (.tip 93) (.tip 83) (.tip 83)) (.node (.tip 96) (.tip 110) (.tip 96) (.tip 96)) (.tip 111) (.tip 112))) (.node (.node (.node (.tip 119) (.tip 150) (.tip 119) (.tip 119)) (.node (.tip 171) (.tip 175) (.tip 171) (.tip 171)) (.node (.tip 186) (.tip 198) (.tip 186) (.tip 186)) (.tip 199)) (.node (.node (.tip 202) (.tip 203) (.tip 202) (.tip 202)) (.node (.tip 204) (.tip 218) (.tip 204) (.tip 204)) (.node (.tip 223) (.tip 225) (.tip 223) (.tip 223)) (.tip 226)) (.node (.node (.tip 227) (.tip 237) (.tip 227) (.tip 227)) (.node (.tip 249) (.tip 253) (.tip 249) (.tip 249)) (.tip 256) (.tip 257)) (.node (.node (.tip 268) (.tip 282) (.tip 268) (.tip 268)) (.node (.tip 292) (.tip 293) (.tip 292) (.tip 292)) (.tip 294) (.tip 295))) (.node (.node (.node (.tip 296) (.tip 326) (.tip 296) (.tip 296)) (.node (.tip 328) (.tip 343) (.tip 328) (.tip 328)) (.node (.tip 350) (.tip 361) (.tip 350) (.tip 350)) (.tip 364)) (.node (.node (.tip 366) (.tip 367) (.tip 366) (.tip 366)) (.node (.tip 368) (.tip 369) (.tip 368) (.tip 368)) (.node (.tip 370) (.tip 371) (.tip 370) (.tip 370)) (.tip 372)) (.node (.node (.tip 374) (.tip 376) (.tip 374) (.tip 374)) (.node (.tip 398) (.tip 401) (.tip 398) (.tip 398)) (.tip 423) (.tip 442)) (.node (.node (.tip 457) (.tip 480) (.tip 457) (.tip 457)) (.node (.tip 481) (.tip 482) (.tip 481) (.tip 481)) (.tip 485) (.tip 497))) (.node (.node (.node (.tip 499) (.tip 519) (.tip 499) (.tip 499)) (.node (.tip 520) (.tip 521) (.tip 520) (.tip 520)) (.node (.tip 523) (.tip 537) (.tip 523) (.tip 523)) (.tip 542)) (.node (.node (.tip 543) (.tip 544) (.tip 543) (.tip 543)) (.node (.tip 545) (.tip 546) (.tip 545) (.tip 545)) (.tip 547) (.tip 548)) (.node (.node (.tip 549) (.tip 550) (.tip 549) (.tip 549)) (.node (.tip 567) (.tip 569) (.tip 567) (.tip 567)) (.tip 584) (.tip 585)) (.node (.node (.tip 587) (.tip 612) (.tip 587) (.tip 587)) (.node (.tip 626) (.tip 627) (.tip 626) (.tip 626)) (.tip 629) (.tip 648)))) (.node (.node (.node (.node (.tip 649) (.tip 654) (.tip 649) (.tip 649)) (.node (.tip 655) (.tip 657) (.tip 655) (.tip 655)) (.node (.tip 658) (.tip 660) (.tip 658) (.tip 658)) (.tip 662)) (.node (.node (.tip 663) (.tip 665) (.tip 663) (.tip 663)) (.node (.tip 666) (.tip 667) (.tip 666) (.tip 666)) (.node (.tip 668) (.tip 669) (.tip 668) (.tip 668)) (.tip 670)) (.node (.node (.tip 690) (.tip 694) (.tip 690) (.tip 690)) (.node (.tip 697) (.tip 698) (.tip 697) (.tip 697)) (.tip 699) (.tip 701)) (.node (.node (.tip 707) (.tip 709) (.tip 707) (.tip 707)) (.node (.tip 711) (.tip 714) (.tip 711) (.tip 711)) (.tip 717) (.tip 718))) (.node (.node (.node (.tip 719) (.tip 720) (.tip 719) (.tip 719)) (.node (.tip 722) (.tip 728) (.tip 722) (.tip 722)) (.node (.tip 730) (.tip 732) (.tip 730) (.tip 730)) (.tip 735)) (.node (.node (.tip 736) (.tip 738) (.tip 736) (.tip 736)) (.node (.tip 742) (.tip 751) (.tip 742) (.tip 742)) (.node (.tip 762) (.tip 765) (.tip 762) (.tip 762)) (.tip 768)) (.node (.node (.tip 769) (.tip 802) (.tip 769) (.tip 769)) (.node (.tip 817) (.tip 833) (.tip 817) (.tip 817)) (.tip 834) (.tip 876)) (.node (.node (.tip 880) (.tip 881) (.tip 880) (.tip 880)) (.node (.tip 896) (.tip 903) (.tip 896) (.tip 896)) (.tip 951) (.tip 952))) (.node (.node (.node (.tip 955) (.tip 956) (.tip 955) (.tip 955)) (.node (.tip 988) (.tip 991) (.tip 988) (.tip 988)) (.node (.tip 994) (.tip 1026) (.tip 994) (.tip 994)) (.tip 1029)) (.node (.node (.tip 1048) (.tip 1071) (.tip 1048) (.tip 1048)) (.node (.tip 1090) (.tip 1098) (.tip 1090) (.tip 1090)) (.tip 1100) (.tip 1103)) (.node (.node (.tip 1105) (.tip 1107) (.tip 1105) (.tip 1105)) (.node (.tip 1112) (.tip 1116) (.tip 1112) (.tip 1112)) (.tip 1117) (.tip 1118)) (.node (.node (.tip 1145) (.tip 1148) (.tip 1145) (.tip 1145)) (.node (.tip 1156) (.tip 1167) (.tip 1156) (.tip 1156)) (.tip 1168) (.tip 1170))) (.node (.node (.node (.tip 1178) (.tip 1184) (.tip 1178) (.tip 1178)) (.node (.tip 1185) (.tip 1201) (.tip 1185) (.tip 1185)) (.node (.tip 1203) (.tip 1204) (.tip 1203) (.tip 1203)) (.tip 1208)) (.node (.node (.tip 1211) (.tip 1214) (.tip 1211) (.tip 1211)) (.node (.tip 1217) (.tip 1218) (.tip 1217) (.tip 1217)) (.tip 1223) (.tip 1224)) (.node (.node (.tip 1227) (.tip 1232) (.tip 1227) (.tip 1227)) (.node (.tip 1235) (.tip 1237) (.tip 1235) (.tip 1235)) (.tip 1241) (.tip 1244)) (.node (.node (.tip 1248) (.tip 1268) (.tip 1248) (.tip 1248)) (.node (.tip 1290) (.tip 1291) (.tip 1290) (.tip 1290)) (.tip 1320) (.tip 1323)))) (.node (.node (.node (.node (.tip 1344) (.tip 1347) (.tip 1344) (.tip 1344)) (.node (.tip 1353) (.tip 1354) (.tip 1353) (.tip 1353)) (.node (.tip 1364) (.tip 1365) (.tip 1364) (.tip 1364)) (.tip 1366)) (.node (.node (.tip 1381) (.tip 1395) (.tip 1381) (.tip 1381)) (.node (.tip 1398) (.tip 1405) (.tip 1398) (.tip 1398)) (.node (.tip 1406) (.tip 1407) (.tip 1406) (.tip 1406)) (.tip 1431)) (.node (.node (.tip 1439) (.tip 1443) (.tip 1439) (.tip 1439)) (.node (.tip 1455) (.tip 1456) (.tip 1455) (.tip 1455)) (.tip 1457) (.tip 1490)) (.node (.node (.tip 1499) (.tip 1502) (.tip 1499) (.tip 1499)) (.node (.tip 1507) (.tip 1511) (.tip 1507) (.tip 1507)) (.tip 1513) (.tip 1519))) (.node (.node (.node (.tip 1520) (.tip 1521) (.tip 1520) (.tip 1520)) (.node (.tip 1527) (.tip 1535) (.tip 1527) (.tip 1527)) (.node (.tip 1540) (.tip 1541) (.tip 1540) (.tip 1540)) (.tip 1544)) (.node (.node (.tip 1546) (.tip 1549) (.tip 1546) (.tip 1546)) (.node (.tip 1550) (.tip 1552) (.tip 1550) (.tip 1550)) (.node (.tip 1558) (.tip 1560) (.tip 1558) (.tip 1558)) (.tip 1563)) (.node (.node (.tip 1580) (.tip 1594) (.tip 1580) (.tip 1580)) (.node (.tip 1595) (.tip 1596) (.tip 1595) (.tip 1595)) (.tip 1608) (.tip 1609)) (.node (.node (.tip 1610) (.tip 1611) (.tip 1610) (.tip 1610)) (.node (.tip 1628) (.tip 1630) (.tip 1628) (.tip 1628)) (.tip 1631) (.tip 1632))) (.node (.node (.node (.tip 1633) (.tip 1648) (.tip 1633) (.tip 1633)) (.node (.tip 1663) (.tip 1676) (.tip 1663) (.tip 1663)) (.node (.tip 1677) (.tip 1679) (.tip 1677) (.tip 1677)) (.tip 1680)) (.node (.node (.tip 1694) (.tip 1695) (.tip 1694) (.tip 1694)) (.node (.tip 1707) (.tip 1708) (.tip 1707) (.tip 1707)) (.tip 1709) (.tip 1710)) (.node (.node (.tip 1712) (.tip 1713) (.tip 1712) (.tip 1712)) (.node (.tip 1714) (.tip 1715) (.tip 1714) (.tip 1714)) (.tip 1716) (.tip 1717)) (.node (.node (.tip 1718) (.tip 1721) (.tip 1718) (.tip 1718)) (.node (.tip 1723) (.tip 1725) (.tip 1723) (.tip 1723)) (.tip 1727) (.tip 1729))) (.node (.node (.node (.tip 1731) (.tip 1766) (.tip 1731) (.tip 1731)) (.node (.tip 1772) (.tip 1774) (.tip 1772) (.tip 1772)) (.node (.tip 1778) (.tip 1816) (.tip 1778) (.tip 1778)) (.tip 1817)) (.node (.node (.tip 1818) (.tip 1819) (.tip 1818) (.tip 1818)) (.node (.tip 1820) (.tip 1821) (.tip 1820) (.tip 1820)) (.tip 1829) (.tip 1830)) (.node (.node (.tip 1832) (.tip 1833) (.tip 1832) (.tip 1832)) (.node (.tip 1834) (.tip 1836) (.tip 1834) (.tip 1834)) (.tip 1839) (.tip 1853)) (.node (.node (.tip 1854) (.tip 1855) (.tip 1854) (.tip 1854)) (.node (.tip 1858) (.tip 1860) (.tip 1858) (.tip 1858)) (.tip 1863) (.tip 1890)))) (.node (.node (.node (.node (.tip 1903) (.tip 1927) (.tip 1903) (.tip 1903)) (.node (.tip 1980) (.tip 2024) (.tip 1980) (.tip 1980)) (.node (.tip 2025) (.tip 2026) (.tip 2025) (.tip 2025)) (.tip 2027)) (.node (.node (.tip 2028) (.tip 2029) (.tip 2028) (.tip 2028)) (.node (.tip 2037) (.tip 2038) (.tip 2037) (.tip 2037)) (.node (.tip 2044) (.tip 2048) (.tip 2044) (.tip 2044)) (.tip 2051)) (.node (.node (.tip 2053) (.tip 2054) (.tip 2053) (.tip 2053)) (.node (.tip 2061) (.tip 2066) (.tip 2061) (.tip 2061)) (.tip 2069) (.tip 2071)) (.node (.node (.tip 2073) (.tip 2075) (.tip 2073) (.tip 2073)) (.node (.tip 2076) (.tip 2077) (.tip 2076) (.tip 2076)) (.tip 2078) (.tip 2079))) (.node (.node (.node (.tip 2080) (.tip 2081) (.tip 2080) (.tip 2080)) (.node (.tip 2112) (.tip 2132) (.tip 2112) (.tip 2112)) (.node (.tip 2134) (.tip 2136) (.tip 2134) (.tip 2134)) (.tip 2142)) (.node (.node (.tip 2158) (.tip 2159) (.tip 2158) (.tip 2158)) (.node (.tip 2160) (.tip 2164) (.tip 2160) (.tip 2160)) (.node (.tip 2174) (.tip 2177) (.tip 2174) (.tip 2174)) (.tip 2178)) (.node (.node (.tip 2180) (.tip 2187) (.tip 2180) (.tip 2180)) (.node (.tip 2198) (.tip 2200) (.tip 2198) (.tip 2198)) (.tip 2229) (.tip 2231)) (.node (.node (.tip 2235) (.tip 2241) (.tip 2235) (.tip 2235)) (.node (.tip 2247) (.tip 2322) (.tip 2247) (.tip 2247)) (.tip 2323) (.tip 2324))) (.node (.node (.node (.tip 2346) (.tip 2351) (.tip 2346) (.tip 2346)) (.node (.tip 2357) (.tip 2358) (.tip 2357) (.tip 2357)) (.node (.tip 2385) (.tip 2386) (.tip 2385) (.tip 2385)) (.tip 2387)) (.node (.node (.tip 2388) (.tip 2389) (.tip 2388) (.tip 2388)) (.node (.tip 2397) (.tip 2398) (.tip 2397) (.tip 2397)) (.tip 2399) (.tip 2401)) (.node (.node (.tip 2403) (.tip 2405) (.tip 2403) (.tip 2403)) (.node (.tip 2406) (.tip 2419) (.tip 2406) (.tip 2406)) (.tip 2426) (.tip 2428)) (.node (.node (.tip 2430) (.tip 2475) (.tip 2430) (.tip 2430)) (.node (.tip 2478) (.tip 2489) (.tip 2478) (.tip 2478)) (.tip 2511) (.tip 2512))) (.node (.node (.node (.tip 2518) (.tip 2527) (.tip 2518) (.tip 2518)) (.node (.tip 2532) (.tip 2534) (.tip 2532) (.tip 2532)) (.node (.tip 2535) (.tip 2536) (.tip 2535) (.tip 2535)) (.tip 2538)) (.node (.node (.tip 2539) (.tip 2541) (.tip 2539) (.tip 2539)) (.node (.tip 2544) (.tip 2546) (.tip 2544) (.tip 2544)) (.tip 2548) (.tip 2550)) (.node (.node (.tip 2552) (.tip 2556) (.tip 2552) (.tip 2552)) (.node (.tip 2558) (.tip 2560) (.tip 2558) (.tip 2558)) (.tip 2561) (.tip 2581)) (.node (.node (.tip 2597) (.tip 2603) (.tip 2597) (.tip 2597)) (.node (.tip 2620) (.tip 2624) (.tip 2620) (.tip 2620)) (.tip 2626) (.tip 2665)))))

def s0 : Store4 := build4 bankFn idxTree

set_option maxRecDepth 65536 in
theorem idx_ok : allLt 2681 idxTree = true := by decide +kernel

set_option maxRecDepth 65536 in
def p0 : Prog := (q (q (q (q (pg 4 0x421afc35f00210d761ae801086b70d6c0f4435986b207a21abc35700210d561aa801086a70d4c008437986f203621dec3bd01350ef603a802a87770eec04d43bb83aa00aa1dcc3b901350ee60aa802a876f0edc10d43b785aa062a1dac3b504350ed606a818a87670ecc10d43b384aa062a1d8c3b104350ec602a818a875f081415d43ad800a0aea1d5c2fb05750ea607d82ba874f09ec15d43a580f60aea1d1c1db05750e860ad82ba873f0b6c15d439d81b60aea1cdc25b01750e6602d80ba872f06ec05d4395827602ea1c9c23b01350e4601d809a871f066c04d438d8636026a1c5c11b01350e2614d821a870f012c1004385835608021c1c32b00010e06095802a86ff0aac0c5437d8156062a1bdc22b03150de6021801086ef01441004375836208021b9c33104010dc6098800086df0ac4000436d816200021b5c23100010da6088801086cf0a440f44365812207a21b1c21100210d86054820086bf08a4100435d805208021adc18900010d66184800086af0784100435582c208021a9c2e104010d461608200869f0304100434d848208021a5c04104010d260d08000868f0c840004345824208021a1c2a104010d060508200867f0884100433d8042080219dc18104010ce61808200866f0404100433585020002199c0810001) (pg 4 0x111607a80c688870bd401e443f84ea0b1a220c441087d11060928441864a07fa21fc43f04fd10fe152807e887b10f401e443d85ea0c1a21dc0f503b910e603380ce886f10c4109443581c205a2219c01b013510c60f9821a885f05cc10d442d85e6086a215c0f3013510a6139821a884f01cc10d442583a6026a211c15301351086169809a883f034c04d441d84a6086a20dc053043510660d9821a882f04cc10d44158566086a209c11301351046149809a881f024c04d4387870e0aea1c2c38505750e0e1c180ba881b0c2c015440b821600aa204c28b0055101e045818a880b082c0c544038016062a200c1e303150ffe0b1818a87fb038c01543fb84c600aa1fcc06300550fde0e1818a87eb050c0c543f38586062a1f8c0c303150fbe121818a87db068c01543eb864600aa1f4c12300550f9e151802a87cb028c01543e3844600aa1f0c02303150f7e0c1818a87bb0c0c0c543db8206062a1ecc28303150f5e041818a87ab080c0c543d384b2062a1e8c05903150f3e0dc818a879b04e40c543cb8572062a1e4c0b903150f1e11c818a878b00e40c543c38332062a1bbc37705750dd61ba82ba86e70dcc15d437186e202ea1b7c36f01750db61b680ba86d70dac05d43c1878200aa1e0c19101350efe1df818a877f0c4410d436186c2)) (q (pg 4 0xedc06244a7876e0512252c3bd03990e0e1c180ca89470eec08a44a1877a01b224fc3bb052912761dd831486b70d6c064435986b20aa21a9c35301110e1e1c382ca89370edc24dc2a50589126613a80dc892f1254193449584ea03f2233c46700ad124e1e98491876e0b12247c3b7091f0f34247c185018912360fa8206891700740be4489803a0af2243c1e7065d0d4621282e8890b0b9c242434b87820d2e1a58350886b0f0421a433f82ce0cfa242c0e7067d0d0e1a1801886870d0c0f84483841e120e007833e890303d40534445876e11162228144888b111404a4445888a041a1bfc1fd06fd0d461a882e888ff11fc163447f84ea0a1a23ec40b08fb05b405a445182ea061a1c8c30502890e4e1fd839387260e461c88451871e1146106845088f70edc23dc2a5046911de13a829c88f311e423b447987ca11e61f682fe88ef11dc10f447787ce007a23ac20f061d11ce1da8473831a0932238c3c101d111be173810e88db0b9c0cb446b875a0892234c3bd0299119e03380b688cb0c341264463829e0e02230c455022d117e17380ee88bb0ed4126445188a2116e1f5806c88b3019c02744578872045a22ac06700ad114e07a813c88a3114418a4451888e0c5a227c1750479113600e815c88970b9c167444985ea0bf2223c267056d) (pg 4 0x119c24f446b826e11ae10b846a875b0eb424f43ad875a1272235c46b093d11ae235849c89f30594234436383da0d8e00a836289ef0b5c27bc03109ef03dc27bc23f090913d620481f889e7104415f44f1815a12ea277c36b09df0dbc17844ed87ca13b60a484b8895f103425744e588de139627284b689cb10d427244eb804e1242274c0e109cf098419f447f88fe127223fc47f093d11fe142847f84da11fe23f84a888ff11fc25e44e584c212121d9c3cd076511961ec846486a30fb41a8437986c20de2260c1e709810e960f383a4867f079c19f44e383ce0a5a270c1e7045d12fe17384be89bf0b9c13744dd85ce01ba26dc2e7055d1366173802e89af0bd409344d585ea0a9a269c2f500f90d8e107836289a3083c04744cf84ce093a266c01d04b90e260fa8388899707d408e44c983ea0272263c1f5043913160fa8006898709d412344c1802e02121d2c16f074912fe17783a4872307bc1d24381839e0e021b1c18f06c50e26043838888fb0eec23e43b387660e42232c3b508c90d461e0835088f710c423d445b877a116a25ec3b1006912ee1d8823486f30ddc1bc4385870a092a25cc3c105d112de1e08168896b0ed406643b9877206d2259c37502a10dce1b980d089630ee405a44af877204d2256c3b9056912ae1df81088953))) (q (q (pg 4 0xe9e20883a7874e0d161a2838580660e12213c42707111136226822688e70f64239442f880a10ba1f0c3e108390d4e229810686d30f640cf434d869a0da61b4835289fb052427e450f87d2143e211850f86521392286c325092111860d6846188c21292230c4610771101e203850d893214361e1850d86da14361b780988a170c94254436786ce0d6a282c3cd0a0b0614253441d883a12d2284c46f0a1308fc284c0f70a130b5c284c0310a13142425b45098a1212e2284c2490a131424282c505033d14160a485058a0a1212282c1a90a0914261b8850986da14261eb80f8892f125c17c4507865212da282c3290a0b14140df450584ca0c7a281c36d08e30dac0e844f188160ee2217c42f09e112b61e984ad86de12b61b684ad841212b61928298875f0ebc25643af875e0ee21a0c34108e10d061a084b886e706bc1b9c0af06870d0c1b9c37303e1140620d845c89ff11bc27fc4fd090913f613084b886c30bac009435d86ba09da1afc43906bd13e623684f989f212fa1afc35f06c30d84001435d86be0d761ae847089f70f9c27dc1ad0949115e22b84a488af115c0fc43a984a2076225dc40509750de61bc84ac86f30de41dc437985da0de60b6837986f20ea61d4804487530ea40fc4473882e11ca24fc26509690d8e1b1849e88cf) (pg 4 0x148e1ef81d08a430c14078448589fa121228fc2850a250cfe27e833e8a3b0b4427f445d880a1176016847a8923110c2484417882e1176086845c89230c1c248451b885a146e11982128a33029425444ff841213fe19284fe8a2f0dc40bc4345830a0d12217c2a5085d13fe20084ff878e04621a0c423068311bc1a0c34109fd144623785118a221392288c4fd0a210e161f383848a2b00c428ac2d70905144e1e984a68a2306a424244ab878a12aa231c3fd08c5142e24a850b864e11ca255c20909550d861b0850a883b00242554385865a11a21bfc287092110d6194843489f313e425f44f9825a13e21f7c3d106cd0d8e164836287ff08dc2344367820a129a24dc3d10935143e1c7849c8a030f7c280433b889e069a19cc339067511861f3846087530f6c1d444fd87ca13f21bcc40b06f113fe21184fe874f108c1d344e58846139219dc33b0a1d115e205845689fb108c27e450b878e142a21ac42308690d1e1a3836687630ec41ffc3ff07df0fbc1bf43af875e01121a2c3cd068b0d142534345868a089a1a2c4cd02e112ee21884ba88af06b422bc3e708ad0ea61f883a889430dbc078445786ee115e1ba8456874f0fa41d3c04909c91186205846088bf134c0de44dd8842137626e845f88da117e22f83a7874e12821d3c3a70395)) (q (pg 4 0xd261a4801286930d240f5434986920e0a1f9c3f306b111361ef844c893f106424f436586ca0d62226c44d0969113628880468a23122419ec3cf0a050cde19b833c8a2b03dc28a43e587ca14421e2c3c5089914961e885248a470f4429143cb879613ba20ec3cb0839141e1f48506867b0cf419c4515847e1452213c3bf084d0fde1fb852087ef113414f435386de0d4e1b5835386a60fda1a9c3530765142e285819e8a17142c02f450b8a160f62226c44d09591136226850c87130efc1c44467871e119e1c6846788ce12ba21ac43508b510d621a8236886b11d421ac435088f111c18b4447888e13a6274803689d30834274c3fb09d313a41b1c36309cd0d8e1b1848286c70e3c1b1c36306a10d8e094836289cf108c273c43509cf139c25b44fd88ea13f621a84fd89fa120a242c46f090b0ce424243d986da0f661b883d987b2017a1ecc3d9033d1486207813e87ef0fdc29043a18742138e1d184e389c613ea271c4e3006d138e2718527871a149e2078526867f0cfc01b433f867e08da19fc475067d14a60e081f686bf0d7c1ae435f86be0bda1afc35f051d0d7e0d6835e8a4f011423044a186d6128219fc435067d116e210845b841a116a292c3df08e30db4238c0bd08e113be00484ef830a13ba1ecc40107b306341ecc3d905f1) (q (pg 4 0x14462888226891f089c2474349898a0d262468348893f0f7c24fc36b093f0ccc24fc031093f0db424fc36f093f0dc424fc2d7093f03dc24fc23f093f127c0cf449f893e0f961f281be87cb10ac1f2c3e507c50f961e883e587ca148a1f2c3e501790f961f2819c87cb110c1f2c4c907cb10ec1f2c30707cb0f9425343e5850a0f960e083e587ca07da1f2c45307cb0f941b2c365013d0d9609b836587fa0d961b2849c86cb07141f9c3f303b10fce1f9807888a70fc4229c45306cb10ec1b2c36504e10d961b2815887c7127c1f1c3e3037d0f8e21583e387c6067a1f1c23f07c703dc1f1c2d707c70e6c1f1c39507c70db41f1c03107c70dac1f1c21507c70f8c18f43e387f60f8e1f18481811a12061e884818902148a240c4810339120622184818912120624083e1860e0f8602383e185ca0f861f084a687c30f84287c2850a1f143c0fb450f8a1e1272287c4fd036d127e20c849f893e067a24fc23f093f03dc24fc2d7093f0db424fc031093f0dac24fc3df093f0f4424fc49f0a45127e221849f8912127e183849f808e127e24f84a6893f127c287c50f0969143e142850f8a1e0c7a287c1c50a1f0fec287c1c10a1f143c0fb450f890a143e09b850e873b0ff41cec071073b0e741b9c02506e50e5e1cb8359898a0d66246835984d6) (pg 4 0xeb61af83ad847e0eb60bd83ad83f60eb620983ad881e0eb61c783ad871a0eb61d683af875e133a1d6c031075b0eb429443ad80d20eb621183ad893e0eb623c83ad875a14121d6c3c9075b0d7c1d6c23f075b05ec1d6c1fb075b0e3c1d6c137075b0eb41c8c391063d0e461ed83918a220e461c88512872313c41c844f1882213c60c282be879303dc1e4c2d7079306541e4c23f07930f2428243c982f60f260fd83c9881e0f261c783c9893e0f261e48528879301a41e4c47907930f24267c441099f04dc267c4cf0925133e1ed84cf899e0c7a267c03107590f2620883c9881e0f261e484ce86f310341dd4439854a124a267c49f099f133c29444cf80d2133e23c839187820e46231809e868b04941bf445788ae057a1bfc40706fd0f261e4834586d60d161a28384868b0d1415f434580120d161be8344870b0e142484385854a04fa1d6c3fb07590d7e1af817686bf102c1af43ad88460eb627e83ad841a0eb611b83ad875a0e161c283908a0b127c12f443d86da10f61b5843d887a074221ec43d0a0912461b6849186d6124624881d087cf0f9c267c257099f025c267c1ad099f133c27d44cf899e0c5a267c4cf022d133e267843988720de2231c40907770eec23143af835a0ebe20583af84ae0ebe04b83af875e13c2249c5110925))))) (q (q (q (pg 4 0xf2620a84268847108c0cf442385ae108e21185288847108c1e4c3c90a090f261e4839f873e115e22b835f80d20d7e24f835f88f20d7e1af841388260e36207838d871a118e23183a187420b7a1d0c42307430e841f3c43507cd118e231852888c7118c28244638792118e1cf846380d2118e24f846388f2118e1e0846388c6146628c809e8a33108c28cc3d10a33104428cc38d0a3313c428cc51905bd146628c82be8a3314641e545198a32118228cc4cd0a33089c28c439f81ee0e7e16b839f832a0e7e207839f873e110622084eb87a213ae20884eb880e13aa203c48d080f131c203c407053d101e203813e880f101c1b0c361057d0d86218836184120d861b084aa86c30a1c1b0439f873e14a21cfc3c1073f127c1cfc069073f11e41cfc463073f0e7c282439f87920e7e209839f88220e7e10b839f80620e7e1cf833e873f0e7c1d1c3a3091f123c0ef448f844a123e247839387260c7a19fc33f0a510cfe1e0833f893e0cfe034833f88f20cfe231833f867e141219fc3c9067f0cfc250c4a1063d1286247809e891f0fc4247c3d1091f1044247c40f091f13c4247c48f027d123e24782be891f123c250448f854a123e266848e867f0cfc22d43c985ae0f261e48528879301a41e4c4230793127c1e4c47907930f2428243c98792) (pg 4 0x117e22f83a8891b132c04f43a986e20ea61d4809e89e7132c279c05d09e710441e5c3cb013d0f2e1e582be8997132c27944cb87a6132e265848d891a11c2246c0eb091b12341ccc399053d0e661eb83998732101e20382de880f0494203c40f080d0e661cd8399873211261b8844986da11260268449832a1126224852088931004224c44909fd112619284498412112622482dc8893112426bc4d70a37146c07c451b8a360be228dc51b0559132e1c784cb899613ca265c3d30997132c29444cb8782132e1f684cb89960eea265c2e30997132c23844cb86f2132e26582de89970f5c265c06909970ff4265c1370997052c265c4cb0a41132e26584c5898a0efe24683bf87320efe1b883bf86da0efe19a83bf876e0efe1df8431842a10c615284318862105620a847e882b083420ac00d082b105418f4415882a06fa20ac41507a9105620a8426882b0a1420ac41507070e0c251438387060d1e1368347868e10da1a3c34709790d1e1a3848b8916071a245c48b01f111c61eb8470868701c41a1447f886211fe152847e87ab0f54261c2a5098710c4261c4c30951130e26182868987130c01344c388a2130e261843f887e0ec61d8842f885e117622e84ba88bb11741cbc39709790e5e1cb8349845a0d261a480ec869301ac1a4442d885a)) (q (pg 4 0x145a272c23f09cb139429444e589ca0ea2272c03109cb0b5c1d5c46d075710841d5c3ed07570eac1a043ab875613921d5c3ab09bf137c25244df84d2137e26f84dc89bf02cc26f43ab88da0eae21083ab87da0eae1d5834087570eac27243ab875612921d5c26907570eac26e434b83820d2a26cc4d909a30834268c16509a3134425f44d180e21346268839c89a313441a144d189a20d361a6812e869b0d3422cc45906310d3e1a784b286970d2c1ae434b87da09da1a1c3fd0685137e26f834b88de0d2e1a583868753103c1d4c3a909190ea61d484cb89960fc61f884f287e303dc1f8c2d707e300c41f8c3d707e30fc409f43f187e21336266831e899b0fac266c3fb099b08fc266c245099b0f3c266c38f099b1044266c4f1099b13341e544cd899a11aa266c4cd086b070421ac1fb086b089c21ac43503ed10d621a84a8886b10d41cdc2a505bd0fc602683f1842a0fc61f8839b873604fa1cdc39b072b0e541dbc371076f0dac1dbc3b7098f131c269c3cf09a71044269c4d308bd134e27884d389a60f2a269c4d3057d134e26981bc89a71334269c4d30839134e26984d589aa0e261138389871205621c4c38901c90e261c484a887130c4c1c4c193071305ac1c443a989960ea60e283a9841a0ea622f831e88bf104422fc45f0795) (q (pg 4 0x121e23c848783f6121e24384f8890f05b4243c1a5090f121c233c467063d119e1fd8467841a119a243c411090f1084243c4f1090f121c2114487809a121e23c848788da121e24384b1896211a2258c1ad033d121e1ed848785b2121e210848789e2121e2438422890f121c1d5448782f6121e026848788f2121e0fd8487890e13e2243c1a5090f1034243c3d1090f05b4243c2cd090f121c2584487890e035a243c48709c3138421e43ab88da0eae21083ab87560e9627d801e8687104421e4345868a0b7a21ec43d057d10f621e809e870b0f441c2c38505bd1386270834382ca0d0e0f2834386860e921a1c02506851146228847a88a311440a3445188a2126a1d5c40f075513c627883ec89e30f5c278c3cf09e31444278c4f1094d0fb620783ed83820fb61f68499893204fa24cc3d70933126419e449989320c7224cc4990a3b147414f43ed80620fb61e783ed87ae0fb607b83ed87da13921f6c3ed06790fb622183ed860e0fb61f684a687db0a141f6c3ed09250fb61f6831c87db12541f6c2d707db05ec1f6c1fb07db0fb40fb43ed87da027a1f6c23f07db0fb426dc0a509b7136c1d444db81ee136e1eb84db89b60d3e236834f85120d3e13c834f88420d3e1a78340869f09241a7c34f09b3136428bc51708d1145e146851786da) (pg 4 0x10ec0ce443b88760fce1f980bc87e713241f9c37107e70ccc1f9c36b07e5106620c844d84ca11321dac411076910161b5840586da10161b88405880a0b7a202c4050a4510161868405880a1496292831c8a4b125417c442d89e2097a1dac3b504bd0ed61da805e876b0ed40df43b5876a0afa1dac3b5085b10b429244f1881e13c627884218842108a210c46f084310841a5c34b078b0f1422543c5878a04fa225c23f08970704225c03108970b5c225c44b08f313c423cc04d08f311e4236c46d084511b6236837588420dd61ba8485890a0c7a242c20d090b12142344485851a1216242837a890b12140fb437b86f603fa1bdc37b02fd0dee1bd843886f70dec228437588960dd61ed8384887310e407f4439887205fa225c4f108970134225c4790897112c211444b88960dd61ba835486eb0dd41bbc37709eb13d401f44f589ea047a27ac1ad09e90d562788355809a0d5623c835586aa108a1aac46d06ab10841aac355090d0d561aa835786ae147e28f80768a3f147c0ab451f8a3e13ea28fc1ad0a3f07ec28fc17b0a3f147c234451f8a3e13e228fc20d0a3f05b428fc1a50a3f147c0eb451f8a3e11f228fc3db0a3f147c06b451f8a22147e28f84c0890f121c14f44878842121e2788487890e108a243c4870755121e0bd8487809a)))) (q (q (pg 4 0x13f601884fc890700c4241c0f7090514461b5851186da148a25ac3df09690f6e27883db87b6037a1edc3db0a231044288c3d3057d0f4e1e985118a220d9a278c0f709e10cee19d852286770cec23944f1838213c627881f689e313c41e7c3cf07ed13c6278841988320e9e1d3831e874f0fa41d3c3a708590e9e11f83a785ae0e9e01883a7874e0de21d3c3a7066f0cdc207c40f0681103e20784f6881f103c1dac1c9076b0ed409f437986f20c7a1bcc3e906f30f041bcc3cf06f30f7c1bcc379093d0de61bc840486f30de41a14419883210b220cc41908030f3c200c401093d1006200829e88031004290440188020dbe1b7850386da140e1ed85038412140e28182188a07140c16e45038886140a20cc40f0833070420cc419085710ac0df442b88560cce1b8833386de0cce1b6833386660cd619a847786d611de1e7847788ee127a23bc3db08ef11dc1c2447788ee124a23bc4770a4511de2068477814a11de288847788ee144a23bc477063911de23b80bc88ef11dc0ce4477891211de142847788ee132624a84c98992114e023845388a60ff623983fd87fa027a1fec3fd00bd0ff61fe84338866100e201843a88070714201c4030939100e20180b688071154201c4030771100e1468403880605e2201c40305f1100e201835a8877) (pg 4 0x12562128495892a097a24ac36b092b0db424ac4950a45125624a831c892b1254204c2e308131024205c40b0a11102e205829e8817107c205c40b078d1026204840c881310241b4442580c2109621280be884b0704212c42503ed109621283db87b60fae1f5831e87d70fac1a9c3d106a70d4c208c41105bd104627884118822037a208c411085310a415f442988520f4a214c105085310a41bec37d07af0f5c27ec4fd088913f627e819e89fb071427ec1ad09fb13f41ff435386a60ef61ed831e87b701841ed4353879a0d4e1a982be86a701841a9c353017d0d4e278835386a6037a1a9c35307790d4e1eb83d2879b01841e6c411017d0ef61de83cd879a027a1e6c3cd06a701841a9c353017d0d4e278835386a6037a1dec3bd033d0ef61f583bd877a0fe61fc83c187820f0a1e0c409078307041e0c06107830f040fb43c1878202fa1e0c3c1070313f41c043c387860a7a206c2e3081b1024206c40d06e30dc40cf437186e20b7a205c40b0a150dc61b8849786da125a1fac37107eb0dac1fa4497861a125e24b846489fb08fc27e43db87b602fa23ac23f08eb11d4276c50709db13b4241449187a2124227ec3e909f912d620d84b4878f0f1c1a244fd85ae13f2241c2d709050fd603283f587ea07621e1c12507870f0c1bf44fd81ee)) (q (pg 3 0x110c291444388860f4618383d187a20fbe1f780de87df0fbc1e6c3cd057d0f461e883df884a0f7e1ef825e87bf0dac1efc36d07bf0f7c29143df88860f7e18383df87be129a1efc28507bf0f7c244c48909211226052848989120fa602383e987d20e3e1c783fb89e20fee1fd841b883602fa20dc41b08df11bc25a446f88de1402237c1c508df0a34237c46f093911be237813688df11bc0db446f88de02da237c46f08ab115424ac49507170e2c283c50708eb11d419dc33b09710cee19d851486770cec0cf433b83920cee19d805e871710941c5c38b04bd0e2e1c5841f883e0ee61dc8417882e017a20bc41705bd) (q (pg 1 0x13c6278844f889e037a227c44f07e9113e227827c889f113c288436d82820db61b6852886db0db418f436d884a0db61b6825e86db0db41b5c36b0887) (pg 0 0x61084b109405f4425884a0f761ee825e87bb0f741b643dd87ba))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem bank_eval_ok : (runProg 5 (evenMask 5) (s0, get4 s0 0) p0).2 = 822752278756758136800759356083536961133319857993094848009339392 := by decide +kernel

end ZH5BoolLeaf

open ReplayFast ZH5BoolLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  have hb : Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4 = bankFn := Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4
  have hs0 : Good4 f s0 := by
    unfold s0
    rw [← hb]
    exact good4_build4 hf idxTree idx_ok
  have res : Sat f 822752278756758136800759356083536961133319857993094848009339392 := finish_target 5 5 hs0 p0 bank_eval_ok
  obtain ⟨k, hk, hok⟩ := res
  have hlo : k < 210 := by
    by_contra! hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 822752278756758136800759356083536961133319857993094848009339392 < 2^210 by decide +kernel) (Nat.pow_le_pow_right (by decide) hge))] at hk
    contradiction
  have hc := (show ∀ z : Fin 210, (822752278756758136800759356083536961133319857993094848009339392 : Nat).testBit z.val = true → z.val = 9 ∨ z.val = 17 ∨ z.val = 35 ∨ z.val = 41 ∨ z.val = 80 ∨ z.val = 104 ∨ z.val = 113 ∨ z.val = 168 ∨ z.val = 176 ∨ z.val = 209 by decide +kernel) ⟨k, hlo⟩ hk
  dsimp only at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · rw [h0] at hok; exact Bool.noConfusion (j6.symm.trans hok)
  · rw [h1] at hok; exact Bool.noConfusion (j7.symm.trans hok)
  · rw [h2] at hok; exact Bool.noConfusion (j9.symm.trans hok)
  · rw [h3] at hok; exact Bool.noConfusion (j8.symm.trans hok)
  · rw [h4] at hok; exact Bool.noConfusion (j2.symm.trans hok)
  · rw [h5] at hok; exact Bool.noConfusion (j5.symm.trans hok)
  · rw [h6] at hok; exact Bool.noConfusion (j4.symm.trans hok)
  · rw [h7] at hok; exact Bool.noConfusion (j0.symm.trans hok)
  · rw [h8] at hok; exact Bool.noConfusion (j1.symm.trans hok)
  · rw [h9] at hok; exact Bool.noConfusion (j3.symm.trans hok)
