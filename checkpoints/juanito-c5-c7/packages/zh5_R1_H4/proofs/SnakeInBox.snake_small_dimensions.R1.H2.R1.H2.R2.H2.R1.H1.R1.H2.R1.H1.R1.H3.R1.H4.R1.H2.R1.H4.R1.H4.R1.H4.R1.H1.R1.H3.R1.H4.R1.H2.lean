import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
def idxTree : Idx4 := (.node (.node (.node (.node (.node (.tip 0) (.tip 1) (.tip 0) (.tip 0)) (.node (.tip 4) (.tip 8) (.tip 4) (.tip 4)) (.node (.tip 11) (.tip 15) (.tip 11) (.tip 11)) (.tip 19)) (.node (.node (.tip 23) (.tip 24) (.tip 23) (.tip 23)) (.node (.tip 25) (.tip 48) (.tip 25) (.tip 25)) (.node (.tip 50) (.tip 61) (.tip 50) (.tip 50)) (.tip 68)) (.node (.node (.tip 72) (.tip 78) (.tip 72) (.tip 72)) (.node (.tip 81) (.tip 84) (.tip 81) (.tip 81)) (.node (.tip 105) (.tip 106) (.tip 105) (.tip 105)) (.tip 107)) (.node (.node (.tip 110) (.tip 112) (.tip 110) (.tip 110)) (.node (.tip 113) (.tip 123) (.tip 113) (.tip 113)) (.node (.tip 125) (.tip 144) (.tip 125) (.tip 125)) (.tip 153))) (.node (.node (.node (.tip 156) (.tip 170) (.tip 156) (.tip 156)) (.node (.tip 174) (.tip 195) (.tip 174) (.tip 174)) (.node (.tip 196) (.tip 198) (.tip 196) (.tip 196)) (.tip 199)) (.node (.node (.tip 200) (.tip 201) (.tip 200) (.tip 200)) (.node (.tip 202) (.tip 203) (.tip 202) (.tip 202)) (.node (.tip 204) (.tip 205) (.tip 204) (.tip 204)) (.tip 206)) (.node (.node (.tip 221) (.tip 233) (.tip 221) (.tip 221)) (.node (.tip 237) (.tip 241) (.tip 237) (.tip 237)) (.node (.tip 242) (.tip 243) (.tip 242) (.tip 242)) (.tip 252)) (.node (.node (.tip 263) (.tip 264) (.tip 263) (.tip 263)) (.node (.tip 279) (.tip 295) (.tip 279) (.tip 279)) (.node (.tip 296) (.tip 301) (.tip 296) (.tip 296)) (.tip 311))) (.node (.node (.node (.tip 319) (.tip 320) (.tip 319) (.tip 319)) (.node (.tip 326) (.tip 328) (.tip 326) (.tip 326)) (.node (.tip 330) (.tip 332) (.tip 330) (.tip 330)) (.tip 343)) (.node (.node (.tip 350) (.tip 360) (.tip 350) (.tip 350)) (.node (.tip 362) (.tip 363) (.tip 362) (.tip 362)) (.node (.tip 365) (.tip 366) (.tip 365) (.tip 365)) (.tip 367)) (.node (.node (.tip 368) (.tip 369) (.tip 368) (.tip 368)) (.node (.tip 370) (.tip 371) (.tip 370) (.tip 370)) (.node (.tip 372) (.tip 373) (.tip 372) (.tip 372)) (.tip 374)) (.node (.node (.tip 375) (.tip 376) (.tip 375) (.tip 375)) (.node (.tip 377) (.tip 378) (.tip 377) (.tip 377)) (.node (.tip 390) (.tip 400) (.tip 390) (.tip 390)) (.tip 401))) (.node (.node (.node (.tip 403) (.tip 407) (.tip 403) (.tip 403)) (.node (.tip 415) (.tip 442) (.tip 415) (.tip 415)) (.node (.tip 449) (.tip 455) (.tip 449) (.tip 449)) (.tip 469)) (.node (.node (.tip 480) (.tip 481) (.tip 480) (.tip 480)) (.node (.tip 483) (.tip 485) (.tip 483) (.tip 483)) (.node (.tip 497) (.tip 502) (.tip 497) (.tip 497)) (.tip 509)) (.node (.node (.tip 519) (.tip 520) (.tip 519) (.tip 519)) (.node (.tip 521) (.tip 536) (.tip 521) (.tip 521)) (.node (.tip 557) (.tip 559) (.tip 557) (.tip 557)) (.tip 560)) (.node (.node (.tip 569) (.tip 573) (.tip 569) (.tip 569)) (.node (.tip 581) (.tip 584) (.tip 581) (.tip 581)) (.tip 585) (.tip 589)))) (.node (.node (.node (.node (.tip 606) (.tip 607) (.tip 606) (.tip 606)) (.node (.tip 608) (.tip 609) (.tip 608) (.tip 608)) (.node (.tip 611) (.tip 618) (.tip 611) (.tip 611)) (.tip 620)) (.node (.node (.tip 623) (.tip 624) (.tip 623) (.tip 623)) (.node (.tip 625) (.tip 626) (.tip 625) (.tip 625)) (.node (.tip 627) (.tip 628) (.tip 627) (.tip 627)) (.tip 629)) (.node (.node (.tip 630) (.tip 647) (.tip 630) (.tip 630)) (.node (.tip 648) (.tip 651) (.tip 648) (.tip 648)) (.node (.tip 655) (.tip 656) (.tip 655) (.tip 655)) (.tip 657)) (.node (.node (.tip 658) (.tip 659) (.tip 658) (.tip 658)) (.node (.tip 661) (.tip 662) (.tip 661) (.tip 661)) (.node (.tip 663) (.tip 673) (.tip 663) (.tip 663)) (.tip 676))) (.node (.node (.node (.tip 677) (.tip 681) (.tip 677) (.tip 677)) (.node (.tip 693) (.tip 695) (.tip 693) (.tip 693)) (.node (.tip 697) (.tip 699) (.tip 697) (.tip 697)) (.tip 700)) (.node (.node (.tip 701) (.tip 704) (.tip 701) (.tip 701)) (.node (.tip 707) (.tip 709) (.tip 707) (.tip 707)) (.node (.tip 711) (.tip 714) (.tip 711) (.tip 711)) (.tip 716)) (.node (.node (.tip 718) (.tip 721) (.tip 718) (.tip 718)) (.node (.tip 730) (.tip 732) (.tip 730) (.tip 730)) (.node (.tip 735) (.tip 736) (.tip 735) (.tip 735)) (.tip 737)) (.node (.node (.tip 738) (.tip 751) (.tip 738) (.tip 738)) (.node (.tip 754) (.tip 757) (.tip 754) (.tip 754)) (.node (.tip 762) (.tip 767) (.tip 762) (.tip 762)) (.tip 788))) (.node (.node (.node (.tip 811) (.tip 833) (.tip 811) (.tip 811)) (.node (.tip 877) (.tip 880) (.tip 877) (.tip 877)) (.node (.tip 895) (.tip 896) (.tip 895) (.tip 895)) (.tip 929)) (.node (.node (.tip 953) (.tip 972) (.tip 953) (.tip 953)) (.node (.tip 1005) (.tip 1015) (.tip 1005) (.tip 1005)) (.node (.tip 1054) (.tip 1055) (.tip 1054) (.tip 1054)) (.tip 1073)) (.node (.node (.tip 1076) (.tip 1093) (.tip 1076) (.tip 1076)) (.node (.tip 1097) (.tip 1100) (.tip 1097) (.tip 1097)) (.node (.tip 1101) (.tip 1103) (.tip 1101) (.tip 1101)) (.tip 1107)) (.node (.node (.tip 1110) (.tip 1113) (.tip 1110) (.tip 1110)) (.node (.tip 1139) (.tip 1148) (.tip 1139) (.tip 1139)) (.node (.tip 1167) (.tip 1184) (.tip 1167) (.tip 1167)) (.tip 1185))) (.node (.node (.node (.tip 1191) (.tip 1201) (.tip 1191) (.tip 1191)) (.node (.tip 1213) (.tip 1216) (.tip 1213) (.tip 1213)) (.node (.tip 1217) (.tip 1218) (.tip 1217) (.tip 1217)) (.tip 1224)) (.node (.node (.tip 1230) (.tip 1233) (.tip 1230) (.tip 1230)) (.node (.tip 1242) (.tip 1245) (.tip 1242) (.tip 1242)) (.node (.tip 1247) (.tip 1254) (.tip 1247) (.tip 1247)) (.tip 1258)) (.node (.node (.tip 1277) (.tip 1281) (.tip 1277) (.tip 1277)) (.node (.tip 1331) (.tip 1332) (.tip 1331) (.tip 1331)) (.node (.tip 1335) (.tip 1340) (.tip 1335) (.tip 1335)) (.tip 1350)) (.node (.node (.tip 1354) (.tip 1355) (.tip 1354) (.tip 1354)) (.node (.tip 1356) (.tip 1359) (.tip 1356) (.tip 1356)) (.tip 1360) (.tip 1365)))) (.node (.node (.node (.node (.tip 1368) (.tip 1370) (.tip 1368) (.tip 1368)) (.node (.tip 1387) (.tip 1388) (.tip 1387) (.tip 1387)) (.node (.tip 1392) (.tip 1398) (.tip 1392) (.tip 1392)) (.tip 1401)) (.node (.node (.tip 1404) (.tip 1410) (.tip 1404) (.tip 1404)) (.node (.tip 1427) (.tip 1428) (.tip 1427) (.tip 1427)) (.node (.tip 1443) (.tip 1454) (.tip 1443) (.tip 1443)) (.tip 1455)) (.node (.node (.tip 1456) (.tip 1457) (.tip 1456) (.tip 1456)) (.node (.tip 1458) (.tip 1464) (.tip 1458) (.tip 1458)) (.node (.tip 1465) (.tip 1468) (.tip 1465) (.tip 1465)) (.tip 1471)) (.node (.node (.tip 1474) (.tip 1490) (.tip 1474) (.tip 1474)) (.node (.tip 1491) (.tip 1493) (.tip 1491) (.tip 1491)) (.node (.tip 1497) (.tip 1498) (.tip 1497) (.tip 1497)) (.tip 1499))) (.node (.node (.node (.tip 1500) (.tip 1501) (.tip 1500) (.tip 1500)) (.node (.tip 1511) (.tip 1535) (.tip 1511) (.tip 1511)) (.node (.tip 1537) (.tip 1538) (.tip 1537) (.tip 1537)) (.tip 1542)) (.node (.node (.tip 1543) (.tip 1544) (.tip 1543) (.tip 1543)) (.node (.tip 1557) (.tip 1572) (.tip 1557) (.tip 1557)) (.node (.tip 1592) (.tip 1593) (.tip 1592) (.tip 1592)) (.tip 1594)) (.node (.node (.tip 1595) (.tip 1611) (.tip 1595) (.tip 1595)) (.node (.tip 1618) (.tip 1629) (.tip 1618) (.tip 1618)) (.node (.tip 1632) (.tip 1633) (.tip 1632) (.tip 1632)) (.tip 1646)) (.node (.node (.tip 1648) (.tip 1661) (.tip 1648) (.tip 1648)) (.node (.tip 1662) (.tip 1663) (.tip 1662) (.tip 1662)) (.node (.tip 1679) (.tip 1680) (.tip 1679) (.tip 1679)) (.tip 1707))) (.node (.node (.node (.tip 1708) (.tip 1709) (.tip 1708) (.tip 1708)) (.node (.tip 1710) (.tip 1713) (.tip 1710) (.tip 1710)) (.node (.tip 1714) (.tip 1715) (.tip 1714) (.tip 1714)) (.tip 1716)) (.node (.node (.tip 1717) (.tip 1719) (.tip 1717) (.tip 1717)) (.node (.tip 1720) (.tip 1721) (.tip 1720) (.tip 1720)) (.node (.tip 1722) (.tip 1723) (.tip 1722) (.tip 1722)) (.tip 1724)) (.node (.node (.tip 1725) (.tip 1726) (.tip 1725) (.tip 1725)) (.node (.tip 1727) (.tip 1728) (.tip 1727) (.tip 1727)) (.node (.tip 1729) (.tip 1730) (.tip 1729) (.tip 1729)) (.tip 1731)) (.node (.node (.tip 1750) (.tip 1758) (.tip 1750) (.tip 1750)) (.node (.tip 1768) (.tip 1771) (.tip 1768) (.tip 1768)) (.node (.tip 1775) (.tip 1780) (.tip 1775) (.tip 1775)) (.tip 1783))) (.node (.node (.node (.tip 1784) (.tip 1785) (.tip 1784) (.tip 1784)) (.node (.tip 1788) (.tip 1808) (.tip 1788) (.tip 1788)) (.node (.tip 1814) (.tip 1820) (.tip 1814) (.tip 1814)) (.tip 1826)) (.node (.node (.tip 1832) (.tip 1838) (.tip 1832) (.tip 1832)) (.node (.tip 1850) (.tip 1856) (.tip 1850) (.tip 1850)) (.node (.tip 1858) (.tip 1862) (.tip 1858) (.tip 1858)) (.tip 1890)) (.node (.node (.tip 1891) (.tip 1923) (.tip 1891) (.tip 1891)) (.node (.tip 1936) (.tip 1948) (.tip 1936) (.tip 1936)) (.node (.tip 1976) (.tip 1978) (.tip 1976) (.tip 1976)) (.tip 1981)) (.node (.node (.tip 1986) (.tip 2028) (.tip 1986) (.tip 1986)) (.node (.tip 2040) (.tip 2046) (.tip 2040) (.tip 2040)) (.tip 2048) (.tip 2052)))) (.node (.node (.node (.node (.tip 2058) (.tip 2064) (.tip 2058) (.tip 2058)) (.node (.tip 2073) (.tip 2075) (.tip 2073) (.tip 2073)) (.node (.tip 2077) (.tip 2079) (.tip 2077) (.tip 2077)) (.tip 2081)) (.node (.node (.tip 2083) (.tip 2112) (.tip 2083) (.tip 2083)) (.node (.tip 2113) (.tip 2114) (.tip 2113) (.tip 2113)) (.node (.tip 2116) (.tip 2119) (.tip 2116) (.tip 2116)) (.tip 2124)) (.node (.node (.tip 2128) (.tip 2131) (.tip 2128) (.tip 2128)) (.node (.tip 2142) (.tip 2177) (.tip 2142) (.tip 2142)) (.node (.tip 2179) (.tip 2180) (.tip 2179) (.tip 2179)) (.tip 2183)) (.node (.node (.tip 2185) (.tip 2192) (.tip 2185) (.tip 2185)) (.node (.tip 2193) (.tip 2194) (.tip 2193) (.tip 2193)) (.node (.tip 2197) (.tip 2199) (.tip 2197) (.tip 2197)) (.tip 2200))) (.node (.node (.node (.tip 2201) (.tip 2202) (.tip 2201) (.tip 2201)) (.node (.tip 2203) (.tip 2228) (.tip 2203) (.tip 2203)) (.node (.tip 2229) (.tip 2231) (.tip 2229) (.tip 2229)) (.tip 2232)) (.node (.node (.tip 2244) (.tip 2250) (.tip 2244) (.tip 2244)) (.node (.tip 2253) (.tip 2259) (.tip 2253) (.tip 2253)) (.node (.tip 2267) (.tip 2281) (.tip 2267) (.tip 2267)) (.tip 2285)) (.node (.node (.tip 2286) (.tip 2315) (.tip 2286) (.tip 2286)) (.node (.tip 2316) (.tip 2317) (.tip 2316) (.tip 2316)) (.node (.tip 2318) (.tip 2361) (.tip 2318) (.tip 2318)) (.tip 2362)) (.node (.node (.tip 2363) (.tip 2364) (.tip 2363) (.tip 2363)) (.node (.tip 2365) (.tip 2366) (.tip 2365) (.tip 2365)) (.node (.tip 2392) (.tip 2399) (.tip 2392) (.tip 2392)) (.tip 2402))) (.node (.node (.node (.tip 2403) (.tip 2405) (.tip 2403) (.tip 2403)) (.node (.tip 2406) (.tip 2408) (.tip 2406) (.tip 2406)) (.node (.tip 2410) (.tip 2411) (.tip 2410) (.tip 2410)) (.tip 2418)) (.node (.node (.tip 2425) (.tip 2456) (.tip 2425) (.tip 2425)) (.node (.tip 2457) (.tip 2459) (.tip 2457) (.tip 2457)) (.node (.tip 2460) (.tip 2462) (.tip 2460) (.tip 2460)) (.tip 2466)) (.node (.node (.tip 2467) (.tip 2468) (.tip 2467) (.tip 2467)) (.node (.tip 2470) (.tip 2471) (.tip 2470) (.tip 2470)) (.node (.tip 2472) (.tip 2476) (.tip 2472) (.tip 2472)) (.tip 2477)) (.node (.node (.tip 2481) (.tip 2484) (.tip 2481) (.tip 2481)) (.node (.tip 2485) (.tip 2487) (.tip 2485) (.tip 2485)) (.tip 2503) (.tip 2505))) (.node (.node (.node (.tip 2506) (.tip 2509) (.tip 2506) (.tip 2506)) (.node (.tip 2530) (.tip 2531) (.tip 2530) (.tip 2530)) (.node (.tip 2533) (.tip 2534) (.tip 2533) (.tip 2533)) (.tip 2535)) (.node (.node (.tip 2537) (.tip 2539) (.tip 2537) (.tip 2537)) (.node (.tip 2542) (.tip 2545) (.tip 2542) (.tip 2542)) (.node (.tip 2547) (.tip 2551) (.tip 2547) (.tip 2547)) (.tip 2552)) (.node (.node (.tip 2553) (.tip 2555) (.tip 2553) (.tip 2553)) (.node (.tip 2556) (.tip 2557) (.tip 2556) (.tip 2556)) (.node (.tip 2559) (.tip 2563) (.tip 2559) (.tip 2559)) (.tip 2571)) (.node (.node (.tip 2572) (.tip 2573) (.tip 2572) (.tip 2572)) (.node (.tip 2574) (.tip 2577) (.tip 2574) (.tip 2574)) (.tip 2599) (.tip 2600)))))

def s0 : Store4 := build4 bankFn idxTree

set_option maxRecDepth 65536 in
theorem idx_ok : allLt 2681 idxTree = true := by decide +kernel

set_option maxRecDepth 65536 in
def p0 : Prog := (q (q (q (q (pg 4 0xd2a20ac41503e5105601a834a8827104c0f94413832a0d2a208c41106e5104618a814a881f103c1b9440f822a052a206c40d06e5103614a814a8817019408d4409838a046a203c345023510160ed831a88070d6c08d440182b6046a1ffc2db02350ff612d811a87f7016c08d43f98376046a1fbc33b02350fd609d831a87e70aec18d43f181760c6a1f7c23b02350fb601d811a87d7066c08d43e9853607ca1f3c09b03e50f9610d837287c7006c1b943e181e605a21efc36b00010f760b5834a87b70bac1a543d981d60d2a1ebc26b02950f56035814a87a7072c0a543d184160ba21e7c00b05d10f360f182e887970d8c17443c983a208021e3c35104010f160a8820087870b4410043c181a200021dfc25100010ef60288000877706c400043b9806205a21dbc19105d10ed618882e88767044417443b185220ba21d7c09102d10eb61088168875700440b443a983d20ba21d3c36905d10e961948200874704a410043a1855208021cfc0a904010e761148000873700a40004399831200021cbc30900010e561308200872701841004391838200021c7c34100010e360a0800087170c841004389824200021c3c2a100010e160508000870708840004381804200021bfc18104010df6180820086f704040004379850200021bbc0810001) (pg 4 0x11fe043834688fb0d3c162447b810e005a239c45708e707ac239c47307d111ce239813288e711cc1274479874611e604182f688ef11241614475860e09ba239c287065d11c6043804e88df041c0f3446d88120d62235c0e5059911a605a837a88cf101c056446582aa0072231c15d07c91186230837a88c307541aa445f8706117620c80e888b705cc1b9445985e60dca22bc27303e5115603981f288a7074c1b9445186a60dca227c15306e51136169837287bf0f7c08d444b85960d2a224c0cb0695111e125814a888b012c0a544438356052a220c12b069510fe155834a887b02ac1a5443b84560d2a21cc02b029510de0c5814a886b0c2c0a544338216052a218c28b029510be0b1814a885b0b8c0a5442b81c6052a214c2630295109e031814a884b070c0a544238686052a210c14302950f261e4831a878f0f1c18d43c5878a0c6a1e1c3c306350f061e0811a877f0efc08d43bd877a046a1ddc3bb0235107e20f834a883f04c40f9441d883a0d2a20ec2b103e5106e20d834a883702c40f944198832052a20cc23106e50e961d2816887470e8c0b443a1874205a21cfc39f02d10e761ce82e887370e6c174439987320ba21cbc39705d10e561ca816887270e4c0b4439187220ba21c7c38f05d10e361c682e8882f105c0f94417846a)) (q (pg 4 0xa1c0b7437b82aa0dea23cc33508f111a615a846887bb0a3c1ee43af818e0eba1f7c07d07dd0f960ee83e487af01741eb43a9813a0ea21bdc2d506f5139e12a837a89cb06d41bd4479826a0dea248c40d09210e7e1cf847887370e6c0ac44e387360762270c3bd0131137e1cd835889bb103413644db881e013226cc4130129135e20b82c489ab0e7c12444d3874201a2268c3a104d1133e20981ec899b104c10a44cb88260052264c40d01d9131e20682ec8823104419244c588220692261c41104891306207812c897f103c196446d873611b225ec3bb02e10e361c68160897710540b644b9872e012225bc39903910e3e1c7800887bf0f7c059439187220c621c9c393041112d61c98088891b109424644b3804e091a23ec47d002d11f6043847d882e11f2258c2b5027912be0c3812e895b12b41ee44ad804e063a255c307058d12a608382e6894f0d741f244a5837a0f5a251c4110089128620f8108893f127c1ee449f87d20c3a1f4c18707d3053c1f4449d883e0a2224dc027064d12660f88298892f075410e4495819e0fa2249c2cf07d112460fd8244891f0ad412e448d881e1236116848d889a0cb2245c42509171134245c40f091708b40d64489882e0512243c307038d121608783dc88e311c41334483850e039a240c40f0359) (pg 4 0x10061e98401807a10060ce8401880200e2200c4010571100620083cf879e0efe0dc83be8a1b06e411c4429883210a2285c27102f1137e19e84df817a137e26f804289bf137c15144df8816137a284c40d0a1310e41eb4381807a0e060788381870200e2283c2fb0a0f00141f7450588321416222850588460f5a1e8c3d109910f461e880b88a07140414c450185e20fba214c433085310a41eb43fd877a0ff61fe83ee89ff114c24043df88a6136a25ac1f1096b111425ac11904b10e2e08c838b82f608e21dcc3b907170e2c25a44e187fa13821c8c0e507dd0fa620e83e887ef0fdc26d4399805a0e6618683ee89a7106c26944f3889613ce14684f389e6138a279c4f307330a5c26c43af829a0ebe1a683ae89cf02fc27344e5817e1392230c0bf08c10dee05f837a88f302fc23c4469817e11a21f7c0bf07dd138e1e284e2872f0e5c1ccc39908b9138e1e382d888070a9424443d187a2100e20183be87270e2c1c9c3b907250f361e684e287370f041cd44e38782138a1cac395022511b61e0846c89bf0f0426f43bf877e0e421cec39d07bd13f6083804689cf035427344e580aa139227dc05505b913e602a80dc89ef009c04744f5804e059a279c02700cd13c6013814689df009c05343af830e0eba276c187034d13ae0c3822689d3))) (q (q (pg 4 0x125e24b83e4875f0ebc2654417882e1492202c3e1080b10140e6450b84ca142e146851688bf117c0be445f88be07f222fc45f08d10f56109809287a70f4c1ea4427884e142a25fc4bf0735146e212851a87ab0f542044415882a125224cc42509310fa620a83e889ff10bc27f4517885e145a1e7c31f079d124613e849089271054249450b8866142a295c483040514a613285298a4e030a293c5270405149e241836689a71084269c1f109a7111409144b386fe12ce25984d389ee134e1df84d2897f11b425fc183097d146e0fe851b8a361202292c43d0909101e20384da8a470d941ef452188a2147228fc09709b114761b284da87ff0ffc26143ff87fe128a233c46709b50f7e21783de8a370fdc1cc437b84820dee020837a897f109425f4409857a102605e8409881207e2204c40905f1102620483cc88bf119422f4519887202e228bc453097d0e161c2829887830ef41e0c3c10a2f0d240d144f189e212ea278c4f103dd145628a82568a2b0d940ab451388921362288c4a90a230f0c101450f878604e2266c449099b02942664493883e124a24bc4970a1f0e5c23043bf878a0efe1e483bf8892030a267c40d099f10e426ec41909bb10ac1eb447d88fa137223ec47d098d11f6126847d80f611f623e84ce879f09dc1e7c03709cd) (pg 4 0x111425fc4bf091914d610284c8896b089425a4423888a108e0fe8423867a108e05e8423881e108e21185048a670064056439182ca0e42297c1fd0987130c27f44c388a6130e13e84c2899310e426443b788320ede22283b785920eda261c4c30a5d14c61bd81fc8a5f09f4297c42d0a5b0ffc20444c387f6128a204c27d081307f4204c40909851026203840987ee0fba24bc1fd09fd1236116848d884a1236207848d817a123619e848d83fa123624683d6891b1234091448d879612321dbc425076f103c1dbc3b707ad0e3e0c2838f81f613121dbc33d076d108e211838f871e048a1c7c3cb0a2d11b6072846d84f60fba1e5c3cb08d90ede1db84de880b101411943b787960a8a1eac22f07ab00bc1ea437b832e0dea1d4c1970751139e0cb84e689cb065c2724461832e118223cc19708f111a60cb8468875b0eb40e644bf897e141225fc4bf076d146e13e851a876f108c1dbc349076f08b419144bf879612fa22fc19708bd148e0fe852287130e241dbc3b7071d0e76086839c880f101c24044bd897a0a621bcc46f06f30f14061437786ee007a1bbc40f06ef0d5c1bbc31706ef0ddc1bcc379092f106424b439b84ca0f7a28dc51b0985146e1ff851a8a1b14341eb452587f60fba258c4b10a4b05f42454397872e007a1cbc42f072d)) (q (pg 4 0x10ec266443b88760eb61d684d08a47148c1f8c0c1016d148e19985238672148e29183f187e20cfa1f8c1a107e3115c1f844ef887a13be277841689df12a4277c4ef06f113be285820287e30fc4277c3c909df0f14277c37f09df13bc1ea44ef89de126e24d84f789ee0ee61dc849c87730ee412144c9889a132610384c983fa132620384c989921202264c28d09930634264c4c90995132628384c9849a1322262c42d0989140601e85018a0202e2280c5010571140608c8500898b003426d451d885a14760fe851c88b7116c262445b8482116e22d844f885e113e207844f889e0dde20c837786ee0f921bbc377091f123c230448f881e123e22d848f889e123e20c848f891e118a247c48f09f713ec25344fb89f613e627c839d82920e760f0839d80260e761ce8032873b0e74029439d873a06ca1cec29307390e461c88496872306341c8446b840e11ae003846b807a11ae235851888d711ac263446b88d61322235c11908d5102606080d6898b030402b43d787ae13121ebc02507af06141f7443181820b5a221c443086310c41eb448d83fa123624683de891b1234204448d82ca11b2204c1fd081309f4204c40907bd10262048410881306141c8438f84fa0e3e1c78408897f103c25fc44f097f106425fc1fd097f0cf425fc0bd097f) (q (pg 4 0x10bc292c4530a4b149427f4525880e149225ac04109c112f618e84bd853a12f2280c4390a03141c28044bd870a12f2210c1f10843108425ac23d096b0c7425ac4b50a05119e2298467885e119e0fe846785fa119e23384fe889b11341eb444d889a037a294c42f07e70ef41f9c3bb05311136226809e889b0ef4226c3bb089b0c74226c42d05310f5e1eb82de87af0f5c14f43d783fa0f5e1eb844d889a0fca226c44d02bd113621f844d885a11362268529879214a61e18529878a14a60fe8529889214a629484808a5314a426d4529851a14a21ebc1fd07af0f5c1fac3f507e7122c11f43d7885a0f5e22683d783fa0f5e13e83d7880e0f5e1eb848087af0f5c26d43d7831a0f5e0b283d788da0f5a1fac3f504bd0fd622483f580da0fd61fa83f387e60dfe1e4837f878a0dfe1bf843b866610ee19c843b8876148a21dc0a5087710ec27ec4fd091113f605284fd889213f627e806e89fb13f407744fd89fa073a27ec4fd069d13f627e84eb88de13ae27584af895e13a6274839388f60e4e1c9824287270e4c2664393872613421c9c39307570eac202443b814a10ee224843b882610ee20f843b8876122221dc43b00dd10ee21d81ce887710ec1a7443b88760bba21dc4fd087711bc21dc4e9087711ec21dc43b095910ee21d82428877) (pg 4 0xf461e880d887a30d841e8c3d1027d0f4620983d187a2127624e83db87b6095a1edc1eb07b70f6c09943db87b611ca1edc3db035d0f6e1ed84f589ea040a1e8c3d1024d0fb61f684ce87db111c1f6c40d07db10e41f6c50507db10641f6c42f07db110c1f6c1fd07db114c1f6c40707db081c1f6c3ed07d70fac1c0c11907030e042334381870214021c0c381076b0ed423dc47b027d11ee1f6847b83ae11ee22c847b88f614d223dc2e108f7033423dc47b075111ee02084e4876b10e41dac119076b0fb41dac1fd076b10bc1dac453076b101c1dac3eb076b0ed428043b581c20ed60eb83b581820ed61c083b586260ed60d083b580820ed623483b580ea0ed61da838c876b0ed423dc47b016d11ee23d84ce88f70cac23dc42f08f711ec250447b88f60a9a23dc47b099114ce0f8853287a312a41e8c3c90505141e28384ce8a0f141c1e8c02307a3088c1e843d780820f5e07e83d7863a0f5e1eb808c87af0fe41ebc3d705310f5e12083d781460f5e01183d788d20f5e1eb84dc87af03d41ebc37507af10dc1ebc4b908b90f4621c83d1840e0f4601e83d1833a0f4618e83d180820f461c283d188d20f4607a83d186ea0f461e8845c87a30f4425c43d187660f461d883d08a070474281c4b509790ffe1ff84a287ff0ffc292c1fd0a4b))))) (q (q (q (pg 4 0x11bc259c4b3095912ce259847688b310bc22cc1fd08b311641ef445982ca116622c84bc88b30ef422cc52108b311641fe445988b2116a1fec0c1036d13be277823e89df13bc12f44ef883e13be0fe84ee899f07f4267c4cf09fd133e21784cf88a6133e20384cf899e0f7a267c165099f111c267c4cf0979133e26783fc899f036c267c3bd099f0064267c48d099f07c4267c28d099f01b4267c4cf07c30f8420443e187c20e56060833687c314541f0451588de0efa1f0c44907c30f8428a43e183d60f861f084d781820ada1f0c21707c301bc1f0c2af07c302bc1f0c28507c30f8426b43e187c2064a1f0c0a507c30f841ca43e187c2132a28ac0c10a29133e267825e899f133c11f44cf883e13be22484ef878613be1e484ef89de047a223c447099d111e223840d881a10e621c83ed8a0a0fb620c83ed885e0fb622183ed83ae0fb60fe83ed87da0f7a1f6c16507db09941f6c3ed09fd0fb622983ed880e0fb629083ed840e0fb600383ed847a0fb618e83ed87da0eee1fe83bb870a0eee1dd8298877703041ddc3bb0a4b01c4292c1a10a4b0104292c52507230e4423cc46908f311e425bc0f5096f0dd425bc175096f12dc1d9c3b308b90ece0d483b3876612e21d9c3b3074f0e9c29ac3b10a6b0b3429ac53508d514d629a83d18332) (pg 4 0x10941ef4425884a0bfa212c425079f05941e7c265079f114c1e7c041079f0f3c25e43cf81460f3e1e7843c879f107c1e7c0c1026d10f621e83cf88260f3e1e78494879f12a41e7c3c9079f0f3c04143cf83520f3e1e7845c879f09041e7c3cf03e9141e2488506892307f4248c49109fd124615284f28a0f141c2434507888e141e0fe8507863e141e13b8507884a141e290850788a6141e28384fe8a0f101c283c02d0a0f141c1af4487888e121e0fe8487885e121e24384fe890f121c1ef448782ca121e24384918922140e28183ff84fa0ffe04f83ff87fe09fa251c4a304fd1246248825e890f07f4243c48707bd121e0b28487890e13fa243c42f090f111c243c4870a13140c14f4487890e08fa243c42f090f1064243c4870a11121e195848783fa121e24384fe890f0a34243c487033d121e24383be890f0a94243c487001d121e24384e2877b07c425e43b784320eda223c447053d111e0fe8447888e0f7a223c165088f111c27f4447851a111e217844788a6111e203844785fa111e22383bd877a12f21dec371077b0ef4246c1f1091b0064246c48d0a65123624684cf899e13be27784b38966135a259c43d096712cc22c44b389660e52259c4b3081112ce05284b3882612ce22484b38966144a259c4b3042d12ce25982968967)) (q (pg 4 0xfde1eb83f687af114c1ebc1d707af10b41ebc40f07af07f41ebc31d07af0f5c27f43d787ae0f7a1ebc3f307af101c1eb43f787ee08fa1fbc51d07ef11241fbc45307ef10641fbc1d707ef10b41fbc40f07ef104c1fbc1fd07ef03f41fbc03d07ef0c741fbc11d07ef0fdc27f43f787ee0f7a1fbc3f307ef101c1fbc28d07ef0fdc04643f785e20fde1fb8437886e0a6221bc371086f010421bc0c1086f090421bc43709c110de2738437886e143221bc1f5086f0bd421bc08b086f10dc25cc4b908df11bc22e446f819211be237847688df11bc107446f88de106e10b841b8836121220dc41f0837106c20ec41d075f045c1d7c3af02ad149e29383be8a3b147422bc45701fd115e28e845788ae111a22bc4570a4310bc290c1fd0a4314840ef451d8a3a111a28ec0d30a3b147428f451d8a3a0b7a28fc457067d135626a80028a17142c28f450b8a160e7a23fc2a508ff112c23fc47f080511fe23f834e88ff11fc2714447888e0b7a223c447092312442434491892211b6229846d83fa11b623683de88db11b427f446d805a11b6236851a88db0594236c27d08db0cc4236c46d04bd11b623684f389e61042279c30509e5146e28d81fe8a370c7c28d44918922141e28384868a0f141c212c447084b10941af442583fa109621284fe884b) (pg 4 0xe6c02f439b873608fa1cdc2ad07370e6c29343f98a3a057a217c1f1085f10bc1fcc1fd07f30c741fcc3f907bd0fe61fc83bc87f30fe414c452d813e14b6217852d88a614b613e852c880f101c14f442183fa108621083de88430994210c42109fd10861468421897e108628e842187b2057a1ecc43f0a4f0f0c293c3c90a4f149c11f440787ee101a1fbc31d07ef10b41fbc3f30a5d101e20383f6880f101c1ec440783fa101e2298407898a101e20c8407885a101e18e8407880e13fa203c3f3080f101c210c04108430304210c02d084310841cc44218886067a221c31d088710b4221c3f30887075c221c40f088708f4221c44308431114210c1f1084310841c2c119070b0e1426f4385870a13962728389871201621c4c27507110f6628e83d987b211321ecc3d902bd0f661ec825e87b310fc1ecc1fd07b30f641ef43d984ca0f661ec84fe87b30a341ecc3d907890f661ec84d989b210521e2c43f078b136425d44d98792144225dc36f0977085c25dc4bb09b112ee06284ba889b11340cf444d889a0fda226c51d089b11341e2c3c502bd0f1621f83c585660f161e2805e878b0f141bec37d09db0f0c276c3c909db13b411f44ed889213b615684ed89da030a276c4ed041d13b6276836689db13b41f4c3e90907120c26a43f78a3a))) (q (q (pg 4 0xf9c209c41307930f241ee43c987860f261e4852a87ef0fdc1e243f787ee0fee09283fb83fa0fee1fd84fe87f709f41fdc3fb0a590fee1fd84a28a5b0fdc29643c5878a0a7a1e2c3c502bd0f160fe83c5878a0f7a1e2c265078b0f1427f43c5851a0f1606083c588960f1621f83c588260f161e2841f883e035a20fc41f093d0f1622583c48a5314a414f4529863a14a6294847f8a5e11fe23f83b688ff11fc12f43a58a3a0e9619c83a5874a0eda1d2c3a5043d0e9621f83a5874a0e861d0842183fa1086210847188e205da238c45508e311c427f447188e20f7a238c28d08e30994238c47104a511c6238839e897f0fdc03b43b7876e12fe25f835e897f0edc25fc4bf080d12fe25f83f8897f12fc1ecc45500fd12fe25f83d983fa0f661ec83de87b309941ecc3d909fd0f6614683d8876f0edc0cf43b7885a0ede28e83b7876e11221dbc3b7085d112622483f8889310fc224c449080d11261f38449882611260fe8449889208fa224c4490a2b145424245158a2a13fa28ac28d0a290ede0f883b7876e108a1dbc02d076f0c341dbc3b707e710641f9c1fd07e70c741f9c3f308870304221c44307ad110e221845188a20e62203c407033d114622884c4880f101c1fc44078842101e203839b87360a7a1cdc42f073710fc1cdc1fd0737) (pg 4 0x13fe0f283de89b7119426dc4db007d136e0fe84db863a136e21684db84e2136e26d829889b7136c27f44db804610621f1c3e309b50f8e1f184c087c70f8c23ec28d08f913c623284f189e200fa278c1e509e3075c298442784ca0f0a205c42d0817102c260440b8816109a205c30308150f0e1e184f1878e13c6278815e89e313c408f44f1810a13c622084f189e204e2205c42d0817102c213440b88161302205c40b0799139e23284e7885600fa215c2710855106620c84e783ae139e21684e7881e139e21984e789ce1292273c24109cf0104273442b83fa10ae21584fe88bf075c22fc42d08bf0d2422fc45f0915117e020845e885710ac25a43cb84f20f2a1bdc1d706f511961b6846580f2119228ec0c1046d1196232851c88cb0cc4232c465053d1196232839788a60e5e1cb837a8a6314c41ef451d8a3a0b7a25ac31d096b047425ac4b50531147628e83a583fa0e961d2843f887e0f9a21fc43f043d10fe21f80f6887f10fc25fc4bf03ed10fe152843f889610fe21f83a3874611d623a85118a22100a288c51109fd144628883de8a230a34288c2650a23144425d447588ea01ba23ac475095312a428543e787ce0eda1f3c51d07cf0f9c29443e783fa0f9e1f383de87cf09941f3c44b07cf0f9c0af43e787ce0fda1f3c43f07cf)) (q (pg 4 0x11041e544418882143a220c02d088311041c7c105071f0e3c12f438f871e04fa218c1f1086310c428243cb8796145a22ac455092511062208429810a10a2249c4930a3910c62188530886303e414c451d8a3a10c6218803e88631194218451d8a3a14be29784308a5f14bc269c4d30865134e06084d389a604da269c40f09a70dec269c4d30a09134e18e84d383ae134e269849889a703e429843cb8796134a297c0c10a5f14bc16b452f846e10d2219c33108650f0e232803e88671194219c433007d10ce0eb843380da10ce219853088670994219c37b086710cc1e1c3c30a5f14bc12f4433881e10ca214c3c70a1d10ce2198428886709c4219c43307a510ce219838783fa0e1e15e8387817a0e1e01e8387863a0e1e0eb8387885a0e1e1c38298870f0e1c1c1c38308550e0e00c8383870610021c1c38308150e0e1c183b1876211a61728469841a11a6234838b87160fba1c5c07507170e2c1c6c0c1071910d62328435886a00fa21ac42d086b0dec21ac1fd086b081c21ac52f086b10d412f4435886a136a21ac1e5086b10d4225c44b07c70a941f144db89b6097a26dc37b09b7136c27f44db83fa136e26d842689ff07f427fc4ff0987130c12f44ff83fa13fe23284ff89fe00fa27fc4ff09cf07f4273c33909cf139c213c42707bd) (q (pg 3 0x10b6160842d885a0afa216c42d09e313c40af44f1866213c2216c42d053d10b621682de885b10b4219442d885a12ae25584b189621192258c4b1037d12c611684b189620f02232c46505bd1196232840f881e00fa207c42d081f103c219440f881e0dee0eb837b86f610c618e84318862114e22982de88a7114c219445388a610d621a845f8956117e22f817e895712ac16f44ab89560f0a255c331095712ac22a44ab89560f1e1e382de878f10b41e3c3c708650f1e20783c7886a0f1e1e38445888a067a222c4450833114c20cc37b08331064220c0bd08830cf4220c1fd0883110428244418882047a220c08b0883) (pg 0 0x85a0b7a216c42d053d))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem bank_eval_ok : (runProg 5 (evenMask 5) (s0, get4 s0 0) p0).2 = 58348357475666758834915744938892144664935835041092001088243563751567561589248 := by decide +kernel

end ZH5BoolLeaf

open ReplayFast ZH5BoolLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  have hb : Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4 = bankFn := Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4
  have hs0 : Good4 f s0 := by
    unfold s0
    rw [← hb]
    exact good4_build4 hf idxTree idx_ok
  have res : Sat f 58348357475666758834915744938892144664935835041092001088243563751567561589248 := finish_target 5 5 hs0 p0 bank_eval_ok
  obtain ⟨k, hk, hok⟩ := res
  have hlo : k < 256 := by
    by_contra! hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 58348357475666758834915744938892144664935835041092001088243563751567561589248 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) hge))] at hk
    contradiction
  have hc := (show ∀ z : Fin 256, (58348357475666758834915744938892144664935835041092001088243563751567561589248 : Nat).testBit z.val = true → z.val = 9 ∨ z.val = 25 ∨ z.val = 48 ∨ z.val = 80 ∨ z.val = 104 ∨ z.val = 152 ∨ z.val = 163 ∨ z.val = 168 ∨ z.val = 176 ∨ z.val = 184 ∨ z.val = 194 ∨ z.val = 208 ∨ z.val = 220 ∨ z.val = 222 ∨ z.val = 248 ∨ z.val = 255 by decide +kernel) ⟨k, hlo⟩ hk
  dsimp only at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · rw [h0] at hok; exact Bool.noConfusion (j9.symm.trans hok)
  · rw [h1] at hok; exact Bool.noConfusion (j8.symm.trans hok)
  · rw [h2] at hok; exact Bool.noConfusion (j4.symm.trans hok)
  · rw [h3] at hok; exact Bool.noConfusion (j2.symm.trans hok)
  · rw [h4] at hok; exact Bool.noConfusion (j5.symm.trans hok)
  · rw [h5] at hok; exact Bool.noConfusion (j7.symm.trans hok)
  · rw [h6] at hok; exact Bool.noConfusion (j15.symm.trans hok)
  · rw [h7] at hok; exact Bool.noConfusion (j0.symm.trans hok)
  · rw [h8] at hok; exact Bool.noConfusion (j1.symm.trans hok)
  · rw [h9] at hok; exact Bool.noConfusion (j6.symm.trans hok)
  · rw [h10] at hok; exact Bool.noConfusion (j14.symm.trans hok)
  · rw [h11] at hok; exact Bool.noConfusion (j3.symm.trans hok)
  · rw [h12] at hok; exact Bool.noConfusion (j10.symm.trans hok)
  · rw [h13] at hok; exact Bool.noConfusion (j12.symm.trans hok)
  · rw [h14] at hok; exact Bool.noConfusion (j13.symm.trans hok)
  · rw [h15] at hok; exact Bool.noConfusion (j11.symm.trans hok)
