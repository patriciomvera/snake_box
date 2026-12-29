import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
def idxTree : Idx4 := (.node (.node (.node (.node (.node (.tip 0) (.tip 1) (.tip 0) (.tip 0)) (.node (.tip 4) (.tip 8) (.tip 4) (.tip 4)) (.node (.tip 9) (.tip 11) (.tip 9) (.tip 9)) (.tip 17)) (.node (.node (.tip 22) (.tip 23) (.tip 22) (.tip 22)) (.node (.tip 24) (.tip 26) (.tip 24) (.tip 24)) (.node (.tip 27) (.tip 28) (.tip 27) (.tip 27)) (.tip 30)) (.node (.node (.tip 48) (.tip 50) (.tip 48) (.tip 48)) (.node (.tip 51) (.tip 53) (.tip 51) (.tip 51)) (.tip 54) (.tip 60)) (.node (.node (.tip 65) (.tip 69) (.tip 65) (.tip 65)) (.node (.tip 70) (.tip 72) (.tip 70) (.tip 70)) (.tip 75) (.tip 76))) (.node (.node (.node (.tip 78) (.tip 81) (.tip 78) (.tip 78)) (.node (.tip 93) (.tip 97) (.tip 93) (.tip 93)) (.node (.tip 104) (.tip 105) (.tip 104) (.tip 104)) (.tip 106)) (.node (.node (.tip 107) (.tip 109) (.tip 107) (.tip 107)) (.node (.tip 110) (.tip 111) (.tip 110) (.tip 110)) (.node (.tip 113) (.tip 115) (.tip 113) (.tip 113)) (.tip 116)) (.node (.node (.tip 117) (.tip 119) (.tip 117) (.tip 117)) (.node (.tip 124) (.tip 128) (.tip 124) (.tip 124)) (.tip 147) (.tip 149)) (.node (.node (.tip 155) (.tip 165) (.tip 155) (.tip 155)) (.node (.tip 175) (.tip 186) (.tip 175) (.tip 175)) (.tip 187) (.tip 188))) (.node (.node (.node (.tip 193) (.tip 194) (.tip 193) (.tip 193)) (.node (.tip 195) (.tip 196) (.tip 195) (.tip 195)) (.node (.tip 198) (.tip 199) (.tip 198) (.tip 198)) (.tip 200)) (.node (.node (.tip 206) (.tip 208) (.tip 206) (.tip 206)) (.node (.tip 209) (.tip 210) (.tip 209) (.tip 209)) (.node (.tip 211) (.tip 212) (.tip 211) (.tip 211)) (.tip 218)) (.node (.node (.tip 227) (.tip 237) (.tip 227) (.tip 227)) (.node (.tip 239) (.tip 241) (.tip 239) (.tip 239)) (.tip 252) (.tip 258)) (.node (.node (.tip 268) (.tip 279) (.tip 268) (.tip 268)) (.node (.tip 280) (.tip 281) (.tip 280) (.tip 280)) (.tip 292) (.tip 293))) (.node (.node (.node (.tip 295) (.tip 296) (.tip 295) (.tip 295)) (.node (.tip 311) (.tip 314) (.tip 311) (.tip 311)) (.node (.tip 323) (.tip 332) (.tip 323) (.tip 323)) (.tip 343)) (.node (.node (.tip 344) (.tip 360) (.tip 344) (.tip 344)) (.node (.tip 361) (.tip 364) (.tip 361) (.tip 361)) (.node (.tip 365) (.tip 367) (.tip 365) (.tip 365)) (.tip 368)) (.node (.node (.tip 369) (.tip 370) (.tip 369) (.tip 369)) (.node (.tip 371) (.tip 372) (.tip 371) (.tip 371)) (.tip 374) (.tip 376)) (.node (.node (.tip 377) (.tip 379) (.tip 377) (.tip 377)) (.node (.tip 380) (.tip 390) (.tip 380) (.tip 380)) (.tip 397) (.tip 415)))) (.node (.node (.node (.node (.tip 438) (.tip 441) (.tip 438) (.tip 438)) (.node (.tip 450) (.tip 455) (.tip 450) (.tip 450)) (.node (.tip 464) (.tip 480) (.tip 464) (.tip 464)) (.tip 481)) (.node (.node (.tip 483) (.tip 485) (.tip 483) (.tip 483)) (.node (.tip 502) (.tip 509) (.tip 502) (.tip 502)) (.node (.tip 538) (.tip 560) (.tip 538) (.tip 538)) (.tip 562)) (.node (.node (.tip 569) (.tip 584) (.tip 569) (.tip 569)) (.node (.tip 585) (.tip 589) (.tip 585) (.tip 585)) (.tip 610) (.tip 618)) (.node (.node (.tip 647) (.tip 649) (.tip 647) (.tip 647)) (.node (.tip 655) (.tip 658) (.tip 655) (.tip 655)) (.tip 659) (.tip 661))) (.node (.node (.node (.tip 662) (.tip 663) (.tip 662) (.tip 662)) (.node (.tip 676) (.tip 677) (.tip 676) (.tip 676)) (.node (.tip 680) (.tip 681) (.tip 680) (.tip 680)) (.tip 709)) (.node (.node (.tip 713) (.tip 714) (.tip 713) (.tip 713)) (.node (.tip 717) (.tip 720) (.tip 717) (.tip 717)) (.node (.tip 722) (.tip 723) (.tip 722) (.tip 722)) (.tip 728)) (.node (.node (.tip 732) (.tip 735) (.tip 732) (.tip 732)) (.node (.tip 736) (.tip 738) (.tip 736) (.tip 736)) (.tip 762) (.tip 764)) (.node (.node (.tip 765) (.tip 768) (.tip 765) (.tip 765)) (.node (.tip 769) (.tip 771) (.tip 769) (.tip 769)) (.tip 785) (.tip 786))) (.node (.node (.node (.tip 788) (.tip 817) (.tip 788) (.tip 788)) (.node (.tip 833) (.tip 834) (.tip 833) (.tip 833)) (.node (.tip 873) (.tip 877) (.tip 873) (.tip 873)) (.tip 896)) (.node (.node (.tip 916) (.tip 954) (.tip 916) (.tip 916)) (.node (.tip 956) (.tip 1031) (.tip 956) (.tip 956)) (.node (.tip 1036) (.tip 1054) (.tip 1036) (.tip 1036)) (.tip 1094)) (.node (.node (.tip 1103) (.tip 1104) (.tip 1103) (.tip 1103)) (.node (.tip 1107) (.tip 1127) (.tip 1107) (.tip 1107)) (.tip 1144) (.tip 1145)) (.node (.node (.tip 1146) (.tip 1148) (.tip 1146) (.tip 1146)) (.node (.tip 1150) (.tip 1155) (.tip 1150) (.tip 1150)) (.tip 1163) (.tip 1166))) (.node (.node (.node (.tip 1170) (.tip 1177) (.tip 1170) (.tip 1170)) (.node (.tip 1178) (.tip 1184) (.tip 1178) (.tip 1178)) (.node (.tip 1185) (.tip 1186) (.tip 1185) (.tip 1185)) (.tip 1187)) (.node (.node (.tip 1191) (.tip 1201) (.tip 1191) (.tip 1191)) (.node (.tip 1202) (.tip 1217) (.tip 1202) (.tip 1202)) (.node (.tip 1218) (.tip 1228) (.tip 1218) (.tip 1218)) (.tip 1233)) (.node (.node (.tip 1241) (.tip 1246) (.tip 1241) (.tip 1241)) (.node (.tip 1248) (.tip 1276) (.tip 1248) (.tip 1248)) (.tip 1289) (.tip 1300)) (.node (.node (.tip 1306) (.tip 1311) (.tip 1306) (.tip 1306)) (.node (.tip 1332) (.tip 1335) (.tip 1332) (.tip 1332)) (.tip 1340) (.tip 1354)))) (.node (.node (.node (.node (.tip 1358) (.tip 1373) (.tip 1358) (.tip 1358)) (.node (.tip 1378) (.tip 1383) (.tip 1378) (.tip 1378)) (.node (.tip 1384) (.tip 1386) (.tip 1384) (.tip 1384)) (.tip 1387)) (.node (.node (.tip 1388) (.tip 1392) (.tip 1388) (.tip 1388)) (.node (.tip 1398) (.tip 1408) (.tip 1398) (.tip 1398)) (.node (.tip 1423) (.tip 1426) (.tip 1423) (.tip 1423)) (.tip 1428)) (.node (.node (.tip 1429) (.tip 1443) (.tip 1429) (.tip 1429)) (.node (.tip 1465) (.tip 1467) (.tip 1465) (.tip 1465)) (.tip 1471) (.tip 1474)) (.node (.node (.tip 1476) (.tip 1487) (.tip 1476) (.tip 1476)) (.node (.tip 1490) (.tip 1491) (.tip 1490) (.tip 1490)) (.tip 1493) (.tip 1497))) (.node (.node (.node (.tip 1498) (.tip 1499) (.tip 1498) (.tip 1498)) (.node (.tip 1502) (.tip 1517) (.tip 1502) (.tip 1502)) (.node (.tip 1518) (.tip 1536) (.tip 1518) (.tip 1518)) (.tip 1539)) (.node (.node (.tip 1569) (.tip 1575) (.tip 1569) (.tip 1569)) (.node (.tip 1581) (.tip 1584) (.tip 1581) (.tip 1581)) (.node (.tip 1587) (.tip 1593) (.tip 1587) (.tip 1587)) (.tip 1612)) (.node (.node (.tip 1613) (.tip 1660) (.tip 1613) (.tip 1613)) (.node (.tip 1661) (.tip 1662) (.tip 1661) (.tip 1661)) (.tip 1663) (.tip 1676)) (.node (.node (.tip 1680) (.tip 1683) (.tip 1680) (.tip 1680)) (.node (.tip 1689) (.tip 1691) (.tip 1689) (.tip 1689)) (.tip 1712) (.tip 1713))) (.node (.node (.node (.tip 1714) (.tip 1717) (.tip 1714) (.tip 1714)) (.node (.tip 1719) (.tip 1720) (.tip 1719) (.tip 1719)) (.node (.tip 1721) (.tip 1722) (.tip 1721) (.tip 1721)) (.tip 1723)) (.node (.node (.tip 1724) (.tip 1725) (.tip 1724) (.tip 1724)) (.node (.tip 1726) (.tip 1727) (.tip 1726) (.tip 1726)) (.node (.tip 1728) (.tip 1729) (.tip 1728) (.tip 1728)) (.tip 1731)) (.node (.node (.tip 1750) (.tip 1754) (.tip 1750) (.tip 1750)) (.node (.tip 1760) (.tip 1762) (.tip 1760) (.tip 1760)) (.tip 1765) (.tip 1766)) (.node (.node (.tip 1768) (.tip 1771) (.tip 1768) (.tip 1768)) (.node (.tip 1775) (.tip 1778) (.tip 1775) (.tip 1775)) (.tip 1780) (.tip 1783))) (.node (.node (.node (.tip 1784) (.tip 1786) (.tip 1784) (.tip 1784)) (.node (.tip 1788) (.tip 1789) (.tip 1788) (.tip 1788)) (.node (.tip 1790) (.tip 1808) (.tip 1790) (.tip 1790)) (.tip 1814)) (.node (.node (.tip 1816) (.tip 1817) (.tip 1816) (.tip 1816)) (.node (.tip 1820) (.tip 1821) (.tip 1820) (.tip 1820)) (.node (.tip 1822) (.tip 1826) (.tip 1822) (.tip 1822)) (.tip 1829)) (.node (.node (.tip 1832) (.tip 1846) (.tip 1832) (.tip 1832)) (.node (.tip 1850) (.tip 1853) (.tip 1850) (.tip 1850)) (.tip 1856) (.tip 1897)) (.node (.node (.tip 1903) (.tip 1921) (.tip 1903) (.tip 1903)) (.node (.tip 1923) (.tip 1927) (.tip 1923) (.tip 1923)) (.tip 1944) (.tip 1979)))) (.node (.node (.node (.node (.tip 1980) (.tip 1985) (.tip 1980) (.tip 1980)) (.node (.tip 1986) (.tip 2016) (.tip 1986) (.tip 1986)) (.node (.tip 2050) (.tip 2052) (.tip 2050) (.tip 2050)) (.tip 2053)) (.node (.node (.tip 2060) (.tip 2062) (.tip 2060) (.tip 2060)) (.node (.tip 2063) (.tip 2064) (.tip 2063) (.tip 2063)) (.node (.tip 2066) (.tip 2070) (.tip 2066) (.tip 2066)) (.tip 2073)) (.node (.node (.tip 2077) (.tip 2079) (.tip 2077) (.tip 2077)) (.node (.tip 2081) (.tip 2083) (.tip 2081) (.tip 2081)) (.tip 2114) (.tip 2116)) (.node (.node (.tip 2117) (.tip 2118) (.tip 2117) (.tip 2117)) (.node (.tip 2119) (.tip 2134) (.tip 2119) (.tip 2119)) (.tip 2135) (.tip 2160))) (.node (.node (.node (.tip 2180) (.tip 2195) (.tip 2180) (.tip 2180)) (.node (.tip 2201) (.tip 2217) (.tip 2201) (.tip 2201)) (.node (.tip 2229) (.tip 2230) (.tip 2229) (.tip 2229)) (.tip 2241)) (.node (.node (.tip 2244) (.tip 2247) (.tip 2244) (.tip 2244)) (.node (.tip 2248) (.tip 2250) (.tip 2248) (.tip 2248)) (.node (.tip 2282) (.tip 2283) (.tip 2282) (.tip 2282)) (.tip 2289)) (.node (.node (.tip 2324) (.tip 2361) (.tip 2324) (.tip 2324)) (.node (.tip 2363) (.tip 2365) (.tip 2363) (.tip 2363)) (.tip 2366) (.tip 2382)) (.node (.node (.tip 2400) (.tip 2410) (.tip 2400) (.tip 2400)) (.node (.tip 2413) (.tip 2416) (.tip 2413) (.tip 2413)) (.tip 2419) (.tip 2420))) (.node (.node (.node (.tip 2422) (.tip 2424) (.tip 2422) (.tip 2422)) (.node (.tip 2426) (.tip 2428) (.tip 2426) (.tip 2426)) (.node (.tip 2430) (.tip 2433) (.tip 2430) (.tip 2430)) (.tip 2434)) (.node (.node (.tip 2436) (.tip 2438) (.tip 2436) (.tip 2436)) (.node (.tip 2440) (.tip 2442) (.tip 2440) (.tip 2440)) (.node (.tip 2444) (.tip 2450) (.tip 2444) (.tip 2444)) (.tip 2451)) (.node (.node (.tip 2452) (.tip 2455) (.tip 2452) (.tip 2452)) (.node (.tip 2459) (.tip 2466) (.tip 2459) (.tip 2459)) (.tip 2467) (.tip 2469)) (.node (.node (.tip 2472) (.tip 2473) (.tip 2472) (.tip 2472)) (.node (.tip 2510) (.tip 2515) (.tip 2510) (.tip 2510)) (.tip 2520) (.tip 2522))) (.node (.node (.node (.tip 2523) (.tip 2524) (.tip 2523) (.tip 2523)) (.node (.tip 2528) (.tip 2539) (.tip 2528) (.tip 2528)) (.node (.tip 2560) (.tip 2583) (.tip 2560) (.tip 2560)) (.tip 2584)) (.node (.node (.tip 2586) (.tip 2589) (.tip 2586) (.tip 2586)) (.node (.tip 2590) (.tip 2619) (.tip 2590) (.tip 2590)) (.tip 2620) (.tip 2621)) (.node (.node (.tip 2622) (.tip 2625) (.tip 2622) (.tip 2622)) (.node (.tip 2628) (.tip 2632) (.tip 2628) (.tip 2628)) (.tip 2653) (.tip 2658)) (.node (.node (.tip 2659) (.tip 2661) (.tip 2659) (.tip 2659)) (.node (.tip 2664) (.tip 2665) (.tip 2664) (.tip 2664)) (.tip 2673) (.tip 2680)))))

def s0 : Store4 := build4 bankFn idxTree

set_option maxRecDepth 65536 in
theorem idx_ok : allLt 2681 idxTree = true := by decide +kernel

set_option maxRecDepth 65536 in
def p0 : Prog := (q (q (q (q (pg 4 0x8621b4c36904310d9e1b3801886cb0d9400c436386c600621eac3d502350f5604a80ca87a70f4c08d43d3842a032a1e8c3d105350f4600a824a879f0f3c14d43cf83da092a1e6c3cd05350f360b6824a8797099409d43c980ca0aea1e3c1c505750f160a282ba878705ec15d43c185f60aea1dfc0fb05750ef60ad813a87770b6c15d43b981b604ea1dbc25b02750ed602d813a876706ec15d43b186760aea1d7c0bb02350eb611d829a875700ec14d43a983360a6a1d3c31b05350e96169801887470bac10043a181d608021cfc26b04010e7603580008737072c00043998296032a1cbc2cb04950e5618580188727042c00c4391851600621c7c08b00310e360ac820087170b64100438981b208021c3c25900010e1602c8000870706e40004381867200021bfc03900310df60cc801886f70c6400c4379823208621bbc29904310dd604c801886e706440004371862200021b7c11100010db6154820086d702a41004369845208021b3c02900010d960c4800086c70c24000436180c208021afc1c104010d760a0800086b70b040004359818200021abc24100010d56020800086a706840004351864200021a7c12100010d361508000869702840004349844200021a3c18104010d1618080008687040400043418502000219fc0810001) (pg 4 0x10fc04f443f860a07da212c425087f10fc11f443f860a0c7a21ec247015d1096012842488770f6c0b84439808e0b9a21ac435016d10de1ea80c48733043c1cc4435881e04da219c235020d10c6023822e885f06140cf4409881210be0098332885b10ac127442b834e003a214c047025d109e0ca81bc884b06140ef442387d60e621a4c3d906930d240b4434986920ba2210c2950689107e08a8126883b0cd400e441b832a0b7220cc41902a9106620b80f0882f0ad40fa4415881a02ca209c3d704e1104604d811a881f086c08d440d80360a6a205c1f305351026179811a880f03cc14d440584e60a6a201c073053510060e9829a87ff054c14d43fd81a60a6a1fdc25305350fe6029829a87470e8c09d43a1874204ea1cfc39f02750e761ce82ba87370e6c15d43f78096032a1fac1ab01950fce195824a87e304ac12543ef8556092a1f6c0ab04950fae0c580ca87d3082c12543e78016092a1f2c1e304950f8e0b1824a87c30b8c12543df81c6092a1c6c38d02750e2e1c5813a87130e2409d4387870e0aea1c2c38505750e0e1c182ba87030e0415d43dd87ba032a1eec13902350f6e1ed80ca87b70ae408d43d987b2092a1ecc0b905350f5e1eb824a87af08e414d437386e600621b8c37100310dbe1b7801886db0db410c436b86d6)) (q (pg 4 0xdce1c7838688fb11f422a4387870e0dca1c2c38506cd1276023818e89130ad42444485856a1212241c23509050eb619a83ac86eb0cd41ba4345866a0d1224dc33505e9126619a81d4892f0cd406a4495866a0952249c33503b9124619a807c890306542404421822a1082247c11504b9123608a813c8773013c1dc448b851e00aa1d9c0870765122610383b2875b001c1d64375823a0dd2243c09d06e90d1609a8344890b02d41a24483806a0d12240c31506890f361e682ec86e70dcc1914383870607e223fc3d705e10d8e1b180c888fb0d8c164447b87b205a223cc3db03e111de1e780cc87130e240bc4475879e0932239c3cf059911c61e7814c88df0f44196439b873605aa1cec39d04250e061c082f888db0e6c0f5446b87ae03c2234c3dd0021119e1ee821088cb0f4c0e6446386e205421b2c36500d111861b781b086cf0d9c141445f8742024a20cc3d9083310640b44417882e055222ec11508bb08741ba445b856a055222cc45901cd1166163845987aa11660a780c488af0cd417e445587b207a2211c30f0845114e0da82bc88a30a741ba4361866a09f21afc3db06bf0d7c1b0444f848e019a226c1fd0759112e19a817c88930f741484447818e099a1b0c36103e11116134844587ba0242221c2c701cd110608a80fc887f) (pg 4 0xe3c061438f878e0e3e1c784c183860e1a25fc025097f061425fc4bf05ad12fe2028076897b0f8425ec009097b0ac423f44bb85a212ee170846a89730ff42374445881a09fa1e7c3cf088b10141d64459808a116622c8444896f022418944b5880612d600681328967092422a446988b611a6234847a88d311a422a4469829211a60d4848487930b3c21b439387260f22251c4a308cd128e25183f686ff0dfc2314385809a0e160d683b287230e441c243c180ba0f0619e83c187820c0a1e0c3c104450f061e0838488470174211c33d0847108c18144238846088a211c3c108470e44211c2a307090e7e1d0839f873e108e08980de87a70f4c211436986d60da61b484688963076406143c987920e1a257c40508e112b605683cc89530fe425444ab85ca0eca254c08d08dd129e0c684a7861a0eca244c3170911121618b848489070c5c2414345862e0d12240c3170901108618b842087670c5c1d944a587ea0e62251c42b028d0fde1b583f786da0fde1fb805688cf0dac233c36908cd104e1ae841386ae02ca1fbc1a507ed0dc6106847486df0dbc1b8c37108250f0e0d28436872b0e541e1c3c307091286198847e87ef0fdc091449f862e127e07b849f823e0d121a5c34b08a90dd61f6837587e60dd21b3c31706cf07841b3c0e10689))) (q (q (pg 4 0x105c22a44d389a611a2269c1e109a7134c24244d381c211a2255c1e509550dfe24d837e89a3133c1a244cf83520e3a256c327095b0e14256c4ad099d0e961d28232874b0e941ba43a5874a0aca267c2a7099f0e1423a44cd893213361b384ba889b029420a437d86fa118a1bec37d089b0e7420a44018802113222fc35b08bd132e1fe83de87f70a9c1fd44c9860e132626483b289930b9425c44c787d211aa250c249078112c615784b1805e12c21fdc38508e50d3e24c834f883a0d3e1a78344869f0d3c1fdc16109850e3e084838e869704241a54469821211a21b3c10906cd0dd60848374890f0424243445182121142242c1090909120e0848482868b04241a2448182121202210c10908411176084845c88bf0d6420c43bd877a117a235c3fd08d512ee0a4847a88930a24224443b80a210ee0e8843a86df0fa41b7438f89320e3e1b384548963117c18943e187c212c21cbc397071d0f161cb83c487bf0f7c25d44b587f212d21f1c3e307f5130e1fe84c289730fa425c449f836e127a1fdc3fb094112de194845488f3074423cc28908f10d7e1af84b6898b011421b44c387d211fa260c3ab08ed0d2e004834b85c20d121a7c34f06950f160ae83c581ba0f161e282c2878b0f1412143c5878a0dca1c7c15d071f03741c7c0ad071f) (pg 4 0x12ea220c4410831110622082d488831104209447387e210421f8c3f1012d0fa61e883e987f2100220ac45708290da61448368896f0d9c25bc499096f133425bc4b706890dbe20e836f87fa0dbe1b783e987d211ce24c847388e60d3a239c26108e711cc23d4443888612c21a6c41d069b112c1a6c131069b0d34261434d869a12d226bc10d081111ce20e847388e60d3a239c35708d50d4e1ec83ac8793111c1e4439f830a085a200c3d9080303bc200443d887a0e7a26ac20909ab0ff426ac3e509ab067426ac4d506a50fde20183f7801a11da215c42b078510ae215824e885710ac1fb44ab880a12ae15384ab895611ca255c4ab08ed12ae00284aa889f113c2334447888e119a208c41100ad108e0f0842287730ee404b43b9894609ba208c411026d1006269840088c70b3c231c4630771135622f83ba898f07ec23a4463864a10da1a9c20906a70ff41a9c3e906a702f41a9c31d06a70d4c101435380f60d4a240c42109031204231c17508c703d4231c463098d11a61f583368703068c1314485890a035a242c02505ad13260ed84c88693116c1a4c349090b121423d448584c212121a9c3530701105e1128216884702f4211c07908470ca4211c42304050d461a983518776080a1ddc3bb07050d4e1a9835186a2105e20b847e882f)) (q (pg 4 0xe2c235438b84a20e2e1fe838b87ae0e2e1ee838b811e0e2e1e9838b881e0e2e1c58381832e0e061c0833687030e0405b4381888e0e062068381879e0e061c0823687030e042644381805a0e021c5c38b071b0e34031434f869e04da26ac1fb07070a9c1c1c30707070e0c2384383870611d21c1c3ab070709b423744c9810a13260828462869f0d3c177438187ea0e021a7c34f07e10d3e207834f81460d3e021834f86d60d3e1b6834f869e09ba1a7c34f016d0d3e1b7834f869e13221a7c34f07050d3e1fa834f814a0d3e2168436885b10b409144c980ba132619e84c980861326264834f869e0e0a1a7c2a5069f0fbc1a7c34f09a90d3e1a7825e869f0e441a7c305069f0d3c15f434f83f60d3a1c1c3ef0705132603d84c987de1326264838286830d040af4341860a03fa264c2a50993129c264447b830a01da1c1c209070702f41c1c19d0707076c1c1c3fd070703bc1c1c3e7070710341c1c3e507070e0c26a4383870611ee23d820288f701e423dc42108f711ec240447b85aa11ee0e4847a86870d0c1a043e587ca11021aac35508bd0cfe19f84ce86830d0426644bb81c212ea1d0c3a107470e8c0d944b187e61202220c20908810d3e12480228833111c167446b87ce11ae20e846b869611aa209c40d082511060a484418882) (pg 4 0x132e265805e8997132c1b2c0d106cb0d941cec1db073b10641cec39d07910e761ce8415898a10560528415882a09fa21ec38b087b03bc21ec43d08d510f6128843d80da10f6149843d887a0ede1db849a876f0fbc14f443d887a0eda24dc49b07e1126e20c849b80f6126e0ed849b8716126e227849b888e126e107849b865e126e037849b8936112e1f7844b889610da225c0a508971314225c3fd08970f9c225c0ef08970d2c225c41d0897112c23f444b8062112e225846a8897124c225c4570897112c1ebc3d709af0a4c26bc4d704bd135e26b813e89af135c1e744d78326135e26b84c889af135c1a6c34d037d0d361a6837e869b00341a6c403069b0d341cdc0b107370d741cdc35707370e6c1d2449b83ce126e24d84368937049424dc0a50937131424dc3fd09370f9c24dc0ef09370d2c24dc41d0937126c23f449b8062126e24d846a8937126c1c4c4910713115c1c4c29307130fac1c4c18507130a141c4c38908c50e2614683898712104a1c4c4cb07130e241a2438980420e261c483cb8796050a1e5c3cb075f0ebc23243b7839e0ede0d783b7876e0ed61da83a1845a0e821e7c3cf04bd0f3e1e7813e879f0f3c15f43cf881a0f3a209c413027d104e209837c87170e2c09b438b889e0e2e1c583f087170fd41c5c0ef0717)))) (q (q (q (pg 4 0xe621f5c3eb02fd11a6067846988d20fc2234c1fb08d311a421b4469814a11a61ea8469886211a603d846983b611a6234849688d30f6c234c469022d11a6234838e88d30fd4234c40d08d311a41cc4469895a11a2218c431092d10c621883f0886310c423344318862127621c849d893a0d7e1af83f987f20ef620083bd86d60ef61b683bd877a045a1dec3bd04dd0ef61fa83bd85120ef61de83c8877b10b41dec3bd0625100621c847887f30fe409b442d885a1312216c04508590fe61fc846687f30fe424b43f988720fe607783f987a20fe61fc811687f310ec1fcc3f9056d0fe61fc840188020e3a200c40d080312dc200c4010807100c1a94403880608da201c403082f105c19b438f881e02da233c467086911e623c811688f311e41374467838e119e077846788ce0e3e1e9826e87a712dc1e9c34307a70f4c1c743d387a6085a1e9c3d306890f4e0d483d3804a08da25fc4bf0065125e24b82ee892f125c1e9c3d3069d0f4e1e983dd87de045a1e9c07b07a7076c1e9c3d307910f4e05283d383f60f4e1e983dc87a70f4c1fd43d3874e12b21eec3dd07e10f7622783dd87ba0f4e1fa83d387a60cda24bc497069d125e0778497883a125e24b846a892f125c248c491071703a41c5c38b07e10e2e051838b85260e2e1c5843d887a) (pg 4 0xfcc205c23108170ac4205c3970817103c205c40b086d102e052840b83f6102e205818288170e54205c40b0799102e206840b88160d661ac815686b30d64243435986b211421acc20906b30d641a4435986b2120a1acc359040512360ec848d87fa1236067848d81de12361f3848d883a12361a5848d891a11aa246c4bd091b1234261448d891a0d12246c231091b0d6c246c48d04051236246803c891b123411e448d891a109e2478427883e109e21383b188360ec61d883748763102c1d8c3b1086d0ec605283b183f60ec61d8818287630ec41c843b1872a0ec61d8837386e60f321b9c373096702b41f04411881e007a21cc439082112260268489835a122221cc3ef0871134624c84d181de13461b384d189a212ca268c4b709a30d0c268c4d1084912ce2598340896712cc07f44b3896610ba21cc439026d10e621c8496887310e42344439887210c6218843b854e10ee03d843b83b610ee21d8400887710ec08b443b88760e3a21dc43b07d310341f4c3e9056d0fa61f483f787ee08da1fbc30507ef0fdc19b43f7870a0fda260c4c108dd11a6067846988d20fc2234c1fb08d311a421b4469814a11a62628469886211a603d846983b611a6234849688d30f6c234c46907d70fac13f43eb881a0fae25683eb84560fae1ea83eb87d6)) (q (pg 4 0x122624483cc87b70f6c1eac3d50949123624684118822134e26982f689a7134c12b44d38872134e269829689a703bc269c40f09a70094269c4d3003d134e269838289a7134c0fb44d389a6029a1c1c1fb070700941c1c18507070e0c0fb4383895e027a208c48d0823104412b44118146104621c841188220a5a208c3e708230764208c41107070fb41c1c4a1070707ec1c1c383087d0e0e10683828823104412b441181de104625b8410891b0fbc246c0cf091b028c246c439091b123414b448d891a0d861b084b1854e12c60ed84b180f612c620784b1896210da258c0a5096307ec258c4b1092512c620684b1896211ee256847b88f6035a249c1fb0927124c0cf4493804a124e0c284938926057a249c4af01fd12be10684ae89630824258c0bd09630674258c3fd096303bc258c3e709631034258c3e507770eec258c4b1040512c613c84b086ab0d54240436187fa0d8621c836186c20a5a1b0c29306c303bc1b0c36109271074249c493092b12541f1c34b07c712f41f1c3e309850f8e1f1846d846211b603d846d88da0dbe1b7836386c6035a1b1c363097f12fc24244bf83f612fa246c0cf091b028c246c439091b123414b448d81de12361f3848d83b21236246840b817a102e19e840b80ba102e193840b88160f12205c3ed0817) (pg 4 0xa5a1bbc377091b1234256c2a7095b1114256c1db095b01ec256c4ad086d12b626284ad814a12b60fd84ad895a124a256c40d095b12b426a4445887211162228296888b0764222c327088b0174222c33d088b028c222c397088b111421b4445898a1116052844583f611162228182888b0e54222c4450799123624681d6891b12341b3c0cf06cf0d9c21b4367898a0d9a26ac4d502fd13560c2803e891b033c246c48d03ad1236077848d896e1236262827e86ef10e41bbc377052d0dde1f3837786ee12321bbc40f06ef0ddc05b437786ee09ba1bbc3d306ef0ddc26ac39f09ab135419b44d5841a13521bbc37706f30de4245c0a30917040c245c1d909170fbc245c3ed0917122c08b448b8942122e24583da8917122c11b448b860a122a1e9c0ef07a50d9e052836786ce13421b3c43906cf0d9c14b4367841a0d9e077836786ce0ea60fd83a980f60ea60ed83a9875212621d4c3a9083f0eac20fc2ad083d126624c83d181de0f461f383d187a20dee1bd83d886f710341bdc37b08a90dee1bd835286f70dec1bac3ff06e90f6610683d987b210ce1e884338866067a219c433092510ce01284338866089a219c43302bd10ce2198405880a0eb61d6846e875b03b41d6447182e60f3220fc41f08e1107e20f8026883f107c053441f883e))) (q (q (pg 4 0xa941a8c3e506a30fcc1a8c3510901128603d84a183b6128615384a1860e128621c84a189420a5a250c3e709430764250c3ef09430fb4250c3f30943108c250c397094312841e244a18942130601884c189820d52260c20d09830e142604355860e0d5605e835586aa10fe25c843e86ab10e41aac355052d0d560728355825a0d56046835586aa1026204821e881310240fb435581de0d561f3835584120d561aa820287eb0fd413743f587de0fd61b583f586da0fd61fa811687eb0fd41e9c42d07a70f4c05b439f873e0cda1a5c1d9069710741a5c0ef06970f9c1a5c3fd06970d2c1efc3df08d50f7e25e83df87be0d121efc3df06b70d6c229c4530405114e229803c88a7114c11e445388a6123e247841b88360f1e0c383c787da0f1e1e383e0878f0f1c25c43c7878e0e1a1a1c40f01fd0dde21c837786ee0a5a1bbc0cf06ef0ddc1a1c34304ed0d0e1a18371854e0dc61b884af895e02fa257c1fb095f0094257c185095f12bc03f44af895e07fa1b8c2a706e301741b8c33d06e3028c1b8c1d906e307ec1b8c37103050dc61b8822286e30e541b8c24906e30dc403f4371860a0dc61b881fe868703bc1a1c34309190d0e1a184b7896e0cfe19f849e867f0cfc05f433f867e12b6012807e891b131417f4377819e0dde21c837786ee) (pg 4 0xfd61fa813687eb0fd41bb43f587ea0fb61f6842887db0fbc1f6c3ed095712ac1cf43ed80e20fb618383ed81460fb621c83ed87da0a5a1f6c0ef07db0f9c1f6c1d907db0fb41e243ed84560fb61f68423884612a61cb84a989520f02254c049095312a422dc45b08c1116e22d807488b7116c13a445b88b6108222dc45b097712ec1b5c36b016d0dae1b5836d86da10b2214c4290943028c250c4a106a312ac1a8c3ef06a112ae03d84ab83b612ae19384ab854e12ae14384ab848a12ae21c84ab89560a5a255c0ef09570834255c385095712ac1f9c3f308e90fce1f9847687e70fb41f9c3f3077f0efc10243bf877e0e9e1d38407880e0ffe1ff845d88ba0f3222ec45d08fb11f41cb447d80aa11f616a847d84f211f6001847c86a3028c1a8c42906a312841a8c30706a30d44207c40f097312e4269440f8146103e214840f881e0f9625083e580f60f9605e83e5833a0f9621c83e587ca0a5a1f2c2ad07cb0f9425343e587ca134a1f2c3e507750f961f2842e87cb10341f2c2a507c90eee10483bb81de0eee1f383ba86a3028c1a8c42906a3103c1a8c4a106a301ec1a8c1db06a302f41a8c19d06a310e41a8c351052d0d460b28351825a0d461a883b286a30d44269435186a210be217834286a308241a8c0ef06a30f9c1a8c40d06a3)) (q (pg 4 0x1064222440188020fd2200c0e90803028c200c4010771100621c840188020a5a200c44f08030174200c1d9080310041fa440183f610062008222880304a4200c0e9080310041ca440188021122200c401038d0e5621c8395872a0a5a1cac44f072b01741cac1d9072b0e541fa439588320e560fd8395872a060a1cac0a3072b0cf41cac395098b131421b44c5814a1316262834b80f60d2e0ed834b864e0d2e1f3834b869610321a5c34b088d0d2e1a5817686970d2c16f44478832111e2238436888f0494223c0a5088f111c1c3440d881a027a206c34b01fd0d2e1a5840d881a0f321c3c0a3070f0cf41c3c395070f0c9c1c3c15d070f03741c3c285070f0e1c2314387858a0e1e1c383b2870f020c1c3c38708e311c40614471815a11c2227c44f07e9113e227841c889f113c215c16708570a24215c0e9085710ac22cc4590791116622c8479864a11e623c805688f311e41a3441d883a115e22b83fd87fa0fd21fec43907fb0ff414b43fd81de0ff621583fd87fa0bba1fec3fd00ad0ff61fe84bd897a11aa25ec4bd06af0d5c1a2435786ae0f221abc35706bb0d74226c44d08690d1e1448347868e110e221836888f30fbc23c439783b20e5a1a5c1d9069702b41a5c34b072d0fd621583f4885701b421543f587ea015a1fac3f504dd) (q (pg 3 0x5a1f7c16f07df0fbc23943ef83de0fbe1f783f487df0fbc22743ef87de106620c83c38786015a227c44f08730a9c21cc43907e910e621c83ab87560a5a1d5c3ab08010eae1d583e787ce12ba1f3c43907cf0f9c14b43e787ce10021f3c20d07cf113c1f3c2a707cf05741f3c0dd07cf0f9c1c9c393098d0e4e1c98385870a030a1c2c0f9070b076c1c244c7841a131a1d5c43907570eac14b43ab841a0eae15383ab860e0eae0ae83ab81ba0eae1f383ab87560f821d5c39307570eac23b43ab87560e5e1cb846e880310041cf44af883212be1e184ae88031004222c4450947128c1fa4445889e111622283f4888b) (pg 0 0x7de005a1f7c27b07df0fbc01b43ef87de))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem bank_eval_ok : (runProg 5 (evenMask 5) (s0, get4 s0 0) p0).2 = 456074313927964247045299571446670625812020798659064113448263547262794203136 := by decide +kernel

end ZH5BoolLeaf

open ReplayFast ZH5BoolLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
  have hb : Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4 = bankFn := Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4
  have hs0 : Good4 f s0 := by
    unfold s0
    rw [← hb]
    exact good4_build4 hf idxTree idx_ok
  have res : Sat f 456074313927964247045299571446670625812020798659064113448263547262794203136 := finish_target 5 5 hs0 p0 bank_eval_ok
  obtain ⟨k, hk, hok⟩ := res
  have hlo : k < 249 := by
    by_contra! hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 456074313927964247045299571446670625812020798659064113448263547262794203136 < 2^249 by decide +kernel) (Nat.pow_le_pow_right (by decide) hge))] at hk
    contradiction
  have hc := (show ∀ z : Fin 249, (456074313927964247045299571446670625812020798659064113448263547262794203136 : Nat).testBit z.val = true → z.val = 48 ∨ z.val = 60 ∨ z.val = 63 ∨ z.val = 80 ∨ z.val = 86 ∨ z.val = 105 ∨ z.val = 121 ∨ z.val = 139 ∨ z.val = 168 ∨ z.val = 176 ∨ z.val = 184 ∨ z.val = 208 ∨ z.val = 216 ∨ z.val = 223 ∨ z.val = 232 ∨ z.val = 237 ∨ z.val = 241 ∨ z.val = 248 by decide +kernel) ⟨k, hlo⟩ hk
  dsimp only at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
  · rw [h0] at hok; exact Bool.noConfusion (j4.symm.trans hok)
  · rw [h1] at hok; exact Bool.noConfusion (j10.symm.trans hok)
  · rw [h2] at hok; exact Bool.noConfusion (j14.symm.trans hok)
  · rw [h3] at hok; exact Bool.noConfusion (j2.symm.trans hok)
  · rw [h4] at hok; exact Bool.noConfusion (j8.symm.trans hok)
  · rw [h5] at hok; exact Bool.noConfusion (j5.symm.trans hok)
  · rw [h6] at hok; exact Bool.noConfusion (j12.symm.trans hok)
  · rw [h7] at hok; exact Bool.noConfusion (j17.symm.trans hok)
  · rw [h8] at hok; exact Bool.noConfusion (j0.symm.trans hok)
  · rw [h9] at hok; exact Bool.noConfusion (j1.symm.trans hok)
  · rw [h10] at hok; exact Bool.noConfusion (j7.symm.trans hok)
  · rw [h11] at hok; exact Bool.noConfusion (j3.symm.trans hok)
  · rw [h12] at hok; exact Bool.noConfusion (j6.symm.trans hok)
  · rw [h13] at hok; exact Bool.noConfusion (j16.symm.trans hok)
  · rw [h14] at hok; exact Bool.noConfusion (j11.symm.trans hok)
  · rw [h15] at hok; exact Bool.noConfusion (j15.symm.trans hok)
  · rw [h16] at hok; exact Bool.noConfusion (j13.symm.trans hok)
  · rw [h17] at hok; exact Bool.noConfusion (j9.symm.trans hok)
