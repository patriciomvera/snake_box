import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
def idxTree : Idx4 := (.node (.node (.node (.node (.node (.tip 0) (.tip 1) (.tip 0) (.tip 0)) (.node (.tip 11) (.tip 16) (.tip 11) (.tip 11)) (.node (.tip 20) (.tip 24) (.tip 20) (.tip 20)) (.tip 25)) (.node (.node (.tip 26) (.tip 32) (.tip 26) (.tip 26)) (.node (.tip 39) (.tip 41) (.tip 39) (.tip 39)) (.node (.tip 46) (.tip 47) (.tip 46) (.tip 46)) (.tip 49)) (.node (.node (.tip 61) (.tip 87) (.tip 61) (.tip 61)) (.node (.tip 103) (.tip 104) (.tip 103) (.tip 103)) (.tip 105) (.tip 106)) (.node (.node (.tip 112) (.tip 113) (.tip 112) (.tip 112)) (.node (.tip 114) (.tip 116) (.tip 114) (.tip 114)) (.tip 136) (.tip 137))) (.node (.node (.node (.tip 138) (.tip 147) (.tip 138) (.tip 138)) (.node (.tip 148) (.tip 167) (.tip 148) (.tip 148)) (.node (.tip 169) (.tip 173) (.tip 169) (.tip 169)) (.tip 178)) (.node (.node (.tip 179) (.tip 201) (.tip 179) (.tip 179)) (.node (.tip 202) (.tip 203) (.tip 202) (.tip 202)) (.node (.tip 204) (.tip 206) (.tip 204) (.tip 204)) (.tip 207)) (.node (.node (.tip 208) (.tip 209) (.tip 208) (.tip 208)) (.node (.tip 210) (.tip 211) (.tip 210) (.tip 210)) (.tip 214) (.tip 218)) (.node (.node (.tip 219) (.tip 220) (.tip 219) (.tip 219)) (.node (.tip 224) (.tip 238) (.tip 224) (.tip 224)) (.tip 240) (.tip 245))) (.node (.node (.node (.tip 250) (.tip 251) (.tip 250) (.tip 250)) (.node (.tip 255) (.tip 271) (.tip 255) (.tip 255)) (.node (.tip 275) (.tip 276) (.tip 275) (.tip 275)) (.tip 277)) (.node (.node (.tip 288) (.tip 289) (.tip 288) (.tip 288)) (.node (.tip 290) (.tip 300) (.tip 290) (.tip 290)) (.tip 301) (.tip 302)) (.node (.node (.tip 303) (.tip 333) (.tip 303) (.tip 303)) (.node (.tip 342) (.tip 343) (.tip 342) (.tip 342)) (.tip 345) (.tip 357)) (.node (.node (.tip 359) (.tip 361) (.tip 359) (.tip 359)) (.node (.tip 367) (.tip 369) (.tip 367) (.tip 367)) (.tip 371) (.tip 372))) (.node (.node (.node (.tip 374) (.tip 377) (.tip 374) (.tip 374)) (.node (.tip 378) (.tip 379) (.tip 378) (.tip 378)) (.node (.tip 382) (.tip 395) (.tip 382) (.tip 382)) (.tip 398)) (.node (.node (.tip 401) (.tip 408) (.tip 401) (.tip 401)) (.node (.tip 409) (.tip 425) (.tip 409) (.tip 409)) (.tip 427) (.tip 435)) (.node (.node (.tip 436) (.tip 467) (.tip 436) (.tip 436)) (.node (.tip 468) (.tip 514) (.tip 468) (.tip 468)) (.tip 523) (.tip 524)) (.node (.node (.tip 553) (.tip 561) (.tip 553) (.tip 553)) (.node (.tip 564) (.tip 567) (.tip 564) (.tip 564)) (.tip 570) (.tip 592)))) (.node (.node (.node (.node (.tip 602) (.tip 620) (.tip 602) (.tip 602)) (.node (.tip 623) (.tip 631) (.tip 623) (.tip 623)) (.node (.tip 633) (.tip 639) (.tip 633) (.tip 633)) (.tip 640)) (.node (.node (.tip 656) (.tip 659) (.tip 656) (.tip 656)) (.node (.tip 708) (.tip 713) (.tip 708) (.tip 708)) (.node (.tip 727) (.tip 732) (.tip 727) (.tip 727)) (.tip 734)) (.node (.node (.tip 735) (.tip 736) (.tip 735) (.tip 735)) (.node (.tip 737) (.tip 739) (.tip 737) (.tip 737)) (.tip 740) (.tip 748)) (.node (.node (.tip 754) (.tip 755) (.tip 754) (.tip 754)) (.node (.tip 756) (.tip 759) (.tip 756) (.tip 756)) (.tip 760) (.tip 764))) (.node (.node (.node (.tip 765) (.tip 796) (.tip 765) (.tip 765)) (.node (.tip 797) (.tip 798) (.tip 797) (.tip 797)) (.node (.tip 800) (.tip 801) (.tip 800) (.tip 800)) (.tip 802)) (.node (.node (.tip 803) (.tip 804) (.tip 803) (.tip 803)) (.node (.tip 805) (.tip 819) (.tip 805) (.tip 805)) (.node (.tip 822) (.tip 845) (.tip 822) (.tip 822)) (.tip 853)) (.node (.node (.tip 897) (.tip 898) (.tip 897) (.tip 897)) (.node (.tip 899) (.tip 900) (.tip 899) (.tip 899)) (.tip 901) (.tip 902)) (.node (.node (.tip 910) (.tip 952) (.tip 910) (.tip 910)) (.node (.tip 953) (.tip 958) (.tip 953) (.tip 953)) (.tip 974) (.tip 977))) (.node (.node (.node (.tip 994) (.tip 995) (.tip 994) (.tip 994)) (.node (.tip 997) (.tip 1001) (.tip 997) (.tip 997)) (.node (.tip 1003) (.tip 1006) (.tip 1003) (.tip 1003)) (.tip 1024)) (.node (.node (.tip 1030) (.tip 1040) (.tip 1030) (.tip 1030)) (.node (.tip 1043) (.tip 1059) (.tip 1043) (.tip 1043)) (.tip 1076) (.tip 1077)) (.node (.node (.tip 1079) (.tip 1082) (.tip 1079) (.tip 1079)) (.node (.tip 1098) (.tip 1099) (.tip 1098) (.tip 1098)) (.tip 1101) (.tip 1117)) (.node (.node (.tip 1118) (.tip 1120) (.tip 1118) (.tip 1118)) (.node (.tip 1124) (.tip 1126) (.tip 1124) (.tip 1124)) (.tip 1127) (.tip 1129))) (.node (.node (.node (.tip 1130) (.tip 1133) (.tip 1130) (.tip 1130)) (.node (.tip 1147) (.tip 1162) (.tip 1147) (.tip 1147)) (.node (.tip 1167) (.tip 1168) (.tip 1167) (.tip 1167)) (.tip 1172)) (.node (.node (.tip 1174) (.tip 1178) (.tip 1174) (.tip 1174)) (.node (.tip 1180) (.tip 1181) (.tip 1180) (.tip 1180)) (.tip 1183) (.tip 1186)) (.node (.node (.tip 1189) (.tip 1193) (.tip 1189) (.tip 1189)) (.node (.tip 1194) (.tip 1196) (.tip 1194) (.tip 1194)) (.tip 1200) (.tip 1202)) (.node (.node (.tip 1203) (.tip 1204) (.tip 1203) (.tip 1203)) (.node (.tip 1205) (.tip 1206) (.tip 1205) (.tip 1205)) (.tip 1208) (.tip 1210)))) (.node (.node (.node (.node (.tip 1211) (.tip 1227) (.tip 1211) (.tip 1211)) (.node (.tip 1228) (.tip 1231) (.tip 1228) (.tip 1228)) (.node (.tip 1232) (.tip 1242) (.tip 1232) (.tip 1232)) (.tip 1243)) (.node (.node (.tip 1244) (.tip 1259) (.tip 1244) (.tip 1244)) (.node (.tip 1263) (.tip 1267) (.tip 1263) (.tip 1263)) (.node (.tip 1270) (.tip 1272) (.tip 1270) (.tip 1270)) (.tip 1277)) (.node (.node (.tip 1291) (.tip 1295) (.tip 1291) (.tip 1291)) (.node (.tip 1296) (.tip 1298) (.tip 1296) (.tip 1296)) (.tip 1313) (.tip 1319)) (.node (.node (.tip 1358) (.tip 1365) (.tip 1358) (.tip 1358)) (.node (.tip 1368) (.tip 1369) (.tip 1368) (.tip 1368)) (.tip 1397) (.tip 1404))) (.node (.node (.node (.tip 1405) (.tip 1410) (.tip 1405) (.tip 1405)) (.node (.tip 1413) (.tip 1441) (.tip 1413) (.tip 1413)) (.node (.tip 1448) (.tip 1475) (.tip 1448) (.tip 1448)) (.tip 1482)) (.node (.node (.tip 1490) (.tip 1497) (.tip 1490) (.tip 1490)) (.node (.tip 1500) (.tip 1505) (.tip 1500) (.tip 1500)) (.node (.tip 1509) (.tip 1512) (.tip 1509) (.tip 1509)) (.tip 1536)) (.node (.node (.tip 1537) (.tip 1540) (.tip 1537) (.tip 1537)) (.node (.tip 1542) (.tip 1545) (.tip 1542) (.tip 1542)) (.tip 1547) (.tip 1548)) (.node (.node (.tip 1550) (.tip 1551) (.tip 1550) (.tip 1550)) (.node (.tip 1569) (.tip 1570) (.tip 1569) (.tip 1569)) (.tip 1573) (.tip 1582))) (.node (.node (.node (.tip 1584) (.tip 1587) (.tip 1584) (.tip 1584)) (.node (.tip 1600) (.tip 1601) (.tip 1600) (.tip 1600)) (.node (.tip 1609) (.tip 1610) (.tip 1609) (.tip 1609)) (.tip 1663)) (.node (.node (.tip 1676) (.tip 1679) (.tip 1676) (.tip 1676)) (.node (.tip 1692) (.tip 1694) (.tip 1692) (.tip 1692)) (.tip 1696) (.tip 1698)) (.node (.node (.tip 1700) (.tip 1706) (.tip 1700) (.tip 1700)) (.node (.tip 1708) (.tip 1709) (.tip 1708) (.tip 1708)) (.tip 1711) (.tip 1712)) (.node (.node (.tip 1713) (.tip 1714) (.tip 1713) (.tip 1713)) (.node (.tip 1715) (.tip 1716) (.tip 1715) (.tip 1715)) (.tip 1717) (.tip 1719))) (.node (.node (.node (.tip 1720) (.tip 1721) (.tip 1720) (.tip 1720)) (.node (.tip 1722) (.tip 1724) (.tip 1722) (.tip 1722)) (.node (.tip 1726) (.tip 1727) (.tip 1726) (.tip 1726)) (.tip 1728)) (.node (.node (.tip 1730) (.tip 1745) (.tip 1730) (.tip 1730)) (.node (.tip 1748) (.tip 1780) (.tip 1748) (.tip 1748)) (.tip 1781) (.tip 1783)) (.node (.node (.tip 1784) (.tip 1807) (.tip 1784) (.tip 1784)) (.node (.tip 1849) (.tip 1852) (.tip 1849) (.tip 1849)) (.tip 1855) (.tip 1856)) (.node (.node (.tip 1859) (.tip 1861) (.tip 1859) (.tip 1859)) (.node (.tip 1894) (.tip 1910) (.tip 1894) (.tip 1894)) (.tip 1911) (.tip 1922)))) (.node (.node (.node (.node (.tip 1923) (.tip 1936) (.tip 1923) (.tip 1923)) (.node (.tip 1938) (.tip 1941) (.tip 1938) (.tip 1938)) (.node (.tip 1944) (.tip 1945) (.tip 1944) (.tip 1944)) (.tip 1946)) (.node (.node (.tip 1947) (.tip 1948) (.tip 1947) (.tip 1947)) (.node (.tip 1971) (.tip 1972) (.tip 1971) (.tip 1971)) (.node (.tip 1973) (.tip 1974) (.tip 1973) (.tip 1973)) (.tip 1975)) (.node (.node (.tip 1980) (.tip 2044) (.tip 1980) (.tip 1980)) (.node (.tip 2052) (.tip 2053) (.tip 2052) (.tip 2052)) (.tip 2056) (.tip 2057)) (.node (.node (.tip 2058) (.tip 2060) (.tip 2058) (.tip 2058)) (.node (.tip 2062) (.tip 2065) (.tip 2062) (.tip 2062)) (.tip 2067) (.tip 2069))) (.node (.node (.node (.tip 2071) (.tip 2073) (.tip 2071) (.tip 2071)) (.node (.tip 2075) (.tip 2096) (.tip 2075) (.tip 2075)) (.node (.tip 2100) (.tip 2106) (.tip 2100) (.tip 2100)) (.tip 2107)) (.node (.node (.tip 2108) (.tip 2109) (.tip 2108) (.tip 2108)) (.node (.tip 2111) (.tip 2113) (.tip 2111) (.tip 2111)) (.node (.tip 2118) (.tip 2121) (.tip 2118) (.tip 2118)) (.tip 2127)) (.node (.node (.tip 2129) (.tip 2130) (.tip 2129) (.tip 2129)) (.node (.tip 2132) (.tip 2133) (.tip 2132) (.tip 2132)) (.tip 2149) (.tip 2158)) (.node (.node (.tip 2164) (.tip 2165) (.tip 2164) (.tip 2164)) (.node (.tip 2173) (.tip 2178) (.tip 2173) (.tip 2173)) (.tip 2191) (.tip 2221))) (.node (.node (.node (.tip 2222) (.tip 2223) (.tip 2222) (.tip 2222)) (.node (.tip 2237) (.tip 2238) (.tip 2237) (.tip 2237)) (.node (.tip 2239) (.tip 2240) (.tip 2239) (.tip 2239)) (.tip 2241)) (.node (.node (.tip 2242) (.tip 2250) (.tip 2242) (.tip 2242)) (.node (.tip 2255) (.tip 2257) (.tip 2255) (.tip 2255)) (.tip 2273) (.tip 2278)) (.node (.node (.tip 2281) (.tip 2308) (.tip 2281) (.tip 2281)) (.node (.tip 2309) (.tip 2337) (.tip 2309) (.tip 2309)) (.tip 2361) (.tip 2369)) (.node (.node (.tip 2375) (.tip 2376) (.tip 2375) (.tip 2375)) (.node (.tip 2386) (.tip 2392) (.tip 2386) (.tip 2386)) (.tip 2393) (.tip 2400))) (.node (.node (.node (.tip 2411) (.tip 2417) (.tip 2411) (.tip 2411)) (.node (.tip 2419) (.tip 2425) (.tip 2419) (.tip 2419)) (.node (.tip 2429) (.tip 2433) (.tip 2429) (.tip 2429)) (.tip 2437)) (.node (.node (.tip 2473) (.tip 2475) (.tip 2473) (.tip 2473)) (.node (.tip 2501) (.tip 2520) (.tip 2501) (.tip 2501)) (.tip 2545) (.tip 2550)) (.node (.node (.tip 2558) (.tip 2563) (.tip 2558) (.tip 2558)) (.node (.tip 2570) (.tip 2581) (.tip 2570) (.tip 2570)) (.tip 2592) (.tip 2594)) (.node (.node (.tip 2596) (.tip 2598) (.tip 2596) (.tip 2596)) (.node (.tip 2600) (.tip 2604) (.tip 2600) (.tip 2600)) (.tip 2606) (.tip 2608)))))

def s0 : Store4 := build4 bankFn idxTree

set_option maxRecDepth 65536 in
theorem idx_ok : allLt 2645 idxTree = true := by decide +kernel

set_option maxRecDepth 65536 in
def p0 : Prog := (q (q (q (q (pg 4 0x6c21abc35703610d561aa81b086a70d4c0d8435186a201421a7c34f00a10d361a6805086970d2c0d843bd877a00121dec17500150eee1dd800487770bd400543b9877200121dcc0f500150ede1db81fa876f09d40f143b5876a07ea1dac07503c50ece1d981fa876707540f143b1876207ea1d8c15503c50ebe0168024875b06340c243ab861a06121d4c2c503090e9e0628184874b09140c243a3808a00921d0c1a503090e7e1928024873b0494012439b854a00921ccc0a500490e5e1128184872b0c140024393820a00121c8c28500090e3e0428004871b08140fd438b853601421c4c09b03610e1e0558200870b08ac1004383805608021c0c18b04010dfe185800086fb042c000437b851600021bcc20b00150dde151805086eb028c0d84373853208021b8c09904010dbe10c800086db0064000436b84e201421b4c07100a10d9e0e8805086cb0544028436385a201421b0c0d100a10d7e128805086bb0b24100435b819208021acc24900010d5e024800086ab06a40004353865200021a8c2e104010d3e0708200869b0984100434b80c200021a4c04104010d1e0d08000868b0c840004343824200021a0c2a104010cfe0508200867b0884000433b8042000219cc18100010cde1808000866b0404100433385020802198c0810001) (pg 4 0x1f221cc43700dd10de1078196886b059c077443382ce08da218c09d058d10be217814a885f10bc01b442f885a0962216c08f04dd10ae21581ae8857003c215c317029510a60fa8330884f007403344258846091a211c19d037910861df84218842107a210c3370461107e1df8030883b05ec002441b85f6001220cc0fb0009105e13d8004882b01ec002441383b60012208c15b0009103e16d81fa881b036c0fd440b84b607ea204c1bb0009101e09d8004880b0aec002440381760012200c23b00090ffe01d81fa87fb066c0fd43fb863607ea1fcc21b03f50fde00d81fa87eb07cc0fd43f382e607ea1f8c2f303f50fbe07981fa87db0c4c0fd43eb822607ea1f4c29303f50e1e1c38024870b0e140124383870600921c0c38100490dfe1bf818486fb0df40c2437b86f606121f3c16300150f96171800a87c7038c00543e184c6002a1efc06300150f760e181e287b7050c00543d98586002a1ebc0c300150f56121800a87a7010c00543d18346002a1e7c32300150f3609181e2879705e40f143c985f2078a1e3c0f903c50dce1b9802486e30dc4012436f86de06121b6c36d03090f161e2800a878b07c400243c38786002a1e1c17100090f061e0800a87830bc400243bf877e078a1dfc0f103f50d761ae805086b70d6c028435986b2)) (q (pg 4 0x5a21aec35d052112d61dc825489670ee406a44b187660652257c3b1016912b61da809486f70dec155436d86da0c62255c3bf046112a61e28228894f0f1405444a5877600d21b9c3730371128e1ae811086ff0dfc01944a1869e0622227c34f089d102620184098812127e067835e8913122416e449d825609aa21cc43908a9126e01e81dc89330a7409e4497825604ca24ac49501b112560cc849580720822249c01706f112460ce8026891f095c1ca448d877a0452240c0170901122e24480868913027415e4487854e0e32242c00f045d120e093838c89030f5c1bc447f833a0a1a23ec3c5025111ee219818e875f0ebc00a4479821211de1e282a888eb023c057447387860ac2238c269083d11be01e805c88db0474003446b877a0c52234c0a70719119e0d5814a88cb0ef4232c16d0229118e1da846384da118e1f8809488c3003c18b445f811e013a22ec3b508bb09b414a445b8706116e1c3845b88b603fa22dc41700e5113e227829e88b3073414a445787a6115e0cc830288ab0ae412c445383de0de2228c38108a30e0c025444f86a2113e227811e889f1054227c1ab042511360b3816e8897079c08b444985ce0bba223c441012d11160b3813688870b9c0db444185ce02da21fc43f022d10fe0f3802e887b01bc12c443b853a) (pg 4 0xa0c249437f86fe11aa1bfc37f01b10dfe1d1837087130e241bf44ef815a0e5a276c06d09db0b341cb43d787ae0de2224c44904f113ae1b0835a89d30f9c24944e787b6114a201c40309cf104424743c187860f061e0835c8663022c19844bf811612fa214c08b08510e5e0458396882f105c0e943e387c6114a272c1cd0979138e20c83db87b6138e1e8849e8893112418743e187020f861c383e1826609fa253c34f094f0d34253434386860f861a381ea86a70d4c1f0c355083d0e4e1c983e188260f8620e83e187c2127a1f0c3e109c70f3c22944e184d212ea259c3e70965137e1c184df8702092a26ec21f09bb022c26ec03f09bb0afc19843d987b2114a26dc19901b10d2e004847c88e30fdc238435786de0d5a1bec37d06950dfe1ac837e89b304740be44d7853a0c1a26ac29d0479134e0b3815689a3059c16b44cf82ce053a266c167055d130e17384c289970b9c09744c985ce043a263c03d01790e360ce838c8663067419844c5833a03f225fc09d097d10a600e8428872b035c1ca4379842e0de21afc2cf06bd130e127835e872f011c1cb438d864e0e32260c1a707190cc618e8330897f08741984459876a116225ec3b105690dc61b8823889770efc058435786ae07e21a5c34b00d512e61e18130896f0ee416a435b86b6))) (q (q (pg 4 0x103c25e44ff842213fa21dc43b04cd13b612384ec87a70f4c1bc437182060dc224bc405092d11a605684ac87630ec4234c40d08d1122619e84898676122624480828913122425d44b5881612d6048815288e3103c238c08d09c912b61fc84ac884b0844212c12d084b10942384425884a118a241c3fd09070ab415943ef87de120e205848289eb0cb427a436585ee0d961b2845286cb0d9425a436586ca12da1b2c36507170e2c1bbc37709f1112622484788893042422444ff87e612aa261c3cf09870f5426144fd86ce13f61a484a289f705040af435787060d5e1c083578096057a240c3bb09011236176848c89d30f1427444a9869e12a61a684a8875b0eb41ab44f9883a127a1bfc3ff096112f61ee84bc867f0cfc14b433f867e00da19fc437067f133c19fc475067f10b419fc277067f0cfc23e433f867e036219fc33f06fd13de13b846a89eb03a415944678896119a1f1c3c507c512fe1b384bf869212821a1c21106870d0c0a943438686089a1a1c343020d0d0e1a18186868711bc1a1c46d06870d0c255434388420d0e1a184be89e7105424744ed89da12b2278c4f1091d13c6278845288131024247445d87e211721cbc4df02bd13961ee84e487570eac1cb44f1883a13c620983da89c7138c24744e389c6114a249c0790927) (pg 4 0x127a20bc387082f0e0c20b44a38946014a251c40706b512f606684bd82da12f625e82de86d30da4251436787020d9e1c1836786ce11aa1b3c36700ed0d9e230804a882f03b420b4483870a120e1c08483801203aa24fc385093f0e0c24fc41b00250d761ff835c872f0e5c0af439785820e5a273c3df09cd0f561e783d587aa127a1b2c2c108f90d6623a834a86ab0d541acc35906c90d061a080d886e30e3c204435d879a0d721d1c4b507471084120436588160b4a239c1c1085710ac23944e38806138a1a6c34d06c90d061a083a28687102c1a144e38776138a278c3bb09e10d961dc836489cf0eec27344098776102224ac34d09290e4e1c883928913072424444b5865612d227ac3fd09e9100e1dd840287af0eec1eb43d987760f621d1c3a306e10fd61fa848289d30ee4274434986920d9a1fdc3f9097513861fb84e088db102c236c3eb08db0fcc236c3b708db0efc236c46d07f511b624c846d89ae11b6236841e88db11b4069446d832611b6059846d88da0fba236c46d09b313641bec37d03d50df61be816a87f70fac1fdc3b707f70bf41fdc1fd07f70fec24343fb87f607aa1fdc3fb02d50fee1fd837d801a0df21aec0e509610d9e1b3835c875f0f9c1d7c3af09650ebe1d784b686e7073c1b9c37308790e2e0a6815286f3)) (q (pg 4 0xfc1b7c36f028d0dbe211836f86de13821b7c3f706df09a41b7c36f083d0dbe1a2836f86de071a1b7c49b06df0dbc101436f86de10a623f842988520aca214c48908510d0e1f9834287eb0ecc1fa437587660dd21bec38f06f90f561c183d5870e09ca254c2c109510fa620583e886bf13ec1b94495851e1256017849487eb102c1ba4495892a11f219dc423067711fc19dc06906770cec1fd433b86760fd21efc3df06bd0f7e1ef83d4893b101424e449f8702127e1c1849f83820b2a223c44700fd13661c784d886e70e041b9c38306e70dcc165446788ce0ada1d7c1d7075f05dc1d74447888e127a223c44706ad0e361e4805e872b05040e54373886e0dca200c40107290f561ea8452880310041c644b387e612ce10884b2874f0e9c1d2c3a506f10e36203835e87d30fa41c6437587d20dd61ff838c8717004425543f187e20e2e206838a87bb103c1eec3dd06eb039c1bac27d06eb03741bac375095d0dd61ba802286eb0dd41d6443b87ba10ee207843b841a10ee0e6843b8876139221dc43b044512de0a084788687087c1a14331843e0cc2214c21f085112ce10f84b288930f9c224c28d089112ce21184b388420cc21bec2b706fb0e1410944d9826a12921f7c1cd07df0f7425744ab87f212aa1b9c39b06e70cd41b9449f851a) (pg 4 0xbac233c1c108cf119c1e1446788ce047a233c467089d0f0e1e18415882a127a20ac41501fd10562258414895312a402f44a9895213ca254c1c1095312a421544a987ca12a61c184a9895201fa254c1e9095312a41e8c3d1085d0f461e881fe87a302e421d44f3872a0bfa1bec1ab06fb0df42794395872a12c2254c02f095312a41e8c3c507a30eec1e8c2c107a30f9c1e8c3d108ed0f461e884f087a30f4422943d185120f461e88370872f0e5c05f434f869e0d461a884e389c6067a24fc49f017d0e561ca83d687b30464041439588960e561c0839487af060c1ebc02f07af0e0c1ebc3c507af05041ebc3d708ed0f5e1eb835687af0f5c21743d787ae0dca1ebc43707af01e41ebc3d707b30f6419f44e38836138e1468092880711841ab44e187ce0f621f2c44b06ad10ae0e0842b870610aa20ac41507cb0f9427043e587ca100a270c1ab09c31054270c4e109c51386270840289c30c241be44b1879212c6258805e896312c416f44b1857212c61c184b1828210ba1eac3c700bd139e1c184e78702139e0a080ca87e3108c1f8c49107e30fc41c543f1868e0fc61a283f088131054039440388061022201c40309cd0e6e0eb839b80ae0e6e1cf839b87360f560f683d486df0f341b7c32d06df0ff41b7c36f09610dbe1b780c686df)))) (q (q (q (pg 4 0x136626c834d869a12921a6c1b5069b01541a6449989be03fa26ac21109ab135424cc49909af135c1d1c3a309fd137e1f284de875707341d5c3f90757091c1d5c0e707570eac22c43ab875612b21d5c3ab09c90eae1d583ee875705141d5c1c5075707941d544df872a137e26f84fc89bf137c260c02f09830504260c4c108ed13060c184c18622130626083dd865e0f761a4839a89bf137c1ee44df8282137e22584de87bb00bc1eec14107bb0f7423b43dd84a60f760c183dd87ba13f21eec31107bb13041eec32f07bb015c1eec34908b5130623084e687130fc425943b5844e0ed610383b587f20ed61da8389877e0e26136838988160e26108838987120b4a1c4c389098113b60a284ed838a13b2234c2cd08d112d624884b587f212d613684b5896a12ca238c40f08e30734238c3f908e3091c238c0e708e311c41ee447188e21162238c471095911c623883a987520fba1d4c3a907430e841d543a7839a0e9e1fc83a7848e0e9e07383a7874e11621d3c3a709590e9e23883a7874e13be1d084ee89db13bc27644fd89fa12c227ec4fd017d13f61e484fd89fa017a27ec4fd095113f60c184fd89fa119a27ec25309fb13f421544fd866a13f61c184fd870a13f627e849e89fb13f404b44fd899613f622084fd89fa0da61b4821288cf) (pg 4 0x12162208485890a0f261ca83c987920c7a1e4c23507930f241a7c34f003d0d3e1a7848187ce1206240829e89031204248c49101bd106e20d84fc88370e5420dc41b06a70d4c24c435387e60d4e1a982fe86a70d4c273435388460d4e1a983f187e212ca1f8c3f103fd139e27382fe89cf139c0ff44e7881a0eaa20dc3950837060c20dc4df0837106c273441b88360e3220dc28d0837106c1d7c141075f0ebc25b43af875e11221d7c485075f04e41d744e789ce102a273c44b09cd124624883eb848e0fae1f5845c87d708441f5c26d07d70fac212c3f908491246136849187f21242212c42508d311a4237c46f09d911be23783b488df0034237c46f098f131c210c03f084310841a14421884213fa210c42107770cac120440b881601fa205c4df0817102c1dd440b881613861e284e187921386270825e89c30f2c270c4e1037d1246248835586aa12d21ddc3bb09f90eee1dd84f287770fe41ddc4df07770eec1db43bb88460eee1a983bb896a03fa1dbc3eb076f00bc1dbc141076f0edc23e43b781ee0ede1db84fc876f0edc27943b787f20ede1db83bb878a0eee01483bb877e0eee02c83bb8776135612384d589aa126226ac26d09ab135423144d589aa104e11684138826121a209c11b0827104c24744138826107620e83db87b6)) (q (pg 4 0xfde13483f787ee0ff61fe847f865a11fe1e6847f88fe0dba23fc2e508ff099423fc0e508ff11fc19cc25d0673057419cc33901050ce619c836c86730ce419ec33d0917122c25d448b891613d223fc26908ff0fdc23fc47f09131224262448989120aca200c23f08010f7e11f83de898708fc2614393847e0e4a262c47f098b13141bdc37b05650fa61f983e8874f0e9c23843e587960f961f2805e87cb0f9403f43e585820f961f2836687cb0e0c1f2c3e5072d0f961f2813e87cb0f9423943e587ca10ba1f2c3e5087710ec01b443b88c210ee0f4843b817210ee017843b885a10ee21d835986b20d921acc35901b10d661ac81fe86b30b64274433f867e04fa19fc34b03bd0d9e1b3833e86cf0d9c05f436786ce0bfa1b3c36706b10d9e1e6836786ce117e0e0845f88be127a22fc45f06b9117e22f803688bf117c0e3445f88be0f6621683d989360f661ec84b887b305241ecc3d901b10d66001835986b20bfa19fc39502fd0d9e116836686b30d641cb435986b2077a1acc1c106b30d6401b435986b20cfa1cac23f072b0afc1cac39509610e561e2839580520e561ca84fc872b01641cac39509bf137c242c485083512160fb8485890a0c7a242c485023d1216242840d881a067a206c40d07130e241d54485890a129a242c485061d) (pg 4 0x11d41c8c39108ed0e4621683918722025a1c8c4cb072313241c8c40307230c441c8c38707230e0c1c8c391097f12fc03944bf897e0d2225fc455097d0e4604f8391872201fa1c8c39102bd0e461c880de872313ec1c8c391006d0e4623a8391872211da1c8c39108f90e461c88096872313241c8c4610723112c1c8c3c507230e541c8c39102fd0e4619a839180b60e461c884198832104620884ab86ea12ae25584a0895712ac1ef44ab83c2077a1c5c09f0717108c1c5c38b02bd0e2e1c580de871713ec1c5c21507170e2c1ab438b871600da1c5c47507170e2c23b438b8716025a1c5c4c9071711841c5c44b0717100c1c5c39507170e2c0bf438b870e0e2e1c1838b866a0e2e1c584aa87170e2c1fd438b83d20e2e0a4838b880e0e2e1c5827e87170cec1c5c38b09b90e2e1c58409881203fa204c40900e51026204845b8722116e20c845b8822116e22d84c389860e6a261c4c30941130e26183e2880f101c1ab4407880e00da203c42d080f101c14b4407888a101e2258407880e037a203c4fb080f0e1c203c381080f101c0d94407880a101e203849488130e1c204c3830811100e201805686970f2c09f447b88f60d2a23dc47b090510fe21f80be887f10fc1cb443f887e0d921bac3bf06eb0fe41ba4417882e07fa20bc41701fd))) (q (q (pg 4 0xe4e1c9807e87270e4c264439385120e4e1c9837586ea07fa1bac40f06eb0dd423dc47b03bd11ee23d849688f7101423dc47b06810e4e04f839388c20e4e2258393878a0e4e1dc8393872613a21c9c393079f0f3c20044c9896e1326264807e89930fe4264c42309931134264c4c9083d13260f484c98992057a264c395099313240bf44c989f6132626483568993132401b44c988ea132626484768993132404b44c98992100e201836b877e0dae1c3836b87060dae19a836b86d6017a1b5c36b09410dae1b583f580e60fd61fa80fe87eb0fd41e3c3c7067d12de25b815e896f12dc06f44b789f612de25b8356896f12dc01b44b788ea12de21684b7896e136e26d805e89b70f1c26dc4db027d1136226815e889b113406f444d842a11362268356889b113401b444d88ea11362268296889b134c226c44d08af0e5422bc39908af0e7c22bc14908af101c22bc1ad08af115c1eac3d5027d0f561ea833687ab12dc1ea433782920cde19b815e866f0cdc1ab4337872a0cde2038337866e0e2a19bc337068f0d1c26e4347868e0e461c8827e872306441c8c4fb07230e4401b439188ea0e461c88476872302241c8c39102fd0e461fc8391877e0e461c8807e87230e44236c46d01fd11b61fa846c87230e441ab439189f60e461c880368723) (pg 4 0x103e20784bc881f016c207c40f07830f0403943c1878201fa1e0c34907830f041be449d893a0a5a24ec433093b0e5424ec49d02fd12761c2849d80ca127624e84d381ca077a1cfc39f02bd0e7e1ca839f80060e7e1cc839f873e134e11984d389a60d5a269c4d3052d134e26984f7849a13de27b835689ef0fdc27bc4f705fd13de21b84f687ef0c441fbc39907ef0e7c1fbc21507ef0fdc0af43f7872a0fde1fb817e87ef0fdc26743f780060fde1fb835687ef0fdc14b43f7899a0fde22283f789a60fde02683f787ee128a1fbc05907ed128e1c384a38666128e1c084a3894609fa251c4a307c1133e26780de899f13ec267c4cf06ad133e2678036899f10b4267c4cf09b5133e2678479857e11e623c80de88f313ec23cc47906ad11e623c803688f311d423cc43708f30f1423cc479087310e403f443988720e9e1d382de874f0e9c1dcc3b903fd0ee61dc83e787ce0f4e1e9834a887313ec21cc43906ad133e15f84cf899e057a267c4cf01bd133e27d84cf899e0d5a267c4cf006d133e23a84cf899e11da267c42d099f133c14b44cf888a133e26783f9872a0fe61fc817e87f30fe4211c387084700fc211c423089b11341c5444d889a0d161a2841e868b0d1419dc33b06610cee19d84b7896e09fa25bc4b7080d12de17484b7896e)) (q (pg 4 0x10dc221c443099b1334222c445093b09dc24ec49d09451276116849d893a10ce21983ff87fe077a1ffc3ff086310c41bf44318862031a218c431028d10c62188427884e0e3e1c7849a871f0e3c1f6c3ed07d30fa40ff43e987d2105a1f4c3e9088f111c246c48d06bd0fb61f681de87db0fb4220c395088311040bf444187fe11061df844188820fce1f980fe87e70fcc1d844418882025a220c44308831104265c4cb070f0fdc1c3c38705fd0e1e1888387870e0e161c2838387060d261a4807286930d240e9434982da0d261a4833486930d241cec20d073b084c03f449b8622126e001849b873e126e24d827e8937126c14b449b8866126e24d81de8937043424dc49b02bd126e24e849b899a126e222849b8936128a24dc22d09370e5424dc49b02fd126e1e6849b89360dfa24dc49b038d126e24d839d873a0e661cc84d189a210d60b28435886a0cce1c3833386660e061c0836386c606ca1b1c14906c70d8c1ad436386c6020a1b1c36306c30d841e5c11907970f2c202c159027d10ce2228433886610162668405870e10161c28405866610161c08405880a13ae27580ea89d713ac0d94335886e0cd613b8335866a025a19ac443066b132c19ac44b066b0fdc19ac33505fd0cd61de833586220cd61c3833587060cd619a846588ca) (q (pg 3 0xf9423b43e587ca0b7a1f2c3e506e50f960ec83e582120f9618883e487ef0fdc1cf43f787ee10de21b815e886f10dc1ab4437886e00da21bc42d086f050412c43f785720e321cfc39f07ef0fdc06f43f787ee10de21b82fe886f10dc0af4437886e0d5a21bc43708c309dc230c46108d51186230803688c310b4230c47508c311841dec3bd078b0f1427dc4fb0927124c12c449389260dca249c49308ed124e24980d8873f0e7c0af439f873e11421cfc39f072b0e5413f4395872a057a1cac395079b0f340bf43cd879a0ece1d983bf80060efe1fb83bf877e0bfa1dfc3bf08870c44221c443012d110e22182968887) (pg 2 0x3f702bd0fde1fb842d885a02fa216c0c1085b10b41cb442d885a00da216c42d08ab1154225445588aa0e32225c3f70897112c1cb444b8896125624a8036892b10b424ac4950695125624a843e892b002424ac161092b125405f44958182125624a847588ea037a23ac47507cb))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem bank_eval_ok : (runProg 5 (evenMask 5) (s0, get4 s0 0) p0).2 = 6901852070508613105263971806412391160121965680616385379746573491109888 := by decide +kernel

end ZH5BoolLeaf

open ReplayFast ZH5BoolLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  have hb : Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.zh5BankH2 = bankFn := Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.zh5BankH2
  have hs0 : Good4 f s0 := by
    unfold s0
    rw [← hb]
    exact good4_build4 hf idxTree idx_ok
  have res : Sat f 6901852070508613105263971806412391160121965680616385379746573491109888 := finish_target 5 5 hs0 p0 bank_eval_ok
  obtain ⟨k, hk, hok⟩ := res
  have hlo : k < 233 := by
    by_contra! hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 6901852070508613105263971806412391160121965680616385379746573491109888 < 2^233 by decide +kernel) (Nat.pow_le_pow_right (by decide) hge))] at hk
    contradiction
  have hc := (show ∀ z : Fin 233, (6901852070508613105263971806412391160121965680616385379746573491109888 : Nat).testBit z.val = true → z.val = 49 ∨ z.val = 56 ∨ z.val = 72 ∨ z.val = 113 ∨ z.val = 145 ∨ z.val = 169 ∨ z.val = 176 ∨ z.val = 184 ∨ z.val = 195 ∨ z.val = 208 ∨ z.val = 216 ∨ z.val = 232 by decide +kernel) ⟨k, hlo⟩ hk
  dsimp only at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · rw [h0] at hok; exact Bool.noConfusion (j8.symm.trans hok)
  · rw [h1] at hok; exact Bool.noConfusion (j6.symm.trans hok)
  · rw [h2] at hok; exact Bool.noConfusion (j10.symm.trans hok)
  · rw [h3] at hok; exact Bool.noConfusion (j7.symm.trans hok)
  · rw [h4] at hok; exact Bool.noConfusion (j9.symm.trans hok)
  · rw [h5] at hok; exact Bool.noConfusion (j0.symm.trans hok)
  · rw [h6] at hok; exact Bool.noConfusion (j4.symm.trans hok)
  · rw [h7] at hok; exact Bool.noConfusion (j5.symm.trans hok)
  · rw [h8] at hok; exact Bool.noConfusion (j11.symm.trans hok)
  · rw [h9] at hok; exact Bool.noConfusion (j2.symm.trans hok)
  · rw [h10] at hok; exact Bool.noConfusion (j3.symm.trans hok)
  · rw [h11] at hok; exact Bool.noConfusion (j1.symm.trans hok)
