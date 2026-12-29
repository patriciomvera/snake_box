import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
def idxTree : Idx4 := (.node (.node (.node (.node (.node (.tip 0) (.tip 1) (.tip 0) (.tip 0)) (.node (.tip 5) (.tip 9) (.tip 5) (.tip 5)) (.tip 12) (.tip 21)) (.node (.node (.tip 34) (.tip 36) (.tip 34) (.tip 34)) (.node (.tip 50) (.tip 57) (.tip 50) (.tip 50)) (.tip 59) (.tip 60)) (.node (.node (.tip 63) (.tip 66) (.tip 63) (.tip 63)) (.node (.tip 68) (.tip 82) (.tip 68) (.tip 68)) (.tip 92) (.tip 98)) (.node (.node (.tip 109) (.tip 110) (.tip 109) (.tip 109)) (.node (.tip 113) (.tip 115) (.tip 113) (.tip 113)) (.tip 116) (.tip 117))) (.node (.node (.node (.tip 123) (.tip 129) (.tip 123) (.tip 123)) (.node (.tip 132) (.tip 134) (.tip 132) (.tip 132)) (.tip 135) (.tip 137)) (.node (.node (.tip 138) (.tip 160) (.tip 138) (.tip 138)) (.node (.tip 163) (.tip 165) (.tip 163) (.tip 163)) (.tip 166) (.tip 169)) (.node (.node (.tip 172) (.tip 192) (.tip 172) (.tip 172)) (.node (.tip 193) (.tip 194) (.tip 193) (.tip 193)) (.tip 202) (.tip 203)) (.node (.node (.tip 204) (.tip 206) (.tip 204) (.tip 204)) (.node (.tip 209) (.tip 216) (.tip 209) (.tip 209)) (.tip 226) (.tip 245))) (.node (.node (.node (.tip 247) (.tip 251) (.tip 247) (.tip 247)) (.node (.tip 276) (.tip 289) (.tip 276) (.tip 276)) (.tip 290) (.tip 302)) (.node (.node (.tip 303) (.tip 304) (.tip 303) (.tip 303)) (.node (.tip 308) (.tip 318) (.tip 308) (.tip 308)) (.tip 333) (.tip 335)) (.node (.node (.tip 337) (.tip 339) (.tip 337) (.tip 337)) (.node (.tip 350) (.tip 367) (.tip 350) (.tip 350)) (.tip 368) (.tip 372)) (.node (.node (.tip 373) (.tip 374) (.tip 373) (.tip 373)) (.node (.tip 375) (.tip 376) (.tip 375) (.tip 375)) (.tip 377) (.tip 380))) (.node (.node (.node (.tip 425) (.tip 484) (.tip 425) (.tip 425)) (.node (.tip 502) (.tip 503) (.tip 502) (.tip 502)) (.tip 506) (.tip 523)) (.node (.node (.tip 541) (.tip 542) (.tip 541) (.tip 541)) (.node (.tip 559) (.tip 560) (.tip 559) (.tip 559)) (.tip 561) (.tip 564)) (.node (.node (.tip 567) (.tip 569) (.tip 567) (.tip 567)) (.node (.tip 570) (.tip 573) (.tip 570) (.tip 570)) (.tip 616) (.tip 618)) (.node (.node (.tip 655) (.tip 656) (.tip 655) (.tip 655)) (.node (.tip 658) (.tip 682) (.tip 658) (.tip 658)) (.tip 684) (.tip 685)))) (.node (.node (.node (.node (.tip 688) (.tip 691) (.tip 688) (.tip 688)) (.node (.tip 694) (.tip 697) (.tip 694) (.tip 694)) (.tip 710) (.tip 719)) (.node (.node (.tip 721) (.tip 722) (.tip 721) (.tip 721)) (.node (.tip 725) (.tip 726) (.tip 725) (.tip 725)) (.tip 734) (.tip 739)) (.node (.node (.tip 740) (.tip 754) (.tip 740) (.tip 740)) (.node (.tip 756) (.tip 760) (.tip 756) (.tip 756)) (.tip 764) (.tip 765)) (.node (.node (.tip 772) (.tip 778) (.tip 772) (.tip 772)) (.node (.tip 780) (.tip 781) (.tip 780) (.tip 780)) (.tip 782) (.tip 788))) (.node (.node (.node (.tip 791) (.tip 798) (.tip 791) (.tip 791)) (.node (.tip 799) (.tip 801) (.tip 799) (.tip 799)) (.tip 804) (.tip 821)) (.node (.node (.tip 837) (.tip 838) (.tip 837) (.tip 837)) (.node (.tip 852) (.tip 885) (.tip 852) (.tip 852)) (.tip 889) (.tip 890)) (.node (.node (.tip 904) (.tip 918) (.tip 904) (.tip 904)) (.node (.tip 919) (.tip 920) (.tip 919) (.tip 919)) (.tip 929) (.tip 955)) (.node (.node (.tip 969) (.tip 971) (.tip 969) (.tip 969)) (.node (.tip 996) (.tip 997) (.tip 996) (.tip 996)) (.tip 998) (.tip 1029))) (.node (.node (.node (.tip 1030) (.tip 1040) (.tip 1030) (.tip 1030)) (.node (.tip 1093) (.tip 1099) (.tip 1093) (.tip 1093)) (.tip 1121) (.tip 1125)) (.node (.node (.tip 1126) (.tip 1131) (.tip 1126) (.tip 1126)) (.node (.tip 1132) (.tip 1133) (.tip 1132) (.tip 1132)) (.tip 1147) (.tip 1156)) (.node (.node (.tip 1165) (.tip 1169) (.tip 1165) (.tip 1165)) (.node (.tip 1182) (.tip 1184) (.tip 1182) (.tip 1182)) (.tip 1189) (.tip 1191)) (.node (.node (.tip 1193) (.tip 1196) (.tip 1193) (.tip 1193)) (.node (.tip 1199) (.tip 1200) (.tip 1199) (.tip 1199)) (.tip 1201) (.tip 1202))) (.node (.node (.node (.tip 1203) (.tip 1204) (.tip 1203) (.tip 1203)) (.node (.tip 1205) (.tip 1206) (.tip 1205) (.tip 1205)) (.tip 1207) (.tip 1208)) (.node (.node (.tip 1210) (.tip 1211) (.tip 1210) (.tip 1210)) (.node (.tip 1227) (.tip 1242) (.tip 1227) (.tip 1227)) (.tip 1243) (.tip 1244)) (.node (.node (.tip 1249) (.tip 1253) (.tip 1249) (.tip 1249)) (.node (.tip 1256) (.tip 1258) (.tip 1256) (.tip 1256)) (.tip 1274) (.tip 1325)) (.node (.node (.tip 1351) (.tip 1354) (.tip 1351) (.tip 1351)) (.node (.tip 1355) (.tip 1356) (.tip 1355) (.tip 1355)) (.tip 1358) (.tip 1370)))) (.node (.node (.node (.node (.tip 1375) (.tip 1387) (.tip 1375) (.tip 1375)) (.node (.tip 1391) (.tip 1396) (.tip 1391) (.tip 1391)) (.tip 1403) (.tip 1410)) (.node (.node (.tip 1412) (.tip 1425) (.tip 1412) (.tip 1412)) (.node (.tip 1426) (.tip 1429) (.tip 1426) (.tip 1426)) (.tip 1433) (.tip 1434)) (.node (.node (.tip 1436) (.tip 1439) (.tip 1436) (.tip 1436)) (.node (.tip 1441) (.tip 1448) (.tip 1441) (.tip 1441)) (.tip 1459) (.tip 1462)) (.node (.node (.tip 1463) (.tip 1470) (.tip 1463) (.tip 1463)) (.node (.tip 1471) (.tip 1472) (.tip 1471) (.tip 1471)) (.tip 1497) (.tip 1506))) (.node (.node (.node (.tip 1509) (.tip 1542) (.tip 1509) (.tip 1509)) (.node (.tip 1547) (.tip 1548) (.tip 1547) (.tip 1547)) (.tip 1551) (.tip 1564)) (.node (.node (.tip 1574) (.tip 1577) (.tip 1574) (.tip 1574)) (.node (.tip 1588) (.tip 1601) (.tip 1588) (.tip 1588)) (.tip 1611) (.tip 1624)) (.node (.node (.tip 1630) (.tip 1631) (.tip 1630) (.tip 1630)) (.node (.tip 1669) (.tip 1676) (.tip 1669) (.tip 1669)) (.tip 1677) (.tip 1678)) (.node (.node (.tip 1686) (.tip 1694) (.tip 1686) (.tip 1686)) (.node (.tip 1707) (.tip 1708) (.tip 1707) (.tip 1707)) (.tip 1709) (.tip 1711))) (.node (.node (.node (.tip 1713) (.tip 1714) (.tip 1713) (.tip 1713)) (.node (.tip 1715) (.tip 1716) (.tip 1715) (.tip 1715)) (.tip 1718) (.tip 1720)) (.node (.node (.tip 1722) (.tip 1724) (.tip 1722) (.tip 1722)) (.node (.tip 1726) (.tip 1728) (.tip 1726) (.tip 1726)) (.tip 1730) (.tip 1751)) (.node (.node (.tip 1752) (.tip 1754) (.tip 1752) (.tip 1752)) (.node (.tip 1755) (.tip 1759) (.tip 1755) (.tip 1755)) (.tip 1762) (.tip 1765)) (.node (.node (.tip 1766) (.tip 1768) (.tip 1766) (.tip 1766)) (.node (.tip 1771) (.tip 1779) (.tip 1771) (.tip 1771)) (.tip 1783) (.tip 1784))) (.node (.node (.node (.tip 1785) (.tip 1790) (.tip 1785) (.tip 1785)) (.node (.tip 1828) (.tip 1829) (.tip 1828) (.tip 1828)) (.tip 1830) (.tip 1832)) (.node (.node (.tip 1833) (.tip 1852) (.tip 1833) (.tip 1833)) (.node (.tip 1853) (.tip 1856) (.tip 1853) (.tip 1853)) (.tip 1857) (.tip 1858)) (.node (.node (.tip 1859) (.tip 1861) (.tip 1859) (.tip 1859)) (.node (.tip 1862) (.tip 1868) (.tip 1862) (.tip 1862)) (.tip 1873) (.tip 1885)) (.node (.node (.tip 1886) (.tip 1887) (.tip 1886) (.tip 1886)) (.node (.tip 1889) (.tip 1895) (.tip 1889) (.tip 1889)) (.tip 1896) (.tip 1901)))) (.node (.node (.node (.node (.tip 1906) (.tip 1907) (.tip 1906) (.tip 1906)) (.node (.tip 1932) (.tip 1936) (.tip 1932) (.tip 1932)) (.tip 1948) (.tip 1954)) (.node (.node (.tip 1966) (.tip 1971) (.tip 1966) (.tip 1966)) (.node (.tip 1974) (.tip 1975) (.tip 1974) (.tip 1974)) (.tip 2005) (.tip 2015)) (.node (.node (.tip 2016) (.tip 2017) (.tip 2016) (.tip 2016)) (.node (.tip 2019) (.tip 2021) (.tip 2019) (.tip 2019)) (.tip 2039) (.tip 2040)) (.node (.node (.tip 2042) (.tip 2043) (.tip 2042) (.tip 2042)) (.node (.tip 2044) (.tip 2045) (.tip 2044) (.tip 2044)) (.tip 2046) (.tip 2058))) (.node (.node (.node (.tip 2060) (.tip 2065) (.tip 2060) (.tip 2060)) (.node (.tip 2067) (.tip 2068) (.tip 2067) (.tip 2067)) (.tip 2069) (.tip 2070)) (.node (.node (.tip 2071) (.tip 2072) (.tip 2071) (.tip 2071)) (.node (.tip 2073) (.tip 2074) (.tip 2073) (.tip 2073)) (.tip 2075) (.tip 2106)) (.node (.node (.tip 2109) (.tip 2110) (.tip 2109) (.tip 2109)) (.node (.tip 2111) (.tip 2133) (.tip 2111) (.tip 2111)) (.tip 2170) (.tip 2177)) (.node (.node (.tip 2178) (.tip 2182) (.tip 2178) (.tip 2178)) (.node (.tip 2183) (.tip 2247) (.tip 2183) (.tip 2183)) (.tip 2248) (.tip 2254))) (.node (.node (.node (.tip 2255) (.tip 2259) (.tip 2255) (.tip 2255)) (.node (.tip 2260) (.tip 2278) (.tip 2260) (.tip 2260)) (.tip 2280) (.tip 2306)) (.node (.node (.tip 2307) (.tip 2308) (.tip 2307) (.tip 2307)) (.node (.tip 2309) (.tip 2310) (.tip 2309) (.tip 2309)) (.tip 2311) (.tip 2314)) (.node (.node (.tip 2316) (.tip 2348) (.tip 2316) (.tip 2316)) (.node (.tip 2349) (.tip 2350) (.tip 2349) (.tip 2349)) (.tip 2351) (.tip 2352)) (.node (.node (.tip 2353) (.tip 2384) (.tip 2353) (.tip 2353)) (.node (.tip 2385) (.tip 2387) (.tip 2385) (.tip 2385)) (.tip 2388) (.tip 2389))) (.node (.node (.node (.tip 2390) (.tip 2392) (.tip 2390) (.tip 2390)) (.node (.tip 2393) (.tip 2394) (.tip 2393) (.tip 2393)) (.tip 2395) (.tip 2404)) (.node (.node (.tip 2406) (.tip 2441) (.tip 2406) (.tip 2406)) (.node (.tip 2460) (.tip 2462) (.tip 2460) (.tip 2460)) (.tip 2494) (.tip 2511)) (.node (.node (.tip 2513) (.tip 2515) (.tip 2513) (.tip 2513)) (.node (.tip 2517) (.tip 2520) (.tip 2517) (.tip 2517)) (.tip 2525) (.tip 2527)) (.node (.node (.tip 2529) (.tip 2531) (.tip 2529) (.tip 2529)) (.tip 2533) (.tip 2537) (.tip 2539)))))

def s0 : Store4 := build4 bankFn idxTree

set_option maxRecDepth 65536 in
theorem idx_ok : allLt 2645 idxTree = true := by decide +kernel

set_option maxRecDepth 65536 in
def p0 : Prog := (q (q (q (q (pg 4 0x4ea19ac33502750e0e1c181c28707074411d43818702050a1c0c15100750dfe1bf814286ff0b4401d432386460642190c32103210c7e18f8030863b0c74018431b863600c218cc31903210c5e18b819086b30d64125437d86b2032a1bdc37b04750dee08a81c286f30de411d4379852a070a1bbc37704750dde04a81c286eb0dd401d4375842a050a1b9c37300750dce00a814286e30dc401d437183da050a1b7c2fb03750db607d81ba86d709ec0dd436980f606ea1b3c15b03750d9616d813a86c7036c09d436184b604ea1afc05b02750d7615d823a86b702ec01d435980a600c21abc13303210d56085820086a70a2c0004351811600021a7c20b00010d3600581c28697078c0e1434982c6070a1a3c2e303850d1607181428687098c0a1434180c6050a19fc18300610cf60f88200867705c4000433985e2000219bc0f100010cd61388000866703440c8433184a20642197c05103210cb60d88190865704c4018432985620642193c0b103210c961188190864703a4000432184d2000218fc16104010c76170820086370384100431984c2000218bc06100010c56120820086270104100431183420802187c12104010c36150820086170284000430984420802183c02104010c160c082008607040410043018502000217fc0810001) (pg 4 0xffe0ca80d487fb0dec17243fb86e60fee08682ac87f3083c13b43f7851a0ab21fac03507eb027404c43f3846a019a1f8c37305590fbe1f7830487df04bc15743ed841e01ba1f5c3eb01ed0fae04780d687d300d404e43e787ce044a1f3c3e7043d0f9e087811687cb00bc0ab43e387c6044a1f1c3e304ed0f8e107829687c30f840b543e187c2095a1f0c20f002d0d361a4834d869a0f861f0816c87c30f841ae43e187c2007a1f0c20f032d0f7e11a805c87bb023c07b43db87b6071a1edc19503cd0f6615a817487af00d411e43d5833608ea1e9c11b04750f4614d823a879f026c11d43cd843608ea1e5c01b04750f260f9823a878f05cc11d43c585e608ea1e1c27300750f06039803a877f074c01d43bd85a608ea1ddc0d304750ee6129803a876f0acc01d43b5816600ea1d9c23300750ec6019803a875f064c01d435586aa06ea1a9c35302750d461a8813a869f0d3c09d43ad8586070a1d5c0c303850ea612181c2874f010c0e143a58346070a1d1c12303850e861518142873f028c0a1439d8446050a1cdc28303850e6604181c2872f080c0e143958006050a1c9c1f902850e460bc8142871f0be40a1438d85b2050a1c5c0d902850e2612c8142870f01640a143858372050a19ec33d03750cee19d813a86730ce409d4337866e)) (q (pg 4 0xb74081437786ee0d321fbc37307ed109e1bb842686e30dc4136435986fe04421aac35506b111861aa824a862f0c5c044445f8702092222ec37702d9116e1bd826488b30ddc176445786ee03b222ac3810191114e1ba81c488a30dd40a2444f86ea01921a8c3510155113618b8208869f0d3c0c5444b86fe0a42224c3790299111e1c18148888b0de4166444386f2073218cc3190151110618c822886430c840b4435386a6004a21fc35303d50df61aa837c887b0e0421ec43d022110f619680c8887704d415e4329832a0ca600e8328868b07741a24439870610e621c81c8887310e40674439825e10e61bd843980ee039221bc195007910d621981c68867065409e43f987f2007a218c13706b910be0578216885b08dc1ae442b826a0372214c2b5000d0df61b5837c884f0f340b6442188420ca2211c10f084510960848425870610960e08068860b063c1824423851e0c12210c1350439107e20f835c883f02bc15b441d883a0d1220ec13501f9106e057841b845e0c1220cc07d0689105e017804e882b09f41a24413870601a2208c0af049d0cf619e81cc867b0cf41ae433d867a03da207c1a9081b0e0c0e4440b825e033a204c37b01c9101e09a81f4880b02d40634403826a01d2200c22706b50cf60478036863b0c7419ec33d0431) (pg 4 0xcfe14f833f867e0ae219fc33f06a50cfe19f836d86da0c72212c383084b10942164425884a10c2212c42508451096205842489430e0c250c4a10859128625084308943102c250c4a10819128621284a18282108a24ec411093b1274206449f834a102224ec141093b070420d4439834a10e60d484388933126409c43c9808a0f26126835287ab0f541e4c3c9093b0e9c24ec3a30655124e0e084938282124a24dc04d08d512661f681ae892f07941ccc39904bd125600c80de892700fc249c07109270afc249c2df08450dc6146837089230aa42064359872e037a1cac39506b1123e2478446891f0c34209448d86720a621bec37d03950d4e1d6845886ab00b422b431f8052104a1b5c36b063d0fde1c783f6863f0c7c1aa4461863e11821bec31f06f90c8e1918352887f0c8c21f4305805e0c121b3c10f06cd122e05a811c891302d402a4487846a02f2242c12f01dd120e09781ce890302bc1774463826a118a23fc13504a911f609a819c86b70ad41ad447b856a03d223cc2b503a911de15a82d488cb00d42324475806a049a239c035010d11c601a8274869b06541a6446f832a059a236c19502f90d9e0db836688d7015c1b3435d816e0d72195c2cf06550d6e053835a88d30a9c1ad4467804e03ca232c1870365118e0ae8102869b))) (q (q (pg 4 0xd2c1a34315862a0c4a18dc31b06450d1e1a383d487cf0f341f3431386220c4a251c37909450ed61da84b488bf0e3422f4455871a11521cac3b7072912660bb8442891f102c247c48f07dd0c4e18984998932124225cc289082512de0b2836c88930a1422443b1871e0ec225ac2c1025512ce1da81aa87b70f0c1edc3db06e10f6e1ed83f689630fa412344af871e037a1f3c3e708b90e461bf8391872212be1cf841886a70f441a944ad866e12b619c823889430de425044ab866e12ae19d84ab895604fa255c21101f112a61c584a983f6113a21ac43504f10c26184819886db0db4221436d86da0bda20dc1290835129e1428442894b0eb4252c0c508b911161cd813e87d70fac22d4449874a11261de844887f30fe422243f987f2115a211c00908a90da61b4845686d30da422e43fb87f60b5a1fdc3fb03ad0fee1fd842287f7104424743f187660fc2212c3b50895116622c840e88b306a424c4323860e0c8e164832386460fba1eac09f07ab0dec1eac3d508b3049422cc45906b91166066845886a703141a944a1877a12862508424894304a425043b187620fea251c3bb083d0cfe1d6833f83520cfe1e8833f818a0cfa218c1db08a50c7612e831d866e09e21b6c3e507f90c8e187813886af0d5c191433f893a0cfe0a7833f84de) (pg 4 0xf7609283dd87ba116a1eec3dd01ad0f761f283dd87ba0d2e1a58442865b0cb41904441874a1102242c4850635108e1c48422863f0c7c06f431f863e09fa18fc31f08190f3e1e783c5878a0caa1a4c3cd06930d241b4c1d706d30da4204436986d20ff21b4c0a506d30a941b4c20506d30da42354369805a0da614f8368881b0cdc206c33b081b103413f440d87de037a246c33509190fbe08683ef871e09e21f0c04907c10c1e183849e860f06a4183c40b00ed0f861f0849e87c306941f0440b88160c1e18383ee860f0c1c2064307860e111a18ac049062b0eb418ac3d1062b0c54186c30d02d50c361868096861b102c186c485061b0c34207449b870e10c21b4c3690937126c22b44b9838212e2210c19f08411106042844187760db2211c2c108450cce1c6845286170c2c199c3330881123e251829e875f08ac1d7437d83de0df60b7837c87d70fac24743eb810a0faa237c19f08df11bc1a6c0bf069b0ce41a6c33b069b0d8c1a6c365069b0d34194434d835a0d321eac34f09650c8e1c6844e8627024c1a8431f88660c7e0e383b0891f0e94247c08508850c261848078861310cc17a44a587a21292186c30f061b0c3409c431986660c62241c0290907102c241c48306130c24247430986120c7a1a3c38b08390ebe1d7812a8697)) (q (pg 4 0x127618a849d893a129224ec40b023d120e15f8482860701c4181c2bf06050f2603883c886fb01c41bec2bf06f90f7615f83dc879f0afc1e7434980e20d22205c07108170afc205433f857e0cfe038833e894301c4250c2bf09410c160388305857e0c1220dc2bf083701c420dc41b09390de61bc833c890701c4241c4830779120e1d28483850a120e24181f6860f113404c449b804a126a181c1a5060706a4181c303060d0c0e181843886070c0c24f430386060c46188830f861e120624081d68903120412b4481890201da240c3e5090312041fd448189020f82240c481085f10bc1f6c3ed078f0f1c24243c7878e0f4e1e983a9875203aa1d4c3a901710ea61d4836f86de1186230832a88c3062423043b7801a01fa1c7c091071f0e3c1dbc365076f04341dbc3b709550ede00683b788560ede08383b7850e0ede1db835786e60d5e1bf8357821a0d5e1e0835784220d5e1ab829286af0d5c23443c9879a0f261d683c987920d561aa836686ab01341aa43db820a0f6e09283db87b607fa253c3cd09450ef61d283bd877a129a1e8c3d106970314175445b85d21132224c00d07310df61de837d874a0df6142837d80520df6241837d83ee0df61be8448865b0e7c196c3e9065b0f5c196c32d01310cb619681d8884f08b4213c245084d) (pg 4 0xe2423ac39f08eb0d8c23ac35f08eb0cec23ac33908eb0bfc23ac33508eb11d41fac3e907eb0fd423843f587ea0a621fac3f500090e061c081be87030e241c0c38106890fd61c483f586720fd619a83f587ea108a1fac00907eb0fd40aa44b7889212de1d284b7810a12da208c41103ad1046208849389260b5a249c33909270cd4249c49305310eee1fb835888270d441da44ad870e12b221ac28d086b10d41fb449389260462249c3890927124c11f449383c2124e2498412889311241ddc3bb00fd0eee1dd8497892e05fa21ec43d062d105e20b830586720c1619a8305860a1232182c30502310c161c4830583c20c16182823e860b0c1420944b985be12e21e5c2df0795127616f849c862b0b7c18a448385be120a181c2df0605109e16f842686930b7c1a4433f85be0cfa182c2df060b0704182c141060911c6238832c884f109c1e44427875a109a25cc03f09710f2e01f83ca893b00fc24e4483807e120a181c03f06050f7601f83dc879f00fc1e7433f807e0cfa182c03f06090c5601f8315818a0c521bcc08506f1102e1ba8468862b06a418ac3150817102c1b5c11f06d705bc1b5c09706d70dac1a9436b86d60f4225cc411097312e420d43cb87960df21e5c3cb09410d1e1ba8347873e0d1a1bbc3cd06ed1276062849d8352)))) (q (q (q (pg 4 0x12aa1c8c3df07210e161c28378870b02b41c2c441070b0e140df4385870a0c0e181805e86070c0c1a1c34303bd0d0e1a08343868611ee1c1847b88f60d6223dc21308f70e4c23dc3b308f70dcc23dc33b08f70cdc23dc2ff08f70cd423dc47b04f111ee23d831c88f711ec0de447b87be11ee23d83e987d20f5e1eb83a3801e0e8e1d181d887470e8c1c7c38f04fd0e3e1c783c187820cbe1978320865f0cbc1ad43a388820e8e1d181be874711241d1c3a3082d0e8e0bd83a387460db21d1c3a307f90e8e1d183a7874e0f961f281d687cb0f941e7c3cf0945105e1bd84178892105e20b841188220dc61b8835c86e30dc4204437182a60dc61e68371820a0dc61b881fe86f30e0c1bcc39306f30ecc1bcc37b06f311241bcc39b06f30de409f4379872e0de61bc80de86f310d41bcc37903fd0de61bc83db87b6017a1edc3db07d70fac19fc33f084f109c0ef4427871e109e213827e884f0f34213c42707b9109e20f8427884e10b2213c205084f0a7c213437988920de61c2837986f20c7a1bcc379037d0de61e68379874a0de221ac33b086b0cdc21a43db834a0f6e1ed81de896f12dc11f44b7896e05fa25bc4b707130b141c4c39307130e241db438984260e261c481be87130e241c0c39307030e040df438186e60e061cf83808713) (pg 4 0x122624482aa89130e7c244c37f09130e4c244c37509130cec244c33909130cd4244c4890917122c193c32701310c9e193844c864f0c9c192c32506630ba4198c331090f121c0ec4487890e11a2243c48708cf01b4233c06b08cf024c2334437886610de21b83ff87fe0c2e1b9830b861603fa185c33b06170ce4185c33706170e1c185c30b00710c2e18584ac86170c2c03c430b804a0c2a1d5c3ab07590eae1d584ae896312c40df44b186e612c625880fe896307ec258443d887a11521ecc2c107b30dcc1ecc3d901fd0f6618083d988f20f661ec847788ee0c6618c845e86330c64212430986760c2619b83098612112a258c373096312c407f44b1871612c619c84b1866a12c62588298896312c4227437386e60e621b9c1e506e50eb61d583ad875a0ede1db80de876f10d40ff437386e60e621b9c37302fd0dce1b983b686e70dcc25b437382ca0dce1b9835886e70dcc1c2c38506f70e0c1bdc39306f70ecc1bdc37b08831124220c44107230e440df43918722107e20f827e883f10d420fc41f03fd107e1e6841f883e0d221b9c38506e70e4c1b9c37307bf11041efc3df037d0f7e05683df873e0f7e19d83df866e0f7e1ef844487bf0dfc1efc3df08310f7e1ef827887230e4c1c8c373072304341c8c39108890e4604883918722)) (q (pg 4 0x7f4189c20706270b1c189c31307690c4e18984b286270c4c218431386260c8a189c14b06270c4c234431380d60c4a203c2c1080f0dcc203c40701fd101e1c68407880e0e62203c393080f0dfc203c375080f101c20ec41d072910760ac841c85ff0ecc17fc2ff07310bfe1c982ff86e60bfe17f80fe85ff0bfc201c2cb0807100c2414403871a100e160840388060d7a201c4070807100c23fc47f068f0d1c21e435f86be0e621afc00d06bf0dcc1afc35f01fd0d7e0ed835f86be0f5617f83d585fa0f5610383d4868f0dcc1a3c34701fd0d1e1a38398868f0e4c1a3c37f068d120e165848389060e62241c39309070dcc241c48301fd120e0ed848382ca120e24183f089070794241c48302fd120e19d84838672120e17f8483866a120e241823e8907120c1c5c38b037d0e2e1c5839f873e11f623e834e88fb10ec23ec47d08b711fc22dc45b03b1116e22d8098869f0d3c1cc434f873e0d3e1b9834f869e03fa1a7c38b069f0b2c1a7c37f069f0e4c1a7c375069f0d3c20a4307860e0e62183c39f060f0dcc183c30701fd0c1e1c5830786720c1e17f8307866a0c1e0da8307853a0c1a1a7c373069f0d3c07f434f87160d3e163834f869e10c21a7c1db069f0d3c1cc434f801a0d3e17f834f86be0d3e17e834f869e12261d98489840e) (pg 4 0x8921a8c08d06a10ebe08283af840e0ebe1b983af875e03fa1d7c1db075f0ecc1d7c3af02550ebe01583af828e0ebe10683af875e0e621d7c393075f0d941d7c361075f0ebc184c18506130c2413f4309861207fa184c30903190c2618483e6861307a418443c3840e0f0e1b983c3878603fa1e1c1db07870ecc1e1c3c302550f0e01583c387860e621e1c1e507870f0c0bf43c385fe0f0e1e1815e87870b1c1e1c4a907870f0c0df43c3874a0f0e0a383c383fa0f0e1c983c382ca0f0e1e183f0878708341e1c44907870d941e1c36107870c041e1c1530787024c1e1c3c304fd0f0e1e1835087870f0c1f1c06b07c70f8c0c643e387c611421f1c3e306110f8e0bd83e383d20f8e1f18442880f081c203c373080f101c07f440783b6101e1d98407880e04aa203c4070965101e2038398880f0794203c40702fd101e17f8407880e057a203c2c7080f12a4203c407037d101e1d28407871a101e203823e880f0594203c37f080f0dd4203c449080f101c2184407880e113a203c17b080f052c203c4070885101e2038468880f101c0bb440780d6101e25c81de871b0bfc1c6c38d02bd0e361b9838d871a03fa1c6c1db071b0e341cc438d87260e361c683f0871b0dfc1c6c3b3071b0dd41c6c361071b0c041c6c38d080f0b04203c4070627))) (q (q (pg 4 0x3fa1bac37506cb0d941dcc3b9077f012c1dfc3bf08e711cc200447388e61192239c473087d129e1c684a7894e08fa253c383094f0bfc253c4a702bd129e2538398894f0e4c253c3b3094f0dcc253c4a701fd129e0ed84a782ca129e00684a7894e01fa253c1e5094f129c0bf44a78892129e16384a78952129e25381be894f0e94253c4a706ed129e0bd84a7894e110a253c4a702ed129e1cb84a7894e037a253c435094f0ec4253c4a703fd129e253827e86ef0ddc1e1437781820dde1bb839886ef0dcc1bbc37701fd0dde0ed8377858e0dde0d38377871a0dde1bb823e86ef0e4c1bbc37707e10dde106837788920dde1bb844e86ef0ddc2284377870e0dde082837786ee0d8a1bbc18506ef0ddc0ff4377872e0dde1bb80de86ef0ec41bbc37704fd0d8e1d9836386e60d8e1b180fe86c7076c1b1c36300bd0d8e1d58363820a0d8e1b183f786c20fde1fb81de87ef0fdc11243f787ee11621fbc3f709290f0e16383c3834e0f0e10383c383fa0f0e17f83c38786057a1e1c37307870f0c07f43c383b60f0e1e1839887870e4c1e1c3c307e10f0e1bf83c387660f0e1b183c386c20f0e18083c3878612ca1e1c3c302550f0e1e1840687870e1c1e1c3c300bd0f0e1d583c387860ebe1d7840a875f052c1d7c3af08a10ebe1d7835186a2) (pg 4 0x3fa1d2c1db074b07941d2c3a502fd0e9601183a5874a12c224ec49d06b112761b9849d893a03fa24ec1db093b0ecc24ec49d073112761c9849d886a127624e81fe88930e34224c449047d112617f84498892057a224c3b308930dcc224c44901fd11260ed844982ca11262548449889206fa224c44907e30fc402f43f187e20eee1dd81fe889311241cc444986e6112622480fe8893076c224c1e5089311240bf4449874a11262248387870e12e624d84b98972113a25cc4b903bd12e60bd84b9897212621f8c3f107310fc61b983f187e203fa1f8c1db07e307941f8c3f102fd0fc617f83f187e2057a1f8c4a907e30fc40df43f1874a0fc624e8358893b0dcc24ec49d01fd12760ed849d893a0e6224ec393093b12741f8449d841a12761c6849d893a08fa24ec49d085710ac0ef442b876610ae1d5842b8856129a215c43b08570cd4215c42b06730bfc19cc33902bd0ce60b2833983ca0ce619c817e8673112419cc33b06730ce41d8c0bf07630ec41cec39d04fd0e761e6839d873a0fe21cec12d073b0dfc1cec3a1073b0e74210439d873a118a1d0c3a107310e861c983a186760e8619b83a1802201e219ac33507310cd61c9833586760cd619a83a185d20e861d081d886ff0dfc1cc437f801a0dfe1bf837587660dd61b9837586ea)) (q (pg 4 0x5fa1c9c39306770cec19bc337072f0e5c21ac43501bd10d621a83a1874212ae25581fe895712ac1e6c3cd04fd0f361e683cb87960c5618a815e862b0c54247c48f03bd123e2478278891f0834247c48f07570eac0ff43ab875609fa1d5c3cd07570ecc1d5c37307570eac07f43ab83b60eae24d83ab8756017a1d5c3ab06ff0dfc17f437f86fe0b9a1bfc43b06ff0cd41bfc37f04cd0dfe202837f86fe071a1bfc37f07310dfe0f2837f86fe11721bfc37f08ad0dfe082837f825a0dfe1bf845286ff0dfc1a0c34108dd12ae255813e895712ac17f44ab8956071a255c433095712ac1cc44ab872612ae08684aa88f3126c23cc47905fd11e623c826688f3101423cc47901cd11e623c842988520f661b983d987b203fa1ecc1db07b30f641cc43d987260f6616083d987b20ed21ecc3d908bd0f661ec833287b309ac1ec449b89360d6224dc49b05fd126e24d82668937101424dc3730937126c07f449b893611b623680e688db10a4236c46d038d11b6236836188660d860ed836186c20e621b0c39306c30d84180c33b06030cdc180c30107df0fbc21b43ef87de104a17fc2ff07310bfe1c982ff85fe0e361c6815e871b0e341d2c3a508910e961d28046874b0e9424ec49d096312c402f44b1886e0d621d2c3a507310e961b983a5874a) (q (pg 2 0xfcc13343f387e610ee21d8405880a0cd619a847988f20e0e1c184a9895206fa254c4a9060d0e0e1c1813e870711e41c1c383047d0e0e1c183b38766126e1b9849b893603fa24dc1db0937126c219c43300bd10ce21982fe886710cc0e3443388660e4e1c98398872700341c9c39300fd0e4e0f283938726) (pg 1 0x39b06e70dcc1f9c3f301fd0fce0ed83f387e604fa1f9c3f305fd0fce1f982e687e7))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem bank_eval_ok : (runProg 5 (evenMask 5) (s0, get4 s0 0) p0).2 = 6901852070458420811309532169921950995452389798253295279412111193669632 := by decide +kernel

end ZH5BoolLeaf

open ReplayFast ZH5BoolLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  have hb : Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.zh5BankH2 = bankFn := Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.zh5BankH2
  have hs0 : Good4 f s0 := by
    unfold s0
    rw [← hb]
    exact good4_build4 hf idxTree idx_ok
  have res : Sat f 6901852070458420811309532169921950995452389798253295279412111193669632 := finish_target 5 5 hs0 p0 bank_eval_ok
  obtain ⟨k, hk, hok⟩ := res
  have hlo : k < 233 := by
    by_contra! hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 6901852070458420811309532169921950995452389798253295279412111193669632 < 2^233 by decide +kernel) (Nat.pow_le_pow_right (by decide) hge))] at hk
    contradiction
  have hc := (show ∀ z : Fin 233, (6901852070458420811309532169921950995452389798253295279412111193669632 : Nat).testBit z.val = true → z.val = 35 ∨ z.val = 62 ∨ z.val = 73 ∨ z.val = 80 ∨ z.val = 117 ∨ z.val = 121 ∨ z.val = 169 ∨ z.val = 176 ∨ z.val = 185 ∨ z.val = 208 ∨ z.val = 216 ∨ z.val = 232 by decide +kernel) ⟨k, hlo⟩ hk
  dsimp only at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · rw [h0] at hok; exact Bool.noConfusion (j11.symm.trans hok)
  · rw [h1] at hok; exact Bool.noConfusion (j9.symm.trans hok)
  · rw [h2] at hok; exact Bool.noConfusion (j10.symm.trans hok)
  · rw [h3] at hok; exact Bool.noConfusion (j6.symm.trans hok)
  · rw [h4] at hok; exact Bool.noConfusion (j8.symm.trans hok)
  · rw [h5] at hok; exact Bool.noConfusion (j7.symm.trans hok)
  · rw [h6] at hok; exact Bool.noConfusion (j0.symm.trans hok)
  · rw [h7] at hok; exact Bool.noConfusion (j4.symm.trans hok)
  · rw [h8] at hok; exact Bool.noConfusion (j5.symm.trans hok)
  · rw [h9] at hok; exact Bool.noConfusion (j2.symm.trans hok)
  · rw [h10] at hok; exact Bool.noConfusion (j3.symm.trans hok)
  · rw [h11] at hok; exact Bool.noConfusion (j1.symm.trans hok)
