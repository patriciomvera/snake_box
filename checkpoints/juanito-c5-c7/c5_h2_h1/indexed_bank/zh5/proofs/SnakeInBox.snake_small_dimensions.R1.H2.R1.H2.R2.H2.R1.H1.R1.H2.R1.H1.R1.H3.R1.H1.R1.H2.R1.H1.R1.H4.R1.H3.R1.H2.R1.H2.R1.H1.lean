import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
    let pg : List Nat := (if page<82 then (if page<41 then (if page<20 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then [0x3,0x83,0x801804,0xc01804,0x1401804,0x2401804,0x4401804,0xc02004,0x1402004,0x2402004,0x4402004,0x40c4308c1302c0701404,0x8821884,0x8c21884,0x9421884,0xa421884] else [0xc421884,0x8c22084,0x9422084,0xa422084,0xc422084,0x60cc328c9322c8721484,0x21806,0x380a01804,0x580a01804,0x980a01804,0x1180a01804,0x580e01804,0x980e01804,0x1180e01804,0x981601804,0x1181601804]) else (if page<3 then [0x1182601804,0x105114250540d02406,0x2388a21884,0x2588a21884,0x2988a21884,0x3188a21884,0x2588e21884,0x2988e21884,0x3188e21884,0x2989621884,0x3189621884,0x318a621884,0x185314a52548d22486,0x22008,0x400a02004,0x600a02004] else (if page<4 then [0xa00a02004,0x1200a02004,0x601002004,0xa01002004,0x1201002004,0xa01802004,0x1201802004,0x1202802004,0x10711c2705c0f02408,0x2408a22084,0x2608a22084,0x2a08a22084,0x3208a22084,0x2609022084,0x2a09022084,0x3209022084] else [0x2a09822084,0x3209822084,0x320a822084,0x18731ca725c8f22488,0x2280a,0x681202808,0xa81202808,0x1281202808,0xa81a02808,0x1281a02808,0x1282a02808,0x681202806,0xa81202806,0x1281202806,0xa81a02806,0x1281a02806]))) else (if page<7 then (if page<6 then [0x1282a02806,0xa81a0480a,0x1281a0480a,0x1282a0480a,0x1282a0680a,0x1090a4190440a01c05,0x109124190440a01c05,0x109124290440a01c05,0x109124290640a01c05,0x109124290641102807,0x109124290641102805,0x2689222888,0x2a89222888,0x3289222888,0x2a89a22888,0x3289a22888] else [0x328aa22888,0x2689222886,0x2a89222886,0x3289222886,0x2a89a22886,0x3289a22886,0x328aa22886,0x2a89a2488a,0x3289a2488a,0x328aa2488a,0x328aa2688a,0x189324992448a21c85,0x2300c,0x700e03004,0x701003004,0xb01c03004]) else (if page<8 then [0x1301c03004,0x2708e23084,0x2709023084,0x2b09c23084,0x3309c23084,0x2380e,0x781203806,0xb81203806,0x1381203806,0xb81e0480e,0x1381e0480e,0x1382e0480e,0xb81e03806,0x1381e03806,0x1382e03806,0x1382e0780e] else (if page<9 then [0x10d0b41d0440e02c05,0x10d1341d0440e02c05,0x10d1342d0440e02c05,0x10d1342d074110380b,0x10d1342d0740e02c05,0x2789223886,0x2b89223886,0x3389223886,0x2b89e2488e,0x3389e2488e,0x338ae2488e,0x2b89e23886,0x3389e23886,0x338ae23886,0x338ae2788e,0x18d2b49d2448e22c85] else [0x18d3349d2448e22c85,0x18d334ad2448e22c85,0x18d334ad274912388b,0x18d334ad2748e22c85,0x24010,0x801204008,0xc01204008,0x1401204008,0xc02004810,0x1402004810,0x1403004810,0xc02004008,0x1402004008,0x1403004008,0x1403008010,0x10f0bc1f0441002c07])))) else (if page<15 then (if page<12 then (if page<11 then [0x10f13c1f0441002c07,0x10f13c2f0441002c07,0x10f13c2f07c110400b,0x10f13c2f07c1002c07,0x2809224088,0x2c09224088,0x3409224088,0x2c0a024890,0x340a024890,0x340b024890,0x2c0a024088,0x340a024088,0x340b024088,0x340b028090,0x18f2bc9f2449022c87,0x18f33c9f2449022c87] else [0x18f33caf2449022c87,0x18f33caf27c912408b,0x18f33caf27c9022c87,0x24812,0x48100380a,0xc8120400e,0x148120400e,0xc8120400a,0x148120400a,0x1483204810,0xc8120380a,0x148120380a,0x1110c4210480f03409,0x111144210480f03409,0x111144310841203c0d,0x111144310841203c09]) else (if page<13 then [0x111144310841203409,0x248902388a,0x2c8922408e,0x348922408e,0x348922408a,0x2c8922388a,0x348922388a,0x348b22488a,0x1912c4a12488f23489,0x191344a12488f23489,0x191344b12849223c8d,0x191344b12849223c89,0x191344b12849223489,0x25014,0x701605004,0x701805004] else (if page<14 then [0xd01c05004,0x1501c05004,0x2709625084,0x2709825084,0x2d09c25084,0x3509c25084,0x25816,0x781a05806,0xd81e06816,0x1581e06816,0xd81a05806,0x1581a05806,0x1583606816,0xd81e05806,0x1581e05806,0x1583607816] else [0x1583605806,0x1150d41d0641604c05,0x1151541d0641604c05,0x115154350741905813,0x115154350641604c05,0x115154350741604c05,0x2789a25886,0x2d89e26896,0x3589e26896,0x2d89a25886,0x3589a25886,0x358b626896,0x2d89e25886,0x3589e25886,0x358b627896,0x358b625886]))) else (if page<17 then (if page<16 then [0x1952d49d2649624c85,0x1953549d2649624c85,0x195354b52749925893,0x195354b52649624c85,0x195354b52749624c85,0x26018,0x801a06008,0xe02006818,0x1602006818,0xe01a06008,0x1601a06008,0x1603806818,0xe02006008,0x1602006008,0x1603808018,0x1603806008] else [0x1170dc1f0641804c07,0x11715c1f0641804c07,0x11715c3707c1906013,0x11715c370641804c07,0x11715c3707c1804c07,0x2809a26088,0x2e0a026898,0x360a026898,0x2e09a26088,0x3609a26088,0x360b826898,0x2e0a026088,0x360a026088,0x360b828098,0x360b826088,0x1972dc9f2649824c87]) else (if page<18 then [0x19735c9f2649824c87,0x19735cb727c9926093,0x19735cb72649824c87,0x19735cb727c9824c87,0x2681a,0x68180580a,0xe81a06016,0x1681a06016,0x1681a0600a,0x1683a06818,0xe81a0580a,0x1681a0580a,0x1683a0680a,0x1190e4210681705409,0x119164210681705409,0x119164390841a05c15] else (if page<19 then [0x119164390841a05c09,0x119164390841a05409,0x268982588a,0x2e89a26096,0x3689a26096,0x3689a2608a,0x2e89a2588a,0x3689a2588a,0x1992e4a12689725489,0x199364a12689725489,0x199364b92849a25c95,0x199364b92849a25c89,0x199364b92849a25489,0x1b,0x9b,0x200781c] else [0x1e07014,0x1e0700c,0x3c0781c,0x5c0781c,0x2007014,0x200700c,0x3c0801c,0x5c0801c,0x3c07014,0x5c07014,0x3c0700c,0x5c0700c,0x5c0f01c,0x46c5b0ec1f0741c04c0b,0xa02789c,0x9e27094]))))) else (if page<30 then (if page<25 then (if page<22 then (if page<21 then [0x9e2708c,0xbc2789c,0xdc2789c,0xa027094,0xa02708c,0xbc2809c,0xdc2809c,0xbc27094,0xdc27094,0xbc2708c,0xdc2708c,0xdc2f09c,0x66cdb2ec9f2749c24c8b,0x2781e,0x781c0580e,0xf81e07016] else [0x1781e07016,0xf81e0700e,0x1781e0700e,0x1783e0781c,0x11d1743d0841e0540d,0x2789c2588e,0x2f89e27096,0x3789e27096,0x2f89e2708e,0x3789e2708e,0x378be2789c,0x19d374bd2849e2548d,0x28020,0x801c06010,0x1002007018,0x1802007018]) else (if page<23 then [0x1002007010,0x1802007010,0x180400801c,0x11f17c3f0842005c0f,0x2809c26090,0x300a027098,0x380a027098,0x300a027090,0x380a027090,0x380c02809c,0x19f37cbf284a025c8f,0x28822,0x1884208820,0x188420881e,0x188420881a,0x1884208812] else (if page<24 then [0x388c2288a0,0x388c22889e,0x388c22889a,0x388c228892,0x29024,0x1902609004,0x1902809004,0x1902c09004,0x1903409004,0x390a629084,0x390a829084,0x390ac29084,0x390b429084,0x29826,0xd82e0a826,0xb82a09806] else [0x1982e0a826,0xd82a09806,0x198360a826,0x1982a09806,0xd82e09806,0x198360b826,0x1982e09806,0x1983609806,0x1250d42d0a42608c05,0x125194350b42909823,0x1251942d0a42608c05,0x125194350a42608c05,0x125194350b42608c05,0x2d8ae2a8a6,0x2b8aa29886,0x398ae2a8a6]))) else (if page<27 then (if page<26 then [0x2d8aa29886,0x398b62a8a6,0x398aa29886,0x2d8ae29886,0x398b62b8a6,0x1a5394b52b4a628c85,0x2a028,0xe0300a828,0xc02a0a008,0x1a0300a828,0xe02a0a008,0x1a0380a828,0x1a02a0a008,0xe0300a008,0x1a0380c028,0x1a0300a008] else [0x1a0380a008,0x1270dc2f0a42808c07,0x12719c370bc290a023,0x12719c2f0a42808c07,0x12719c370a42808c07,0x12719c370bc2808c07,0x2e0b02a8a8,0x2c0aa2a088,0x3a0b02a8a8,0x2e0aa2a088,0x3a0b82a8a8,0x3a0aa2a088,0x2e0b02a088,0x3a0b82c0a8,0x3a0b02a088,0x1a739cb72bca828c87]) else (if page<28 then [0x2a82a,0xc82a0a026,0x1a82a0a026,0x1a8320a828,0xe82a0a00a,0x1a83a0a828,0x1a82a0a00a,0x1a8320a826,0xe82a0980a,0x1a83a0a826,0x1a83a0a80a,0x1290e4310a82709409,0x1291a4390c42a09c25,0x1291a4310a82709409,0x1291a4390a82709409,0x1291a4390c42a09c09] else (if page<29 then [0x1291a4390c42a09409,0x2c8aa2a0a6,0x2a8a82988a,0x3a8aa2a0a6,0x3a8b22a8a8,0x2e8aa2a08a,0x3a8ba2a8a8,0x3a8aa2a08a,0x3a8b22a8a6,0x2e8aa2988a,0x3a8ba2a8a6,0x3a8aa2988a,0x3a8b22a88a,0x3a8ba2a88a,0x1a92e4b12a8a729489,0x2b02c] else [0xf0300b82c,0x1b0300b82c,0x1b03c0b82c,0x1b03c0c02c,0x12b0ec2f0b42c08c0b,0x12b1ac2f0b42c08c0b,0x12b1ac3b0b42c08c0b,0x12b1ac3b0bc2c08c0b,0x2f0b02b8ac,0x3b0b02b8ac,0x3b0bc2b8ac,0x3b0bc2c0ac,0x1ab2ecaf2b4ac28c8b,0x1ab3acaf2b4ac28c8b,0x1ab3acbb2b4ac28c8b,0x1ab3acbb2bcac28c8b])))) else (if page<35 then (if page<32 then (if page<31 then [0x2b82e,0xc82e0b026,0xc82e0b00e,0xf82e0b026,0xb82c0980e,0x1b82e0b026,0xf82e0b00e,0x1b83e0b82c,0x1b82e0b00e,0xc82e0980e,0x1b8320b826,0x1b8320b80e,0xf82e0980e,0x1b82e0980e,0x1b83e0b80e,0x12d0f4310b82b0940d] else [0x12d1b43d0c42e0ac25,0x12d1b4310b82b0940d,0x12d1b43d0c42e0ac0d,0x12d1b43d0b82b0940d,0x12d1b43d0c42e0940d,0x2f8ae2b0a6,0x2b8ac2988e,0x3b8ae2b0a6,0x2f8ae2b08e,0x3b8be2b8ac,0x3b8ae2b08e,0x3b8b22b8a6,0x2f8ae2988e,0x3b8be2b8a6,0x3b8ae2988e,0x3b8be2b88e]) else (if page<33 then [0x1ad2f4b12b8ab2948d,0x1ad3b4bd2c4ae2aca5,0x1ad3b4b12b8ab2948d,0x1ad3b4bd2c4ae2ac8d,0x1ad3b4bd2b8ab2948d,0x1ad3b4bd2c4ae2948d,0x2c030,0xc8300b028,0xc8300b010,0xc8300a010,0x1c0320c028,0x1c0320c010,0x100300b028,0xc02c0a010,0x1c0300b028,0x100300b010] else (if page<34 then [0x1c0400c02c,0x1c0300b010,0x100300a010,0x1c0400c028,0x1c0300a010,0x1c0400c010,0x12f0fc310c02b09c0f,0x12f1bc3f0c4300ac27,0x12f1bc310c02b09c0f,0x12f1bc3f0c4300ac0f,0x12f1bc3f0c43009c0f,0x12f1bc3f0c02b09c0f,0x300b02b0a8,0x2c0ac2a090,0x3c0b02b0a8,0x300b02b090] else [0x3c0c02c0ac,0x3c0b02b090,0x300b02a090,0x3c0c02c0a8,0x3c0b02a090,0x3c0c02c090,0x1af2fcb12c0ab29c8f,0x1af3bcbf2c4b02aca7,0x1af3bcb12c0ab29c8f,0x1af3bcbf2c4b02ac8f,0x1af3bcbf2c4b029c8f,0x1af3bcbf2c0ab29c8f,0x2c832,0x108320c02e,0x108320c02a,0x108320c012]))) else (if page<38 then (if page<36 then [0x1c8420c830,0x108320b82a,0x108320b812,0x1c8420c82e,0x108320a812,0x1c8420c82a,0x1c8420c812,0x1311c4320bc2d0a411,0x308b22c0ae,0x308b22c0aa,0x308b22c092,0x3c8c22c8b0,0x308b22b8aa,0x308b22b892,0x3c8c22c8ae,0x308b22a892] else (if page<37 then [0x3c8c22c8aa,0x3c8c22c892,0x2d034,0xf0380d834,0x1d0380d834,0x1d03c0d834,0x1d03c0e034,0x1330ec370d43408c13,0x1331cc370d43408c13,0x1331cc3b0d43408c13,0x1331cc3b0dc3408c13,0x2f0b82d8b4,0x3d0b82d8b4,0x3d0bc2d8b4,0x3d0bc2e0b4,0x1b32ecb72d4b428c93] else [0x1b33ccb72d4b428c93,0x1b33ccbb2d4b428c93,0x1b33ccbb2dcb428c93,0x2d836,0xf8360d026,0xf8360d016,0x1d83e0d834,0xd83409816,0x1d8360d026,0x1d8360d016,0xe83609816,0x1d83a0d826,0x1d83a0d816,0xf83609816,0x1d83e0d826,0x1d83e0d816])) else (if page<39 then [0x1d83609816,0x1350f4390d83309415,0x1351d43d0e4360cc25,0x1351d43d0e4360cc15,0x1351d4390d83309415,0x1351d43d0d83309415,0x1351d43d0e43609415,0x2f8b62d0a6,0x2f8b62d096,0x3d8be2d8b4,0x2d8b429896,0x3d8b62d0a6,0x3d8b62d096,0x2f8b629896,0x3d8be2d8a6,0x3d8be2d896] else (if page<40 then [0x3d8b629896,0x1b52f4b92d8b329495,0x1b53d4bd2e4b62cca5,0x1b53d4bd2e4b62cc95,0x1b53d4b92d8b329495,0x1b53d4bd2d8b329495,0x1b53d4bd2e4b629495,0x2e038,0xe8380d028,0xe8380a018,0x1e03a0e028,0x1e03a0e018,0x100380d028,0x100380d018,0x1e0400e034,0xe0340a018] else [0x1e0380d028,0x1e0380d018,0x100380a018,0x1e0400e028,0x1e0400e018,0x1e0380a018,0x1370fc390e03309c17,0x1371dc3f0e4380cc27,0x1371dc3f0e4380cc17,0x1371dc390e03309c17,0x1371dc3f0e43809c17,0x1371dc3f0e03309c17,0x300b82d0a8,0x300b82d098,0x3e0c02e0b4,0x2e0b42a098])))))) else (if page<61 then (if page<51 then (if page<46 then (if page<43 then (if page<42 then [0x3e0b82d0a8,0x3e0b82d098,0x300b82a098,0x3e0c02e0a8,0x3e0c02e098,0x3e0b82a098,0x1b72fcb92e0b329c97,0x1b73dcbf2e4b82cca7,0x1b73dcbf2e4b82cc97,0x1b73dcb92e0b329c97,0x1b73dcbf2e4b829c97,0x1b73dcbf2e0b329c97,0x2e83a,0x1083a0e036,0x1083a0e02a,0x1083a0e01a] else [0x1e8420e838,0x1083a0d82a,0x1083a0d81a,0x1e8420e836,0x1083a0a81a,0x1e8420e82a,0x1e8420e81a,0x1391e43a0dc350a419,0x308ba2e0b6,0x308ba2e0aa,0x308ba2e09a,0x3e8c22e8b8,0x308ba2d8aa,0x308ba2d89a,0x3e8c22e8b6,0x308ba2a89a]) else (if page<44 then [0x3e8c22e8aa,0x3e8c22e89a,0x2f03c,0xf83c0d01c,0xf83c0b01c,0x1f03e0f01c,0x1003c0d01c,0x1003c0b01c,0x1f0400f01c,0xf0340b01c,0x1f03c0d01c,0x1f03c0b01c,0x13b1ec3f0f43c0cc2b,0x2f8bc2d09c,0x2f8bc2b09c,0x3f0be2f09c] else (if page<45 then [0x300bc2d09c,0x300bc2b09c,0x3f0c02f09c,0x2f0b42b09c,0x3f0bc2d09c,0x3f0bc2b09c,0x1bb3ecbf2f4bc2ccab,0x2f83e,0x1083e0f036,0x1083e0f02e,0x1f8420f83c,0x1083e0d82e,0x1083e0d81e,0x1f8420f836,0x1083e0b81e,0x1f8420f82e] else [0x1f8420f81e,0x13d1f43e0ec350b41d,0x308be2f0b6,0x308be2f0ae,0x3f8c22f8bc,0x308be2d8ae,0x308be2d89e,0x3f8c22f8b6,0x308be2b89e,0x3f8c22f8ae,0x3f8c22f89e,0x1bd3f4be2ecb52b49d,0x30040,0x108400f038,0x108400f030,0x200421003c]))) else (if page<48 then (if page<47 then [0x108400e030,0x108400e020,0x2004210038,0x108400c020,0x2004210030,0x2004210020,0x13f1fc400ec370bc1f,0x308c02f0b8,0x308c02f0b0,0x400c2300bc,0x308c02e0b0,0x308c02e0a0,0x400c2300b8,0x308c02c0a0,0x400c2300b0,0x400c2300a0] else [0x400c02e0b0,0x1bf3fcc02ecb72bc9f,0x41,0xc1,0x421003e,0x421003a,0x4210032,0x4210022,0x8210840,0x420f83a,0x420f832,0x420f822,0x821083e,0x420e832,0x420e822,0x821083a]) else (if page<49 then [0x420c822,0x8210832,0x504811083f0f4390c421,0xc2300be,0xc2300ba,0xc2300b2,0xc2300a2,0x102308c0,0xc22f8ba,0xc22f8b2,0xc22f8a2,0x102308be,0xc22e8b2,0xc22e8a2,0x102308ba,0xc22c8a2] else (if page<50 then [0x102308b2,0x102308a2,0x70501308bf2f4b92c4a1,0x31044,0x1904611004,0x1904811004,0x1904c11004,0x1905411004,0x390c631084,0x390c831084,0x390cc31084,0x390d431084,0x31846,0x1584e12846,0x1984e12846,0x1384a11806] else [0x1985612846,0x1584a11806,0x1984a11806,0x1985613846,0x1584e11806,0x1984e11806,0x1985611806,0x145194551344911843,0x1451544d1244610c05,0x1451944d1244610c05,0x145194551244610c05,0x145194551344610c05,0x358ce328c6,0x398ce328c6,0x338ca31886,0x398d6328c6])))) else (if page<56 then (if page<53 then (if page<52 then [0x358ca31886,0x398d6338c6,0x358ce31886,0x398ce31886,0x398d631886,0x1c5394d5334c9318c3,0x1c5394cd324c630c85,0x1c5394d5324c630c85,0x1c5394d5334c630c85,0x32048,0x1605012848,0x1a05012848,0x1404a12008,0x1a05812848,0x1604a12008,0x1a04a12008] else [0x1a05814048,0x1605012008,0x1a05012008,0x1a05812008,0x14719c5713c4912043,0x14715c4f1244810c07,0x14719c4f1244810c07,0x14719c571244810c07,0x14719c5713c4810c07,0x360d0328c8,0x3a0d0328c8,0x340ca32088,0x3a0d8328c8,0x360ca32088,0x3a0d8340c8,0x360d032088]) else (if page<54 then [0x3a0d032088,0x3a0d832088,0x1c739cd733cc9320c3,0x1c739ccf324c830c87,0x1c739cd7324c830c87,0x1c739cd733cc830c87,0x3284a,0x1484a12046,0x1684a12046,0x1a84a12046,0x128481180a,0x1a85212848,0x1484a1200a,0x1a85a12848,0x1684a1200a,0x1a84a1200a] else (if page<55 then [0x1a85212846,0x1484a1180a,0x1a85a12846,0x1684a1180a,0x1a84a1180a,0x1a8521280a,0x1a85a1280a,0x1491a4591444a11c45,0x149164511284711409,0x1491a4511284711409,0x1491a4591284711409,0x1491a4591444a11c09,0x1491a4591444a11409,0x3a8ca320c6,0x3a8d2328c8,0x3a8da328c8] else [0x3a8ca3208a,0x3a8d2328c6,0x3a8da328c6,0x3a8ca3188a,0x3a8d23288a,0x3a8da3288a,0x1c9364d1328c731489,0x3304c,0x170501384c,0x1b0501384c,0x1b05c1384c,0x1b05c1404c,0x14b16c4f1344c10c0b,0x14b1ac4f1344c10c0b,0x14b1ac5b1344c10c0b,0x14b1ac5b13c4c10c0b]))) else (if page<58 then (if page<57 then [0x370d0338cc,0x3b0d0338cc,0x3b0dc338cc,0x3b0dc340cc,0x1cb36ccf334cc30c8b,0x1cb3accf334cc30c8b,0x1cb3acdb334cc30c8b,0x1cb3acdb33ccc30c8b,0x3384e,0x1784e13046,0x1b84e13046,0x1384c1180e,0x1b85e1384c,0x1784e1300e,0x1b84e1300e,0x1b85e13846] else [0x1784e1180e,0x1b84e1180e,0x1b85e1380e,0x14d1b45d1444e12c45,0x14d174511384b1140d,0x14d1b4511384b1140d,0x14d1b45d1444e12c0d,0x14d1b45d1384b1140d,0x14d1b45d1444e1140d,0x348ce330c6,0x348ce3308e,0x378ce330c6,0x3b8ce330c6,0x338cc3188e,0x3b8de338cc,0x378ce3308e]) else (if page<59 then [0x3b8ce3308e,0x3b8d2338c6,0x348ce3188e,0x3b8d23388e,0x3b8de338c6,0x378ce3188e,0x3b8ce3188e,0x3b8de3388e,0x1cd3b4dd344ce32cc5,0x1cd374d1338cb3148d,0x1cd3b4d1338cb3148d,0x1cd3b4dd344ce32c8d,0x1cd3b4dd338cb3148d,0x1cd3b4dd344ce3148d,0x34050,0x1805013048] else (if page<60 then [0x1c05013048,0x1404c12010,0x1c0601404c,0x1805013010,0x1c05013010,0x1c06014048,0x1805012010,0x1c05012010,0x1c06014010,0x14f1bc5f1445012c47,0x14f17c511404b11c0f,0x14f1bc511404b11c0f,0x14f1bc5f1445012c0f,0x14f1bc5f1445011c0f,0x14f1bc5f1404b11c0f,0x348d0330c8] else [0x3c0d2340cc,0x348d033090,0x3c0d2340c8,0x348d032090,0x3c0d234090,0x380d0330c8,0x3c0d0330c8,0x340cc32090,0x3c0e0340cc,0x380d033090,0x3c0d033090,0x3c0e0340c8,0x380d032090,0x3c0d032090,0x3c0e034090,0x1cf3bcdf344d032cc7]))))) else (if page<71 then (if page<66 then (if page<63 then (if page<62 then [0x1cf37cd1340cb31c8f,0x1cf3bcd1340cb31c8f,0x1cf3bcdf344d032c8f,0x1cf3bcdf344d031c8f,0x1cf3bcdf340cb31c8f,0x34852,0x188521404e,0x188521404a,0x1c86214850,0x1885214012,0x188521384a,0x1c8621484e,0x1885213812,0x1c8621484a,0x1885212812,0x1c86214812] else [0x1511c45213c4d12411,0x388d2340ce,0x388d2340ca,0x3c8e2348d0,0x388d234092,0x388d2338ca,0x3c8e2348ce,0x388d233892,0x3c8e2348ca,0x388d232892,0x3c8e234892,0x1d13c4d233ccd32491,0x35054,0x1705815854,0x1d05815854,0x1d05c15854]) else (if page<64 then [0x1d05c16054,0x15316c571545410c13,0x1531cc571545410c13,0x1531cc5b1545410c13,0x1531cc5b15c5410c13,0x370d8358d4,0x3d0d8358d4,0x3d0dc358d4,0x3d0dc360d4,0x1d336cd7354d430c93,0x1d33ccd7354d430c93,0x1d33ccdb354d430c93,0x1d33ccdb35cd430c93,0x35856,0x1785615046,0x1d85e15854] else (if page<65 then [0x1785615016,0x1d85615046,0x1585411816,0x1d85615016,0x1d85a15846,0x1685611816,0x1d85a15816,0x1d85e15846,0x1785611816,0x1d85e15816,0x1d85611816,0x1551d45d1645614c45,0x155174591585311415,0x1551d45d1645614c15,0x1551d4591585311415,0x1551d45d1585311415] else [0x1551d45d1645611415,0x3d8da358d4,0x368d635096,0x378d6350c6,0x3d8de358d4,0x378d635096,0x3d8d6350c6,0x358d431896,0x3d8d635096,0x3d8da358c6,0x368d631896,0x3d8da35896,0x3d8de358c6,0x378d631896,0x3d8de35896,0x3d8d631896]))) else (if page<68 then (if page<67 then [0x1d53d4dd364d634cc5,0x1d5374d9358d331495,0x1d53d4dd364d634c95,0x1d53d4d9358d331495,0x1d53d4dd358d331495,0x1d53d4dd364d631495,0x36058,0x1685815048,0x1e05a16054,0x1e05a16048,0x1685812018,0x1e05a16018,0x1805815048,0x1e06016054,0x1805815018,0x1e05815048] else [0x1605412018,0x1e05815018,0x1e06016048,0x1805812018,0x1e06016018,0x1e05812018,0x1571dc5f1645814c47,0x15717c591605311c17,0x1571dc5f1645814c17,0x1571dc591605311c17,0x1571dc5f1645811c17,0x1571dc5f1605311c17,0x3e0da360d4,0x368d835098,0x3e0da360c8,0x368d832098]) else (if page<69 then [0x3e0da36098,0x380d8350c8,0x3e0e0360d4,0x380d835098,0x3e0d8350c8,0x360d432098,0x3e0d835098,0x3e0e0360c8,0x380d832098,0x3e0e036098,0x3e0d832098,0x1d73dcdf364d834cc7,0x1d737cd9360d331c97,0x1d73dcdf364d834c97,0x1d73dcd9360d331c97,0x1d73dcdf364d831c97] else (if page<70 then [0x1d73dcdf360d331c97,0x3685a,0x1885a16056,0x1885a1604a,0x1e86216858,0x1885a1601a,0x1885a1584a,0x1e86216856,0x1885a1581a,0x1e8621684a,0x1885a1281a,0x1e8621681a,0x1591e45a15c5512419,0x388da360d6,0x388da360ca,0x3e8e2368d8] else [0x388da3609a,0x388da358ca,0x3e8e2368d6,0x388da3589a,0x3e8e2368ca,0x388da3289a,0x3e8e23689a,0x1d93e4da35cd532499,0x3705c,0x1785c1501c,0x1785c1301c,0x1f05e1701c,0x1805c1501c,0x1805c1301c,0x1f0601701c,0x170541301c])))) else (if page<76 then (if page<73 then (if page<72 then [0x1f05c1501c,0x1f05c1301c,0x15b1ec5f1745c14c4b,0x378dc3509c,0x378dc3309c,0x3f0de3709c,0x380dc3509c,0x380dc3309c,0x3f0e03709c,0x370d43309c,0x3f0dc3509c,0x3f0dc3309c,0x1db3ecdf374dc34ccb,0x3785e,0x1885e17056,0x1885e1704e] else [0x1f8621785c,0x1885e1584e,0x1f86217856,0x1885e1581e,0x1f8621784e,0x1885e1381e,0x1f8621781e,0x15d1f45e16c551341d,0x388de370d6,0x388de370ce,0x3f8e2378dc,0x388de358ce,0x3f8e2378d6,0x388de3589e,0x3f8e2378ce,0x388de3389e]) else (if page<74 then [0x3f8e23789e,0x1dd3f4de36cd53349d,0x38060,0x1886017058,0x1886017050,0x200621805c,0x1886016050,0x2006218058,0x1886016020,0x2006218050,0x1886014020,0x2006218020,0x15f1fc6016c5713c1f,0x388e0370d8,0x388e0370d0,0x400e2380dc] else (if page<75 then [0x388e0360d0,0x400e2380d8,0x388e0360a0,0x400e2380d0,0x388e0340a0,0x400e2380a0,0x1df3fce036cd733c9f,0x61,0xe1,0x621805e,0x621805a,0x6218052,0x8218860,0x6218022,0x621785a,0x6217852] else [0x821885e,0x6217822,0x6216852,0x821885a,0x6216822,0x8218852,0x6214822,0x8218822,0x584811885f1745914421,0xe2380de,0xe2380da,0xe2380d2,0x102388e0,0xe2380a2,0xe2378da,0xe2378d2]))) else (if page<79 then (if page<77 then [0x102388de,0xe2378a2,0xe2368d2,0x102388da,0xe2368a2,0x102388d2,0xe2348a2,0x78501388df374d9344a1,0x63,0xe3,0x6819864,0x6c19864,0x7419864,0x6619044,0x6619024,0x6c1a064] else (if page<78 then [0x741a064,0x6819044,0x6819024,0x741b064,0x6c19044,0x6c19024,0x7419044,0x7419024,0x58c731ac671946410c23,0xe8398e4,0xec398e4,0xf4398e4,0xe6390c4,0xe6390a4,0xec3a0e4,0xf43a0e4] else [0xe8390c4,0xe8390a4,0xf43b0e4,0xec390c4,0xec390a4,0xf4390c4,0xf4390a4,0x78cf33ace7394e430ca3,0x39866,0x1b86a19864,0x1d86a19864,0x1a86619046,0x1a86619026,0x1d86e19864,0x1b86619046,0x1b86619026])) else (if page<80 then [0x1d86619046,0x1d86619026,0x1986411826,0x1651d46d1a46611425,0x3b8ea398e4,0x3d8ea398e4,0x3a8e6390c6,0x3a8e6390a6,0x3d8ee398e4,0x3b8e6390c6,0x3b8e6390a6,0x3d8e6390c6,0x3d8e6390a6,0x398e4318a6,0x3a068,0x1c06a1a064] else (if page<81 then [0x1e06a1a064,0x1a86819048,0x1a86819028,0x1e0701a064,0x1c06819048,0x1c06819028,0x1e06819048,0x1e06819028,0x1a06412028,0x1671dc6f1a46811c27,0x3c0ea3a0e4,0x3e0ea3a0e4,0x3a8e8390c8,0x3a8e8390a8,0x3e0f03a0e4,0x3c0e8390c8] else [0x3c0e8390a8,0x3e0e8390c8,0x3e0e8390a8,0x3a0e4320a8,0x3a86a,0x1e8721a868,0x1c86a1a04a,0x1c86a1a02a,0x1e86a1a04a,0x1e86a1a02a,0x1a8681282a,0x1e8721a866,0x1c86a1984a,0x1e86a1984a,0x1e86a1982a,0x1a8661282a]))))))) else (if page<123 then (if page<102 then (if page<92 then (if page<87 then (if page<84 then (if page<83 then [0x1e8721a84a,0x1e8721a82a,0x1c86a1282a,0x1e86a1282a,0x1691e4711a86719449,0x1691e4711a86719429,0x1691c46a19c6512429,0x1691e46a19c6512429,0x1691e4711a86712429,0x1691e4711a86512429,0x3e8f23a8e8,0x3c8ea3a0ca,0x3c8ea3a0aa,0x3e8ea3a0ca,0x3e8ea3a0aa,0x3a8e8328aa] else [0x3c8ea398ca,0x3c8ea398aa,0x3e8ea398ca,0x3e8ea398aa,0x3a8e6328aa,0x3e8f23a8ca,0x3e8f23a8aa,0x3c8ea328aa,0x3e8ea328aa,0x1e93e4f13a8e7394c9,0x3b06c,0x1c06e1b064,0x1f06e1b064,0x1b86c1904c,0x1b86c1902c,0x1f0701b064]) else (if page<85 then [0x1c06c1904c,0x1c06c1902c,0x1f06c1904c,0x1f06c1902c,0x1b0641302c,0x16b1ec6f1b46c12c2b,0x3c0ee3b0e4,0x3f0ee3b0e4,0x3b8ec390cc,0x3b8ec390ac,0x3f0f03b0e4,0x3c0ec390cc,0x3c0ec390ac,0x3f0ec390cc,0x3f0ec390ac,0x3b0e4330ac] else (if page<86 then [0x1eb3ecef3b4ec32cab,0x3b86e,0x1f8721b86c,0x1c86e1b04e,0x1c86e1b02e,0x1f86e1b04e,0x1f86e1b02e,0x1b86c1382e,0x1f8721b866,0x1c86e1984e,0x1c86e1982e,0x1f8721b84e,0x1f8721b82e,0x1c86e1382e,0x1f86e1984e,0x1f86e1982e] else [0x1b8661382e,0x1f86e1382e,0x16d1f4711b86b1944d,0x16d1f4711b86b1942d,0x16d1c46e1ac651342d,0x16d1f4711b86b1342d,0x16d1f46e1ac651342d,0x16d1f4711b8651342d,0x3f8f23b8ec,0x3c8ee3b0ce,0x3c8ee3b0ae,0x3f8ee3b0ce,0x3f8ee3b0ae,0x3b8ec338ae,0x3f8f23b8e6,0x3c8ee398ce]))) else (if page<89 then (if page<88 then [0x3c8ee398ae,0x3f8f23b8ce,0x3f8f23b8ae,0x3c8ee338ae,0x3f8ee398ce,0x3f8ee398ae,0x3b8e6338ae,0x3f8ee338ae,0x1ed3f4f13b8eb394cd,0x1ed3f4f13b8eb394ad,0x1ed3c4ee3ace5334ad,0x1ed3f4ee3ace5334ad,0x1ed3f4f13b8e5334ad,0x3c070,0x200721c06c,0x1c8701b050] else [0x1c8701b030,0x200721c068,0x1c8701a050,0x1c8701a030,0x200721c050,0x200721c030,0x1c87014030,0x200701b050,0x200701b030,0x1c06c14030,0x200701a050,0x200701a030,0x1c06814030,0x2007014030,0x16f1fc711c06b19c4f,0x16f1fc711c06b19c2f]) else (if page<90 then [0x16f1c4701ac6713c2f,0x16f1fc711c06b13c2f,0x16f1fc711c06713c2f,0x16f1fc701ac6713c2f,0x400f23c0ec,0x3c8f03b0d0,0x3c8f03b0b0,0x400f23c0e8,0x3c8f03a0d0,0x3c8f03a0b0,0x400f23c0d0,0x400f23c0b0,0x3c8f0340b0,0x400f03b0d0,0x400f03b0b0,0x3c0ec340b0] else (if page<91 then [0x400f03a0d0,0x400f03a0b0,0x3c0e8340b0,0x400f0340b0,0x1ef3fcf13c0eb39ccf,0x1ef3fcf13c0eb39caf,0x1ef3c4f03ace733caf,0x1ef3fcf13c0eb33caf,0x1ef3fcf13c0e733caf,0x1ef3fcf03ace733caf,0x3c872,0x1c8701b86a,0x1c8701b852,0x1c8701b832,0x1c8701a852,0x1c8701a832] else [0x1c87014832,0x1c86e1a852,0x1c86e1a832,0x1c86e14832,0x1c86a14832,0x171204721bc6d1a451,0x171204721bc6d1a431,0x171204721bc6d14431,0x171204721bc6914431,0x171204721b46914431,0x3c8f03b8ea,0x3c8f03b8d2,0x3c8f03a8d2,0x3c8f03a8b2,0x3c8f0348b2,0x3c8ee3a8d2])))) else (if page<97 then (if page<94 then (if page<93 then [0x3c8ee348b2,0x3c8ea348b2,0x1f1404f23bced344b1,0x3d074,0x1e0761d064,0x1f0761d064,0x1d87419054,0x1d87419034,0x1f0781d064,0x1e07419054,0x1e07419034,0x1f07419054,0x1f07419034,0x1d06415034,0x1731ec771d47414c33,0x3e0f63d0e4] else [0x3f0f63d0e4,0x3d8f4390d4,0x3d8f4390b4,0x3f0f83d0e4,0x3e0f4390d4,0x3e0f4390b4,0x3f0f4390d4,0x3f0f4390b4,0x3d0e4350b4,0x1f33ecf73d4f434cb3,0x3d876,0x1f87a1d874,0x1e8761d056,0x1e8761d036,0x1f8761d056,0x1f8761d036]) else (if page<95 then [0x1d87415836,0x1f87a1d866,0x1f87a1d856,0x1f87a1d836,0x1e87619856,0x1e87619836,0x1e87615836,0x1f87619856,0x1f87619836,0x1f87615836,0x1d86615836,0x1751f4791d87319455,0x1751f4791d87319435,0x1751f4791d87315435,0x1751e4761cc6515435,0x1751f4761cc6515435] else (if page<96 then [0x1751f4791d86515435,0x3f8fa3d8f4,0x3e8f63d0d6,0x3e8f63d0b6,0x3f8f63d0d6,0x3f8f63d0b6,0x3d8f4358b6,0x3f8fa3d8e6,0x3f8fa3d8d6,0x3f8fa3d8b6,0x3e8f6398d6,0x3e8f6398b6,0x3e8f6358b6,0x3f8f6398d6,0x3f8f6398b6,0x3f8f6358b6] else [0x3d8e6358b6,0x1f53f4f93d8f3394d5,0x1f53f4f93d8f3394b5,0x1f53f4f93d8f3354b5,0x1f53e4f63cce5354b5,0x1f53f4f63cce5354b5,0x1f53f4f93d8e5354b5,0x3e078,0x2007a1e074,0x1e8781d058,0x1e8781d038,0x2007a1e068,0x2007a1e058,0x2007a1e038,0x1e8781a058,0x1e8781a038]))) else (if page<99 then (if page<98 then [0x1e87816038,0x200781d058,0x200781d038,0x1e07416038,0x200781a058,0x200781a038,0x2007816038,0x1e06816038,0x1771fc791e07319c57,0x1771fc791e07319c37,0x1771fc791e07315c37,0x1771e4781cc6715c37,0x1771fc791e06715c37,0x1771fc781cc6715c37,0x400fa3e0f4,0x3e8f83d0d8] else [0x3e8f83d0b8,0x400fa3e0e8,0x400fa3e0d8,0x400fa3e0b8,0x3e8f83a0d8,0x3e8f83a0b8,0x3e8f8360b8,0x400f83d0d8,0x400f83d0b8,0x3e0f4360b8,0x400f83a0d8,0x400f83a0b8,0x400f8360b8,0x3e0e8360b8,0x1f73fcf93e0f339cd7,0x1f73fcf93e0f339cb7]) else (if page<100 then [0x1f73e4f83cce735cb7,0x1f73fcf93e0e735cb7,0x1f73fcf83cce735cb7,0x3e87a,0x1e8781d86a,0x1e8781d85a,0x1e8781d83a,0x1e8781a83a,0x1e8781683a,0x1e8761a85a,0x1e8761a83a,0x1e8761683a,0x1792047a1dc751a459,0x1792047a1dc751a439,0x1792047a1dc7516439,0x1792047a1dc6916439] else (if page<101 then [0x1792047a1d46916439,0x3e8f83d8ea,0x3e8f83d8da,0x3e8f83a8da,0x3e8f83a8ba,0x3e8f63a8da,0x3e8f63a8ba,0x1f9404fa3dcf5364b9,0x3f07c,0x2007e1f074,0x2007e1f06c,0x2007e1f05c,0x2007e1f03c,0x1f87c1d05c,0x1f87c1d03c,0x1f87c1b05c] else [0x1f87c1b03c,0x2007c1d05c,0x2007c1d03c,0x2007c1b05c,0x2007c1b03c,0x17b1fc7d1f0731ac5b,0x17b1fc7d1f0731ac3b,0x17b1fc7d1f07316c3b,0x17b1fc7d1f06b16c3b,0x17b1f47c1cc6b16c3b,0x17b1fc7c1cc6b16c3b,0x400fe3f0f4,0x400fe3f0ec,0x400fe3f0dc,0x400fe3f0bc,0x3f8fc3d0dc]))))) else (if page<112 then (if page<107 then (if page<104 then (if page<103 then [0x3f8fc3d0bc,0x3f8fc3b0dc,0x3f8fc3b0bc,0x400fc3d0dc,0x400fc3d0bc,0x400fc3b0dc,0x400fc3b0bc,0x1fb3fcfd3f0f33acdb,0x1fb3fcfd3f0f33acbb,0x1fb3fcfd3f0f336cbb,0x1fb3fcfd3f0eb36cbb,0x1fb3f4fc3cceb36cbb,0x1fb3fcfc3cceb36cbb,0x3f87e,0x1f87c1d86e,0x1f87c1d85e] else [0x1f87c1d83e,0x1f87c1b85e,0x1f87c1b83e,0x1f87c1783e,0x1f8761b85e,0x1f8761b83e,0x1f8761783e,0x1f86e1783e,0x17d2047e1ec751b45d,0x17d2047e1ec751b43d,0x17d2047e1ec751743d,0x17d2047e1ec6d1743d,0x17d2047e1d46d1743d,0x3f8fc3d8ee,0x3f8fc3d8de,0x3f8fc3d8be]) else (if page<105 then [0x3f8fc3b8de,0x3f8fc3b8be,0x3f8fc378be,0x3f8f63b8de,0x3f8f63b8be,0x3f8f6378be,0x3f8ee378be,0x1fd404fe3ecf53b4dd,0x1fd404fe3ecf53b4bd,0x1fd404fe3ecf5374bd,0x1fd404fe3eced374bd,0x1fd404fe3d4ed374bd,0x40080,0x2007c1e070,0x2007c1e060,0x2007c1e040] else (if page<106 then [0x2007c1c060,0x2007c1c040,0x2007c18040,0x200781c060,0x200781c040,0x2007818040,0x2007018040,0x17f204801ec771bc5f,0x17f204801ec771bc3f,0x17f204801ec7717c3f,0x17f204801ec6f17c3f,0x17f204801dc6f17c3f,0x400fc3e0f0,0x400fc3e0e0,0x400fc3e0c0,0x400fc3c0e0] else [0x400fc3c0c0,0x400fc380c0,0x400f83c0e0,0x400f83c0c0,0x400f8380c0,0x400f0380c0,0x1ff405003ecf73bcdf,0x1ff405003ecf73bcbf,0x1ff405003ecf737cbf,0x1ff405003ecef37cbf,0x1ff405003dcef37cbf,0x1ff400fb3dcef37cbf,0x40882,0x2088018842,0x2087e18842,0x2087a18842]))) else (if page<109 then (if page<108 then [0x2087218842,0x40900388c2,0x408fe388c2,0x408fa388c2,0x408f2388c2,0x80d04,0x81a04,0x81d04,0x82a08,0x82d04,0x83a0c,0x83d04,0x84a10,0x84d04,0x85a14,0x85d04] else [0x86a18,0x81d06,0x82d06,0x83d06,0x84d06,0x85d06,0x80d08,0x82d08,0x83d08,0x84d08,0x85d08,0x8150a,0x8250a,0x82d0a,0x83d0a,0x84d0a]) else (if page<110 then [0x85d0a,0x8150e,0x81d0e,0x8350e,0x83d0e,0x84d0e,0x85d0e,0x80d10,0x82510,0x83510,0x83d10,0x84d10,0x85d10,0x81512,0x82512,0x83512] else (if page<111 then [0x83d12,0x84d12,0x85d12,0x81516,0x81d16,0x82d16,0x84516,0x84d16,0x85d16,0x80d18,0x82518,0x82d18,0x84518,0x84d18,0x85d18,0x8151a] else [0x8251a,0x82d1a,0x8451a,0x84d1a,0x85d1a,0x80d1c,0x81d1c,0x8351c,0x8451c,0x84d1c,0x85d1c,0x8151e,0x81d1e,0x8351e,0x8451e,0x84d1e])))) else (if page<117 then (if page<114 then (if page<113 then [0x85d1e,0x80d20,0x82520,0x83520,0x84520,0x84d20,0x85d20,0x81526,0x81d26,0x82d26,0x83d26,0x85526,0x85d26,0x80d28,0x82528,0x82d28] else [0x83d28,0x85528,0x85d28,0x8152a,0x8252a,0x82d2a,0x83d2a,0x8552a,0x85d2a,0x80d2c,0x81d2c,0x8352c,0x83d2c,0x8552c,0x85d2c,0x8152e]) else (if page<115 then [0x81d2e,0x8352e,0x83d2e,0x8552e,0x85d2e,0x80d30,0x82530,0x83530,0x83d30,0x85530,0x85d30,0x81532,0x82532,0x83532,0x83d32,0x85532] else (if page<116 then [0x85d32,0x80d34,0x81d34,0x82d34,0x84534,0x85534,0x85d34,0x81536,0x81d36,0x82d36,0x84536,0x85536,0x85d36,0x80d38,0x82538,0x82d38] else [0x84538,0x85538,0x85d38,0x8153a,0x8253a,0x82d3a,0x8453a,0x8553a,0x85d3a,0x80d3c,0x81d3c,0x8353c,0x8453c,0x8553c,0x85d3c,0x8153e]))) else (if page<120 then (if page<118 then [0x81d3e,0x8353e,0x8453e,0x8553e,0x85d3e,0x80d40,0x82540,0x83540,0x84540,0x85540,0x81542,0x82542,0x83542,0x84542,0x85542,0x85d42] else (if page<119 then [0x81546,0x81d46,0x82d46,0x83d46,0x84d46,0x86546,0x80d48,0x82548,0x82d48,0x83d48,0x84d48,0x86548,0x8154a,0x8254a,0x82d4a,0x83d4a] else [0x84d4a,0x8654a,0x80d4c,0x81d4c,0x8354c,0x83d4c,0x84d4c,0x8654c,0x8154e,0x81d4e,0x8354e,0x83d4e,0x84d4e,0x8654e,0x80d50,0x82550])) else (if page<121 then [0x83550,0x83d50,0x84d50,0x86550,0x83d52,0x84d52,0x80d54,0x81d54,0x82d54,0x84554,0x84d54,0x86554,0x81556,0x81d56,0x82d56,0x84556] else (if page<122 then [0x84d56,0x86556,0x80d58,0x82558,0x82d58,0x84558,0x84d58,0x86558,0x8155a,0x82d5a,0x8455a,0x84d5a,0x80d5c,0x81d5c,0x8355c,0x8455c] else [0x84d5c,0x8155e,0x81d5e,0x8355e,0x8455e,0x84d5e,0x8655e,0x80d60,0x82560,0x83560,0x84560,0x84d60,0x86560,0x81562,0x82562,0x83562])))))) else (if page<144 then (if page<133 then (if page<128 then (if page<125 then (if page<124 then [0x84562,0x84d62,0x86562,0x80d64,0x81d64,0x82d64,0x83d64,0x85564,0x86564,0x81d66,0x82d66,0x83d66,0x85566,0x80d68,0x82d68,0x83d68] else [0x85568,0x86568,0x8156a,0x8256a,0x82d6a,0x83d6a,0x8556a,0x8656a,0x80d6c,0x81d6c,0x8356c,0x8556c,0x8656c,0x8156e,0x81d6e,0x8356e]) else (if page<126 then [0x83d6e,0x8556e,0x8656e,0x80d70,0x82570,0x83570,0x83d70,0x85570,0x86570,0x81572,0x82572,0x83572,0x83d72,0x85572,0x86572,0x80d74] else (if page<127 then [0x81d74,0x82d74,0x85574,0x86574,0x81576,0x81d76,0x82d76,0x84576,0x85576,0x86576,0x80d78,0x82578,0x82d78,0x84578,0x85578,0x86578] else [0x8157a,0x8257a,0x82d7a,0x8457a,0x8557a,0x8657a,0x80d7c,0x81d7c,0x8357c,0x8457c,0x8557c,0x8657c,0x8157e,0x81d7e,0x8357e,0x8457e]))) else (if page<130 then (if page<129 then [0x8557e,0x8657e,0x80d80,0x82580,0x83580,0x84580,0x85580,0x86580,0x86d84,0x87a1c,0x87d84,0x88a20,0x88d84,0x89a24,0x89d84,0x8aa28] else [0x8ad84,0x8ba2c,0x8bd84,0x8ca30,0x87586,0x87d86,0x88d86,0x89d86,0x8ad86,0x8bd86,0x86d88,0x88588,0x88d88,0x89d88,0x8ad88,0x8bd88]) else (if page<131 then [0x8758a,0x8858a,0x88d8a,0x89d8a,0x8ad8a,0x8758e,0x87d8e,0x8958e,0x89d8e,0x8ad8e,0x8bd8e,0x86d90,0x88590,0x89590,0x89d90,0x8ad90] else (if page<132 then [0x8bd90,0x87592,0x88592,0x89592,0x89d92,0x8ad92,0x8bd92,0x87596,0x87d96,0x88d96,0x8a596,0x8ad96,0x8bd96,0x86d98,0x88598,0x88d98] else [0x8a598,0x8ad98,0x8bd98,0x8759a,0x8859a,0x88d9a,0x8a59a,0x8ad9a,0x8bd9a,0x86d9c,0x87d9c,0x8959c,0x8a59c,0x8ad9c,0x8bd9c,0x8759e])))) else (if page<138 then (if page<135 then (if page<134 then [0x87d9e,0x8959e,0x8a59e,0x8ad9e,0x8bd9e,0x86da0,0x885a0,0x895a0,0x8a5a0,0x8ada0,0x8bda0,0x875a6,0x88da6,0x89da6,0x8b5a6,0x8bda6] else [0x86da8,0x885a8,0x88da8,0x89da8,0x8b5a8,0x8bda8,0x875aa,0x885aa,0x88daa,0x89daa,0x8b5aa,0x8bdaa,0x86dac,0x87dac,0x895ac,0x89dac]) else (if page<136 then [0x8b5ac,0x8bdac,0x875ae,0x87dae,0x895ae,0x89dae,0x8b5ae,0x8bdae,0x86db0,0x885b0,0x895b0,0x89db0,0x8b5b0,0x8bdb0,0x86db4,0x87db4] else (if page<137 then [0x88db4,0x8a5b4,0x8b5b4,0x8bdb4,0x875b6,0x87db6,0x88db6,0x8a5b6,0x8b5b6,0x8bdb6,0x86db8,0x885b8,0x88db8,0x8a5b8,0x8b5b8,0x8bdb8] else [0x86dbc,0x87dbc,0x895bc,0x8a5bc,0x8bdbc,0x875be,0x87dbe,0x895be,0x8a5be,0x8b5be,0x8bdbe,0x86dc0,0x885c0,0x895c0,0x8a5c0,0x8b5c0]))) else (if page<141 then (if page<139 then [0x8bdc0,0x875c2,0x885c2,0x895c2,0x8a5c2,0x8b5c2,0x8bdc2,0x875c6,0x87dc6,0x88dc6,0x89dc6,0x8adc6,0x8c5c6,0x86dc8,0x885c8,0x88dc8] else (if page<140 then [0x89dc8,0x8adc8,0x8c5c8,0x875ca,0x885ca,0x88dca,0x89dca,0x8adca,0x8c5ca,0x86dcc,0x87dcc,0x895cc,0x89dcc,0x8adcc,0x8c5cc,0x875ce] else [0x87dce,0x895ce,0x89dce,0x8adce,0x8c5ce,0x86dd0,0x885d0,0x895d0,0x89dd0,0x8add0,0x8c5d0,0x875d2,0x885d2,0x895d2,0x89dd2,0x8add2])) else (if page<142 then [0x86dd4,0x87dd4,0x88dd4,0x8a5d4,0x8add4,0x8c5d4,0x875d6,0x87dd6,0x88dd6,0x8a5d6,0x8add6,0x8c5d6,0x86dd8,0x885d8,0x88dd8,0x8a5d8] else (if page<143 then [0x8add8,0x8c5d8,0x875da,0x885da,0x88dda,0x8a5da,0x8adda,0x8c5da,0x86ddc,0x87ddc,0x895dc,0x8a5dc,0x8addc,0x8c5dc,0x87dde,0x895de] else [0x8a5de,0x8c5de,0x86de0,0x885e0,0x895e0,0x8a5e0,0x8ade0,0x8c5e0,0x875e2,0x885e2,0x895e2,0x8a5e2,0x8ade2,0x8c5e2,0x86de4,0x87de4]))))) else (if page<154 then (if page<149 then (if page<146 then (if page<145 then [0x88de4,0x89de4,0x8b5e4,0x8c5e4,0x875ea,0x885ea,0x88dea,0x89dea,0x8b5ea,0x8c5ea,0x86dec,0x87dec,0x895ec,0x89dec,0x8b5ec,0x8c5ec] else [0x875ee,0x87dee,0x895ee,0x89dee,0x8b5ee,0x8c5ee,0x86df0,0x885f0,0x895f0,0x89df0,0x8b5f0,0x8c5f0,0x875f2,0x885f2,0x895f2,0x89df2]) else (if page<147 then [0x8b5f2,0x8c5f2,0x86df4,0x87df4,0x88df4,0x8a5f4,0x8b5f4,0x8c5f4,0x875f6,0x87df6,0x88df6,0x8a5f6,0x8b5f6,0x86df8,0x885f8,0x88df8] else (if page<148 then [0x8a5f8,0x8b5f8,0x8c5f8,0x875fa,0x885fa,0x88dfa,0x8a5fa,0x8b5fa,0x8c5fa,0x86dfc,0x87dfc,0x895fc,0x8a5fc,0x8b5fc,0x8c5fc,0x875fe] else [0x87dfe,0x895fe,0x8a5fe,0x8b5fe,0x8c5fe,0x86e00,0x88600,0x89600,0x8a600,0x8b600,0x8c600,0x910440c,0x9123011,0x500c,0x2500c,0x23014]))) else (if page<151 then (if page<150 then [0x2508c,0x990640c,0x9923019,0x900c,0x2900c,0x23024,0x2908c,0xad0b40c,0xad2302d,0xaf0bc0c,0xaf2302f,0xb50d40c,0xb523035,0xb70dc0c,0xb723037,0x1100c] else [0x3100c,0x23044,0x3108c,0xc91240c,0xc923049,0xcd1340c,0xcd2304d,0xcf13c0c,0xcf2304f,0xd51540c,0xd523055,0xd715c0c,0xd723057,0xf11c40c,0xf123071,0xf91e40c]) else (if page<152 then [0xf923079,0xfd1f40c,0xfd2307d,0xff1fc0c,0xff2307f,0x9105011,0x9424411,0x2649106411,0x9109011,0xa424411,0x2b4910b411,0x2bc910bc11,0x2d4910d411,0x2dc910dc11,0x9111011,0xc424411] else (if page<153 then [0x3249112411,0x3349113411,0x33c9113c11,0x3549115411,0x35c9115c11,0x3c4911c411,0x3e4911e411,0x3f4911f411,0x3fc911fc11,0x9906414,0x9925019,0x9014,0x29014,0x25024,0x29094,0xad0b414] else [0xad2502d,0xaf0bc14,0xaf2502f,0xb50d414,0xb525035,0xb70dc14,0xb725037,0x11014,0x31014,0x25044,0x31094,0xc912414,0xc925049,0xcd13414,0xcd2504d,0xcf13c14])))) else (if page<159 then (if page<156 then (if page<155 then [0xcf2504f,0xd515414,0xd525055,0xd715c14,0xd725057,0xf11c414,0xf125071,0xf91e414,0xf925079,0xfd1f414,0xfd2507d,0xff1fc14,0xff2507f,0x9909019,0xa426419,0x2b4990b419] else [0x2bc990bc19,0x2d4990d419,0x2dc990dc19,0x9911019,0xc426419,0x3249912419,0x3349913419,0x33c9913c19,0x3549915419,0x35c9915c19,0x3c4991c419,0x3e4991e419,0x3f4991f419,0x3fc991fc19,0xad0b424,0xad2902d]) else (if page<157 then [0xaf0bc24,0xaf2902f,0xb50d424,0xb529035,0xb70dc24,0xb729037,0x11024,0x31024,0x29044,0x310a4,0xc912424,0xc929049,0xcd13424,0xcd2904d,0xcf13c24,0xcf2904f] else (if page<158 then [0xd515424,0xd529055,0xd715c24,0xd729057,0xf11c424,0xf129071,0xf91e424,0xf929079,0xfd1f424,0xfd2907d,0xff1fc24,0xff2907f,0x2bcad0bc2d,0x2d4ad0d42d,0x2dcad0dc2d,0xad1102d] else [0xc42b42d,0x324ad1242d,0x334ad1342d,0x33cad13c2d,0x354ad1542d,0x35cad15c2d,0x3c4ad1c42d,0x3e4ad1e42d,0x3f4ad1f42d,0x3fcad1fc2d,0x2d4af0d42f,0x2dcaf0dc2f,0xaf1102f,0xc42bc2f,0x324af1242f,0x334af1342f]))) else (if page<162 then (if page<160 then [0x33caf13c2f,0x354af1542f,0x35caf15c2f,0x3c4af1c42f,0x3e4af1e42f,0x3f4af1f42f,0x3fcaf1fc2f,0x2dcb50dc35,0xb511035,0xc42d435,0x324b512435,0x334b513435,0x33cb513c35,0x354b515435,0x35cb515c35,0x3c4b51c435] else (if page<161 then [0x3e4b51e435,0x3f4b51f435,0x3fcb51fc35,0xb711037,0xc42dc37,0x324b712437,0x334b713437,0x33cb713c37,0x354b715437,0x35cb715c37,0x3c4b71c437,0x3e4b71e437,0x3f4b71f437,0x3fcb71fc37,0xc912444,0xc931049] else [0xcd13444,0xcd3104d,0xcf13c44,0xcf3104f,0xd515444,0xd531055,0xd715c44,0xd731057,0xf11c444,0xf131071,0xf91e444,0xf931079,0xfd1f444,0xfd3107d,0xff1fc44,0xff3107f])) else (if page<163 then [0x334c913449,0x33cc913c49,0x354c915449,0x35cc915c49,0x3c4c91c449,0x3e4c91e449,0x3f4c91f449,0x3fcc91fc49,0x33ccd13c4d,0x354cd1544d,0x35ccd15c4d,0x3c4cd1c44d,0x3e4cd1e44d,0x3f4cd1f44d,0x3fccd1fc4d,0x354cf1544f] else (if page<164 then [0x35ccf15c4f,0x3c4cf1c44f,0x3e4cf1e44f,0x3f4cf1f44f,0x3fccf1fc4f,0x35cd515c55,0x3c4d51c455,0x3e4d51e455,0x3f4d51f455,0x3fcd51fc55,0x3c4d71c457,0x3e4d71e457,0x3f4d71f457,0x3fcd71fc57,0x3e4f11e471,0x3f4f11f471] else [0x3fcf11fc71,0x3f4f91f479,0x3fcf91fc79,0x3fcfd1fc7d]))))))))
    let code := pg[k]?.getD 0
    ((List.range 8).foldl (fun (st : Nat × Nat) _ =>
      if st.1 == 0 then st else (st.1 >>> 10, st.2 ||| (1 <<< ((st.1 &&& 1023) - 1)))) (code, 0)).2)

set_option maxRecDepth 65536 in
def idxTree : Idx4 := (.node (.node (.node (.node (.node (.tip 0) (.tip 1) (.tip 0) (.tip 0)) (.node (.tip 11) (.tip 12) (.tip 11) (.tip 11)) (.node (.tip 21) (.tip 22) (.tip 21) (.tip 21)) (.tip 38)) (.node (.node (.tip 39) (.tip 40) (.tip 39) (.tip 39)) (.node (.tip 41) (.tip 42) (.tip 41) (.tip 41)) (.node (.tip 50) (.tip 52) (.tip 50) (.tip 50)) (.tip 53)) (.node (.node (.tip 55) (.tip 61) (.tip 55) (.tip 55)) (.node (.tip 62) (.tip 63) (.tip 62) (.tip 62)) (.tip 64) (.tip 108)) (.node (.node (.tip 113) (.tip 114) (.tip 113) (.tip 113)) (.node (.tip 115) (.tip 116) (.tip 115) (.tip 115)) (.tip 135) (.tip 138))) (.node (.node (.node (.tip 147) (.tip 165) (.tip 147) (.tip 147)) (.node (.tip 166) (.tip 167) (.tip 166) (.tip 166)) (.node (.tip 168) (.tip 169) (.tip 168) (.tip 168)) (.tip 173)) (.node (.node (.tip 174) (.tip 176) (.tip 174) (.tip 174)) (.node (.tip 178) (.tip 201) (.tip 178) (.tip 178)) (.node (.tip 202) (.tip 203) (.tip 202) (.tip 202)) (.tip 204)) (.node (.node (.tip 210) (.tip 211) (.tip 210) (.tip 210)) (.node (.tip 212) (.tip 213) (.tip 212) (.tip 212)) (.tip 214) (.tip 230)) (.node (.node (.tip 233) (.tip 234) (.tip 233) (.tip 233)) (.node (.tip 235) (.tip 244) (.tip 235) (.tip 235)) (.tip 245) (.tip 262))) (.node (.node (.node (.tip 264) (.tip 266) (.tip 264) (.tip 264)) (.node (.tip 299) (.tip 300) (.tip 299) (.tip 299)) (.node (.tip 302) (.tip 319) (.tip 302) (.tip 302)) (.tip 320)) (.node (.node (.tip 332) (.tip 341) (.tip 332) (.tip 332)) (.node (.tip 356) (.tip 358) (.tip 356) (.tip 356)) (.node (.tip 362) (.tip 368) (.tip 362) (.tip 362)) (.tip 370)) (.node (.node (.tip 371) (.tip 377) (.tip 371) (.tip 371)) (.node (.tip 378) (.tip 379) (.tip 378) (.tip 378)) (.tip 380) (.tip 405)) (.node (.node (.tip 422) (.tip 425) (.tip 422) (.tip 422)) (.node (.tip 462) (.tip 476) (.tip 462) (.tip 462)) (.tip 478) (.tip 538))) (.node (.node (.node (.tip 550) (.tip 551) (.tip 550) (.tip 550)) (.node (.tip 554) (.tip 560) (.tip 554) (.tip 554)) (.node (.tip 593) (.tip 627) (.tip 593) (.tip 593)) (.tip 661)) (.node (.node (.tip 662) (.tip 664) (.tip 662) (.tip 662)) (.node (.tip 666) (.tip 668) (.tip 666) (.tip 666)) (.node (.tip 675) (.tip 680) (.tip 675) (.tip 675)) (.tip 681)) (.node (.node (.tip 682) (.tip 684) (.tip 682) (.tip 682)) (.node (.tip 685) (.tip 687) (.tip 685) (.tip 685)) (.tip 688) (.tip 689)) (.node (.node (.tip 701) (.tip 702) (.tip 701) (.tip 701)) (.node (.tip 703) (.tip 709) (.tip 703) (.tip 703)) (.tip 724) (.tip 727)))) (.node (.node (.node (.node (.tip 729) (.tip 730) (.tip 729) (.tip 729)) (.node (.tip 740) (.tip 754) (.tip 740) (.tip 740)) (.node (.tip 755) (.tip 778) (.tip 755) (.tip 755)) (.tip 786)) (.node (.node (.tip 787) (.tip 788) (.tip 787) (.tip 787)) (.node (.tip 789) (.tip 791) (.tip 789) (.tip 789)) (.node (.tip 792) (.tip 793) (.tip 792) (.tip 792)) (.tip 794)) (.node (.node (.tip 795) (.tip 812) (.tip 795) (.tip 795)) (.node (.tip 823) (.tip 841) (.tip 823) (.tip 823)) (.tip 853) (.tip 886)) (.node (.node (.tip 900) (.tip 903) (.tip 900) (.tip 900)) (.node (.tip 904) (.tip 934) (.tip 904) (.tip 904)) (.tip 937) (.tip 939))) (.node (.node (.node (.tip 941) (.tip 942) (.tip 941) (.tip 941)) (.node (.tip 975) (.tip 976) (.tip 975) (.tip 975)) (.node (.tip 984) (.tip 987) (.tip 984) (.tip 984)) (.tip 989)) (.node (.node (.tip 991) (.tip 1019) (.tip 991) (.tip 991)) (.node (.tip 1020) (.tip 1021) (.tip 1020) (.tip 1020)) (.node (.tip 1036) (.tip 1056) (.tip 1036) (.tip 1036)) (.tip 1062)) (.node (.node (.tip 1079) (.tip 1082) (.tip 1079) (.tip 1079)) (.node (.tip 1090) (.tip 1100) (.tip 1090) (.tip 1090)) (.tip 1101) (.tip 1103)) (.node (.node (.tip 1108) (.tip 1141) (.tip 1108) (.tip 1108)) (.node (.tip 1142) (.tip 1143) (.tip 1142) (.tip 1142)) (.tip 1144) (.tip 1162))) (.node (.node (.node (.tip 1164) (.tip 1166) (.tip 1164) (.tip 1164)) (.node (.tip 1168) (.tip 1175) (.tip 1168) (.tip 1168)) (.node (.tip 1181) (.tip 1182) (.tip 1181) (.tip 1181)) (.tip 1183)) (.node (.node (.tip 1184) (.tip 1185) (.tip 1184) (.tip 1184)) (.node (.tip 1186) (.tip 1187) (.tip 1186) (.tip 1186)) (.node (.tip 1188) (.tip 1189) (.tip 1188) (.tip 1188)) (.tip 1191)) (.node (.node (.tip 1192) (.tip 1195) (.tip 1192) (.tip 1192)) (.node (.tip 1199) (.tip 1202) (.tip 1199) (.tip 1199)) (.tip 1209) (.tip 1212)) (.node (.node (.tip 1213) (.tip 1216) (.tip 1213) (.tip 1213)) (.node (.tip 1217) (.tip 1223) (.tip 1217) (.tip 1217)) (.tip 1224) (.tip 1225))) (.node (.node (.node (.tip 1246) (.tip 1253) (.tip 1246) (.tip 1246)) (.node (.tip 1254) (.tip 1255) (.tip 1254) (.tip 1254)) (.node (.tip 1270) (.tip 1271) (.tip 1270) (.tip 1270)) (.tip 1291)) (.node (.node (.tip 1292) (.tip 1295) (.tip 1292) (.tip 1292)) (.node (.tip 1300) (.tip 1327) (.tip 1300) (.tip 1300)) (.tip 1331) (.tip 1332)) (.node (.node (.tip 1334) (.tip 1335) (.tip 1334) (.tip 1334)) (.node (.tip 1336) (.tip 1351) (.tip 1336) (.tip 1336)) (.tip 1352) (.tip 1354)) (.node (.node (.tip 1358) (.tip 1360) (.tip 1358) (.tip 1358)) (.node (.tip 1361) (.tip 1402) (.tip 1361) (.tip 1361)) (.tip 1413) (.tip 1437)))) (.node (.node (.node (.node (.tip 1438) (.tip 1439) (.tip 1438) (.tip 1438)) (.node (.tip 1443) (.tip 1446) (.tip 1443) (.tip 1443)) (.node (.tip 1447) (.tip 1448) (.tip 1447) (.tip 1447)) (.tip 1462)) (.node (.node (.tip 1491) (.tip 1492) (.tip 1491) (.tip 1491)) (.node (.tip 1493) (.tip 1496) (.tip 1493) (.tip 1493)) (.node (.tip 1498) (.tip 1528) (.tip 1498) (.tip 1498)) (.tip 1548)) (.node (.node (.tip 1576) (.tip 1577) (.tip 1576) (.tip 1576)) (.node (.tip 1580) (.tip 1587) (.tip 1580) (.tip 1580)) (.tip 1596) (.tip 1607)) (.node (.node (.tip 1608) (.tip 1627) (.tip 1608) (.tip 1608)) (.node (.tip 1628) (.tip 1666) (.tip 1628) (.tip 1628)) (.tip 1670) (.tip 1671))) (.node (.node (.node (.tip 1673) (.tip 1674) (.tip 1673) (.tip 1673)) (.node (.tip 1675) (.tip 1689) (.tip 1675) (.tip 1675)) (.node (.tip 1691) (.tip 1704) (.tip 1691) (.tip 1691)) (.tip 1705)) (.node (.node (.tip 1706) (.tip 1709) (.tip 1706) (.tip 1706)) (.node (.tip 1711) (.tip 1712) (.tip 1711) (.tip 1711)) (.node (.tip 1713) (.tip 1714) (.tip 1713) (.tip 1713)) (.tip 1715)) (.node (.node (.tip 1718) (.tip 1720) (.tip 1718) (.tip 1718)) (.node (.tip 1722) (.tip 1724) (.tip 1722) (.tip 1722)) (.tip 1725) (.tip 1726)) (.node (.node (.tip 1832) (.tip 1933) (.tip 1832) (.tip 1832)) (.node (.tip 1939) (.tip 1942) (.tip 1939) (.tip 1939)) (.tip 2012) (.tip 2032))) (.node (.node (.node (.tip 2034) (.tip 2050) (.tip 2034) (.tip 2034)) (.node (.tip 2052) (.tip 2053) (.tip 2052) (.tip 2052)) (.node (.tip 2054) (.tip 2056) (.tip 2054) (.tip 2054)) (.tip 2057)) (.node (.node (.tip 2058) (.tip 2059) (.tip 2058) (.tip 2058)) (.node (.tip 2060) (.tip 2061) (.tip 2060) (.tip 2060)) (.node (.tip 2062) (.tip 2063) (.tip 2062) (.tip 2062)) (.tip 2064)) (.node (.node (.tip 2065) (.tip 2067) (.tip 2065) (.tip 2065)) (.node (.tip 2087) (.tip 2093) (.tip 2087) (.tip 2087)) (.tip 2097) (.tip 2098)) (.node (.node (.tip 2099) (.tip 2100) (.tip 2099) (.tip 2099)) (.node (.tip 2101) (.tip 2102) (.tip 2101) (.tip 2101)) (.tip 2106) (.tip 2107))) (.node (.node (.node (.tip 2115) (.tip 2116) (.tip 2115) (.tip 2115)) (.node (.tip 2117) (.tip 2118) (.tip 2117) (.tip 2117)) (.node (.tip 2119) (.tip 2120) (.tip 2119) (.tip 2119)) (.tip 2122)) (.node (.node (.tip 2123) (.tip 2124) (.tip 2123) (.tip 2123)) (.node (.tip 2135) (.tip 2140) (.tip 2135) (.tip 2135)) (.tip 2141) (.tip 2142)) (.node (.node (.tip 2152) (.tip 2153) (.tip 2152) (.tip 2152)) (.node (.tip 2154) (.tip 2158) (.tip 2154) (.tip 2154)) (.tip 2160) (.tip 2170)) (.node (.node (.tip 2172) (.tip 2178) (.tip 2172) (.tip 2172)) (.node (.tip 2181) (.tip 2186) (.tip 2181) (.tip 2181)) (.tip 2190) (.tip 2211)))) (.node (.node (.node (.node (.tip 2212) (.tip 2213) (.tip 2212) (.tip 2212)) (.node (.tip 2217) (.tip 2223) (.tip 2217) (.tip 2217)) (.node (.tip 2224) (.tip 2225) (.tip 2224) (.tip 2224)) (.tip 2229)) (.node (.node (.tip 2230) (.tip 2231) (.tip 2230) (.tip 2230)) (.node (.tip 2233) (.tip 2235) (.tip 2233) (.tip 2233)) (.node (.tip 2240) (.tip 2245) (.tip 2240) (.tip 2240)) (.tip 2247)) (.node (.node (.tip 2256) (.tip 2259) (.tip 2256) (.tip 2256)) (.node (.tip 2265) (.tip 2268) (.tip 2265) (.tip 2265)) (.tip 2273) (.tip 2298)) (.node (.node (.tip 2299) (.tip 2301) (.tip 2299) (.tip 2299)) (.node (.tip 2305) (.tip 2306) (.tip 2305) (.tip 2305)) (.tip 2319) (.tip 2322))) (.node (.node (.node (.tip 2328) (.tip 2358) (.tip 2328) (.tip 2328)) (.node (.tip 2359) (.tip 2369) (.tip 2359) (.tip 2359)) (.node (.tip 2370) (.tip 2371) (.tip 2370) (.tip 2370)) (.tip 2373)) (.node (.node (.tip 2375) (.tip 2376) (.tip 2375) (.tip 2375)) (.node (.tip 2379) (.tip 2380) (.tip 2379) (.tip 2379)) (.node (.tip 2382) (.tip 2388) (.tip 2382) (.tip 2382)) (.tip 2394)) (.node (.node (.tip 2395) (.tip 2396) (.tip 2395) (.tip 2395)) (.node (.tip 2400) (.tip 2401) (.tip 2400) (.tip 2400)) (.tip 2403) (.tip 2404)) (.node (.node (.tip 2405) (.tip 2406) (.tip 2405) (.tip 2405)) (.node (.tip 2407) (.tip 2408) (.tip 2407) (.tip 2407)) (.tip 2412) (.tip 2415))) (.node (.node (.node (.tip 2416) (.tip 2420) (.tip 2416) (.tip 2416)) (.node (.tip 2425) (.tip 2428) (.tip 2425) (.tip 2425)) (.node (.tip 2430) (.tip 2431) (.tip 2430) (.tip 2430)) (.tip 2432)) (.node (.node (.tip 2434) (.tip 2436) (.tip 2434) (.tip 2434)) (.node (.tip 2438) (.tip 2446) (.tip 2438) (.tip 2438)) (.node (.tip 2450) (.tip 2451) (.tip 2450) (.tip 2450)) (.tip 2452)) (.node (.node (.tip 2457) (.tip 2458) (.tip 2457) (.tip 2457)) (.node (.tip 2460) (.tip 2464) (.tip 2460) (.tip 2460)) (.tip 2468) (.tip 2472)) (.node (.node (.tip 2476) (.tip 2498) (.tip 2476) (.tip 2476)) (.node (.tip 2499) (.tip 2504) (.tip 2499) (.tip 2499)) (.tip 2507) (.tip 2519))) (.node (.node (.node (.tip 2523) (.tip 2538) (.tip 2523) (.tip 2523)) (.node (.tip 2543) (.tip 2552) (.tip 2543) (.tip 2543)) (.node (.tip 2553) (.tip 2554) (.tip 2553) (.tip 2553)) (.tip 2555)) (.node (.node (.tip 2556) (.tip 2558) (.tip 2556) (.tip 2556)) (.node (.tip 2560) (.tip 2562) (.tip 2560) (.tip 2560)) (.tip 2574) (.tip 2575)) (.node (.node (.tip 2576) (.tip 2578) (.tip 2576) (.tip 2576)) (.node (.tip 2579) (.tip 2580) (.tip 2579) (.tip 2579)) (.tip 2582) (.tip 2586)) (.node (.node (.tip 2587) (.tip 2591) (.tip 2587) (.tip 2587)) (.node (.tip 2592) (.tip 2593) (.tip 2592) (.tip 2592)) (.tip 2594) (.tip 2597)))))

def s0 : Store4 := build4 bankFn idxTree

set_option maxRecDepth 65536 in
theorem idx_ok : allLt 2628 idxTree = true := by decide +kernel

set_option maxRecDepth 65536 in
def p0 : Prog := (q (q (q (pg 4 0x40a1edc3db00a50f6e096810287b30f640d943d9855a0a0a1ebc3d703650f5e056828287ab0f540d943d5845a0a0a1e9c2a503e50f4605281f2879f08940f943cd804a07ca1e5c07b03e50f260ed81f2878f056c0f943c585b607ca1e1c23b03e50f0601d81f2877f066c0f943bd863607ca1ddc11b03e50ee614d81f2876f026c0f943b5843607ca1d9c01b03e50ec61798052875f03cc02943ad84e6014a1d5c07300a50ea60e98052874f054c02943a585a606ca1d1c0d303650e8612981b2873f05ac088439d85d604421cdc0eb02210e661358110872f010c1004395834608021c9c32304010e460918200871f0a8c000438d814600021c5c22300010e260c18102870f0c0c081438585f204421c1c0f902210e0613c811086ff01e4088437d82a208021bdc2d104010de6068820086ef09441004375856204421b9c0b102210dc6118811086df00c4088436d832204421b5c31102210da6164820086cf03241004365849208021b1c04904010d86170820086bf0384100435d84c208021adc06104010d660a0820086af0b041004355818208021a9c24104010d460208000869f0684000434d864200021a5c12100010d261508200868f02841004345844208021a1c02104010d060c08200867f0404100433d8502080219dc0810001) (q (pg 4 0xad40c3444b80b607fa224c195031d111e223833e888f08d401a444586d211161cb80aa888706541634441832a0c9a21fc235087f06741b7443d80aa089a21dc243038510e611a8126886f0ad40e3442f885e07b221ac405086b102c01b4433866a0972218c40303e110be0268214885b065417e442b88560a52215c2cd00d910a61998052884f04cc02944258566014a211c0b300a510861198052883f00cc029441d8326014a20dc31300a510660898052882f0a4c0d944158126014a209c21300a510460098052881f07ac029440d80d606ca205c02b036510260c581b2880f0c2c0d94405821606ca1cbc39703e50e561ca81f287270e4c0f94391872207ca1c7c38f02e50e361c6817287170e2c0b9440381060a0a200c20302050ffe001810287fb07e408143fb82f2040a1fcc1d902050fde0ac810287eb0b6408143f381b2040a1f8c25902050fbe02c810287db06e408143eb8672040a1f4c13905050f9e14c828286fb0df40f9437b86f607ca1bcc37903e50dde1bb81f287cb0f9408143e580a2014a1f1c3e302050f8e0d8805287c30f8408143e18662014a1b4c36902210d9e1b3811086cb0d94088436386c604421b0c36102210d7e1af811086bb0d74088435b86b604421efc3df00a50f7e0d6810287bb0f7402943dd865a) (pg 4 0xad423d433f826a0cfa23dc0b5067d0d5e1f2835688f3015423cc1b5067d11de19a827486af0d5c194443787c610de1f78437886e0ec221bc437012111d61f281a888e7015407a447186120e2e1f28328871b095417a43a387c60e8e1fa8090874b0e941d1438f80e202e21d0c2b500b911be166816c88db0f8c14843a3874611b6236829e88db0fa423643a387c60e8e15c83a3874611be23783a187420b7a1d0c0e905210e8e1d183a187420e3e1f1838f871e0e361c6838b871611c6237847188e20a42238c471012111c60a4847182d211c6108847188e204aa238c47102bd11c6238826c88e311c40254471849a03b2237c2f708df015c237c2cf08df008c237c46f003911be237809c88df0654237c2b508df0c54237c07508df1014237c40708df102c237c46f04bd11be237805e88df11bc08b446f88de0ca2237c46f035111be044846f82c20cfa236c46d03bd11b606d846d881204fa235c211047d11a61ec846982f60432233c35f08cf0dec0b844658826027a231c335004d10de21b809c88c3015408e445f84aa0c7222ec2b50139116e1e282fa88a7114c177445984aa051a1efc3df0389115e0fe838888ab107c22ac2c30595114e1b0845388a605ba229c41f08a70b0c1454451819a0052227c23501f9112e12d844a889b))) (q (q (pg 4 0x621c0c38108cd0d2e1a5834d869a092a26dc3ef09b7004425744d987c613661fa845689af0e4c26bc3910385135622e846c89a703a4236449186a612461b9849089a30ffc22b44cf842212ba1bdc1e108e91106220815488fb0f6c23e44a987f212ba258c36109610e5e1cb84a8894f0d84253435f86be0dea1bec36706f90ee619a83b8867f0cd419f44cd866a041a265c3350279132615a8286898f0ad404344c5856a0af2261c055060d130602a81f4897f065402344bd832a029a19dc1cd067512ee0b3827a8773039c1dc44b985ce0ee21d8c267076112de03383b08713081c1c44493817a124a1b7c23d06dd0cee0a6833a88ff0f8c23f4469880611a225ac391018512ce1bb81d089630e5403144af87c60242256c3db005912ae1ad800889530da411544a7872a098a252c3db0319128e1ed830c87b30f640c2437b86f60bc21bec37d02310f561ea828c87af0f5c0a244a187ba079224fc3dd041912761f282a889370f94094449987ba003224bc3dd011912561b182e889270f84098449186ba00a2247c35d045112361ae80a889170e4c0a1445386ba114a244c40f09131054243c03d06dd0e3e1f6838e88fb031423e4485800e0e22241c1cd05d912060e383b088ff11fc048447f88b2072a22cc459063911f6210802c88f7) (pg 4 0xe06102838089d7104c275c4eb09d913ae04484ea89df0d042364447888e07521a9c3e508ad0f0e1e1828486e70dcc1a9c3530919119e26d847a87970f2c078442988521202214c42908ad12262448480883b00bc20ec41d0901107620e8456883b0b94251436186c209ba21cc40505ad0d861ad836186c210e621c849a8873104c21cc43903a910e621c81e2877b0ef420ec347096510a6214841d883a0e72270c4e109011386270845687970ef42594385870a12921c2c38507970f2c23344ed87ca13b6276848089db13b41d844ed89da11ea276c38d09b913ae1f284eb89d60ec2275c38d071513a6239838a870305741c0c07d07030e041c444e787f60df21f8c3f109cf0ff41c4445b851e116e0f3845a878b0f1424c43c5878a125a22dc45b0931116e22d849686770e7422b4419881e106620c848086ef0fb41bbc07101e10de61bc837786ee03c21d2c3a50675139620084e587f60dba271c16509c71004271c3fb09c7138c24044e38832138e211848689c3108c1cec401073b0fec24343c784ca12e225ec4bd03a912f621c84bd897a055225ec4bd078f0f1c0b143c7878e002a1e3c3c70739126e1ae849b86b6126a26fc27f09bf01dc26fc01f09bf085c23d44dd82c211d2253c20907150e761ce84a6869b01c410c43818702)) (q (pg 4 0xdf21cdc3f509a90cee1ee833a89130f7424444e387ba138a20cc3dd08310fc61ee83f089a30f7426844bd874e12f224ec0f709390f3e1e7839a89a70fcc269443187ce10c60bd8430893b06dc24ec11f08f50e6e065839a88d3105c234435b882612021cbc0db016d11de23b8474899f0fbc267435786ae122a1eac48b0385124e0f48492870301f41c0c3e507030c241c0c381013110be21783d489bb101c26ec4dd00dd13761ee84dd8382137619784dd825e137606784dd880a137626e80ee89bb102c26ec4dd015d137626e839787ca0e5e1f8839788120e5e1cb814e872f036c1cbc39703dd10de21b846c886f09a4233441f883e10de108843686870d0c1bb439787d2013a265c47709970dec26544bf888612fe25f8397874e0e5e1cb82ca872f0e5c0e544ad889a12b625684d4895b0d240e1434f869e05fa275c3dd09d50d3e19281fe872f0f3c1cb435186a20d3e1a7824a89d301a4274c3f309a9137623984dd89ba13a226ec4dd095b022423c43c98792128a1e4c3c909590f2e239847486ab11742574445888a12da222c41b088b109c1b7444786e2111e0e48447888e11d21cdc39b0889132e23b84cb89960d56219835589ba0d561aa838a86ab0d5419f435586aa0f2a1aec35d06b70d6c24e437d874e10a21bfc37f06f9) (pg 4 0x132608484c987ca13261f684c9849e13260db84c9899213aa257c409063d11660d2846887a709141e9c3d304710f4e1e9845988b2052a22cc459095d0ece1d9830487670ecc08243d180e20f421b5c36b043d0dae08f836b81ee0dae127836b836e0dae1b5834286d70dac1c7436b87420dae1b5837686d700441b5c36b08f50d0e1f6834386aa0d0e1a1844686870d0c10f4343823e0d0e07b8343849e0d0e0db834380ea0d0e1a184748687129c1a1c34306fb0a741d1438f871e111a1c7c38f043d0e3e03a838f88e20cfe202803e868710cc1a1c343067d0f461e8838e87a30f4401c444788160a5a1d2c461095d13ae08f84eb81ee13ae12784eb836e13ae20284eb880e13ae275803e878f0f241e3c3c7094513ae275819e89bb13741d2436b868e0e6a245c0db017d0eb623083ac88ab021422a43918722122e1c9848b88c6070a22ac39508ab0e4c22ac42501150da61b4845586ca115221bc45d086d11fe108847f818a11fa256c26908d90f3e1e783de879f0f3c19544c988360cea1d6c4ef08f10ebe1d783ad875a115a1e0c3c108f50f061e084c887830f0425644c98992122e245847a8917122c25644e1883213821b6c36d06d5138e1c384e2893b093c24e44e187ba1382214c3dd085110761ee841c86d70dac22343a98752)))) (q (q (q (pg 4 0x13221a3c45d068f0d1c2454347868e0daa1a3c3470907120c15f4483890611aa241c1a50907120c1e3448389060d4613b8351866e0d46180835186a213721a8c41706a310341a8c35106970d2c215c42b086110ae2158468868f0d1c2574347868e12721a3c34708d50d1e0d58347867a0d1e1ed8347868e13221a3c3e3068f0e841a3c3ed068f047c1a3c0f7068f093c1a3c1b7068f0d1c1aa4347868e13521a3c1e9068f0d041a3c1c9068f0d1c1c6c40b071b0e3414b438d871a11d21c6c477071b0e34078438d871a0f021c6c38d03a90e361c68399845e0e661cc8484873306641ccc42507330e641d843998732128a1ccc39907070e0c21f449d893a132224ec45d091511ae23584c888d7117423543c7878e12ba245c48b0939122e00883a288d711ac1d143c7878e122a1e3c3c709910f1e1f683c7878e0d521e3c3c708d50f1e08a83c7878e0daa1e3c40b078f0f1c14b43c7878e111e22c82be878f047c1e3c24f078f06dc1e3c0f7078f0fb41e3c3c709910f1e1e38354878f0f1c26a43c788ba0f1e26d83c7878e11ea1e3c347078f0e841e3c3c701e10f1e0cc83c789de0f1e23b83c7845e0f1e20283c7878e00fa1e3c3cb078f06ec1e3c2bb078f10941e3433f808a0f1a264c4c9067d13262648446899301d4264c4c90715) (pg 4 0x105e20b842f834a10be206842f885e125a217c42f093d10be092842f80ca10be21783d68937126c25fc3e3097f106425fc211097f0f7425fc4bf083d12fe16184be890f106c243c427090d129621284a487030f941c0c3ed07030f741c0c07107030e04238438188e60e061c0838887030ffc1c0445389360f061f783c0875f0fbc1d7448587de121224dc45d099d11160c48492882b105422244418882126a220c44108a50fae1f583b787fa0d4a1dac3b5076d0f4e10883d287b709f41ed44cd884e13321dbc3b7067d0f4e1f783d287b705f41ed43a587ea0e9221bc3ef086d0eae1d583a886b70f741ad43d187da0f42210c421079303141e4c3c908f90f261e4847e87930f241e144df88de0f621f9c3f309bf0ff426f437f881602da1e5c0db03ad0f5620280de894b0394252c1fb0949119e20582ae89d31174274c4e908cd0dbe092831889bf0f7426fc3e309bf137c22b44df88ba137e27484df89b6137a20ac41506df103c1b744cd8212124a1f0c3e1099b109c25b43c188ba0f0626d83c088c7106c25b4345868a13ba1a2c34508c7118c14e446388c6133626683d4875b0eb41e543db87b60dfe1bf80b886ff0dfc1c4437f86fe00e21bfc04506fd12fe20884be887710ec24a4347868e12be25780be895f036c2574347868e)) (q (pg 4 0xe960f483a5874a124a1d2c3a507b70f6c24743db84e20f6a1c2c3e3070b13441c2c02f070b07741c2c2dd070b0eac1c2c3850889129601784a58376129615d84a5884a12962528444876b12941dac425076b0ed425c444587c611161ee8445888a1202222c40f088b111419d4445888a1072222c1e9088b0114222c3a50971136621a84d989b2111226cc40b062d10d62058096888b10bc222442f89d210ba222c44508690f460be83d184fa0f461f183d187ba0f4603883d187a213621e8c3d109cf0fc4273c4e70071111622283f387d20fce1f98346888b111424dc49b08070a3c201c0bb08070fd4201c40308c9100e201841b8836125a20dc3a70837106c213c427073b0e7426fc3e709bf05ec26fc40b09bf137c11b44df89be116226fc4df082d137e26f829489bf03ec26f449787c6125e1ee8497892e120224bc497075d11961f1846587ba1196232834d869a12021a6c41b069b109c19d4465880e1192222c3e3088b0f74222c44509b10e16002838489670ff4259c3ff09650e161c2834c892f0ff4217c3e9068d122603a848987c61226244833a89130a241c544cd87c613362668489891210ba244c489073912261fd848988361222217c3e3085f0f7422b449b893610be00e84ce888b0fec222c401088b121c222c4450911) (pg 4 0x129e15d84a784b6129e1f184a787ba129e06a84a785aa129e03a84a785ba129e15384a7801e129e01784a786ba129e2538474894f129c1c544a7894e1336266837386e6117e22f83a288bf117c14e445f88be007222fc46108bf117c219c43307230e44216c42d09a30de4268c4d107e30fc422b43f187e20d7e1fd835f88020d7e265835f86be108621084aa88430cf4210c42106891086210848c8843108420cc41909c7138c27044e389c6108e21183b3876612c625884bb85ca12ee25d83d387a60ee2266c075099b0d7426644a780ea129e2538474894f0d74253c0d5094f0f8c253c3dd094f0e04253c4a706a5129e253843d887a122221ec4d1087b0ff421ec401087b106421ec345087b10f4255443d887a12ca21ec43d09831304261c4610987130c1abc35708d90d5e1ab843a896706f4259c0dd096712cc1bb446788ce10be2178434885f0fd4217c3a1085f0de4217c42f086910be226842f89ae10ba21ac43509b110d616a8435834e10d621a8395872a12921cac391072b0a741cac39507450e561ca83d4872b0e541c9c39308ab1154212c4250923124414544a5894a1362252c3f5094b12941c2c2bb070b06ec1c2c38507570b541d5c3e307570f741d5c3ab081f103c214440f881e115a207c40f074b0ff41d2c3a50675))) (q (q (pg 4 0x12521f6c0db07db0d941f6c3ed07950fb61f6837e87db0fb41b6c01706db07dc1b6437f86ca0dfa1e5c36507970fbc1e5c3cb072d0f2e1e584a6872f0d941cbc40b072d0fae1ee83ea870f0f741c3c38707f70fec200c401090f121c240436586ca11321b2c3f506cb0d941e8c3d107450f4622e83d188c20f461e88449889204da224c4490039112622484438886113e227821c889f113c1b3c0bb06cf0aec1b3c1bb06cf0d9c21c436784ae0d9e1b3836386c60da615b836986d20ed61da840d881a055a206c40d00ed10362068451834a1146228845888a3114404a445187d2114622883fd87fa0d1a1fec3fd07ad0ff61fe836e889b0fd4226c44d08cd11360dd844d8576113605d844d889a129a226c44d09af117426bc3a109af135c267c4cf06f30de41c0c38108e711cc1e04473880a0bba1c0c44d0703135c1c0c20b07030e04239c47306d911ce239835c88e711cc220447388e606ba239c47302a911ce23983e787ce11be224846f876a11be237821688df05ec237c46f08b111be237829488df11bc1b0c40706c30d841ec436181f60d821b6c45d06db136c1b6c44d06db135c1b6c36d08d90db61b684ef89de0e8a277c1e909df0f8c277c3dd09df13bc23d44ef875a13be277847788ee0e261c4841487130fec1c444a78376) (pg 4 0x1174269c4d308f5134e269835986b20e82263c4c706930d241ddc3bb09690e861fa83a18742131626280f088f711ec1de446188c20ef221bc43707790d061558340874f0e9c1de44d389a60ef225ac2ab09690f7e19283bc877f0efc1ef441188220ef2225c3e9089511ee22e847a88c31184256c4ad079d0ef61b283bd881205fa262c4c5077b0ef41cd435986b20e8a24cc36505fd11ee256847a879b0fa40ff43c5811e0f1618783c5878a0f7a1e2c3c5079b0f3424c43cd879a12e21e7c3cf09b50fb61e783ec886f0f3c21b44cb879e132a23dc3cf08f512e61e784b8875b0f3c1d643cf86ca0f3e20481be874f0e9c1e7448587c61212231c3e508c50eb61d6833c89b70eb426d43cb875a0f2a1f6c3ad07d910de1d6843689970eb426544e5875a139223dc3ad08f50eb61b283ad8812073a19ec33d07590cf619e84db88c2136e26d847887f30fe423643cb87960e1a1f6c3cb07db0fb427443ad87da0eb61e583ac886f0f2c21bc3ed086d132e1e584cb87da132a272c3cb09c911e61f68479879611e223dc3cb08f70fb423d44b987da12e21e5c3650797102406b43cf87f20f3a1f6c40907db0d940bb436586ca0fb21b2c0db06cb0d940eb43ed81b60fb61b283ed87da0f2a1f6c07f07db07dc1f6c01707db0fb422943418682)) (q (pg 4 0x1026204836586ca101e2038196880f0d94203c40707db10241f6c3ed01fd0fb61f683e987d20d1a1f4c3e90827104c1eec3dd07eb10241fac3f509970fb4265c4cb07cb0a741f2c17507cb0f9422543e587ca0dc61b881fe86e30dc41fc437186e212da1b8c371098f131c23a44c7898e01d2263c4c707c30f8425e444b8812112e1f6844b88960d1a225c44b0799112e204844b8276112e162844b88960fbe1f7845d88ba0d3e1a78436869f038c1a7c34f082310441e5c3cb08b50f2e1e58405880a1262225c40908950fbe1f683ef87de0d1a1f7c40907df0fbc1e643ef87de0ffa21bc409086f0fb421bc437068d10de21b83cc886f102421bc43707bf11741efc3ed07bf0f7c07f4437881210de21b80fe886f10dc1bd4437886e01d2225c3ed0897112c1a343e187ba0f861f0846388c61396272848487bf0f7c1d3c075074f0fd41d3c3e5074f132c1d3c3a706b50e9e1d383e2874f0e9c23a43a7848e0e9e06383a7841e0e9e17183a687db0fb41f543ff88220ffe1ef83ff87fe0fde1fb83be86e30dc41a043ef87de11821f1c41307c70f741f1c3f507c70f8c1d6c4cb075b0eb41bac29d06eb043c1bac375096d0dd61ba83be86eb0dd4254437586ea12821bac375073f0e7c27243bf811e0efe09d83bf877e0f1222ec3f508bb) (pg 0 0x816)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem bank_eval_ok : (runProg 5 (evenMask 5) (s0, get4 s0 0) p0).2 = 14474024958262941678463467411251327607644662399765538369514222710446620672000 := by decide +kernel

end ZH5BoolLeaf

open ReplayFast ZH5BoolLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  have hb : Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.zh5BankH1 = bankFn := Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.zh5BankH1
  have hs0 : Good4 f s0 := by
    unfold s0
    rw [← hb]
    exact good4_build4 hf idxTree idx_ok
  have res : Sat f 14474024958262941678463467411251327607644662399765538369514222710446620672000 := finish_target 5 5 hs0 p0 bank_eval_ok
  obtain ⟨k, hk, hok⟩ := res
  have hlo : k < 254 := by
    by_contra! hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 14474024958262941678463467411251327607644662399765538369514222710446620672000 < 2^254 by decide +kernel) (Nat.pow_le_pow_right (by decide) hge))] at hk
    contradiction
  have hc := (show ∀ z : Fin 254, (14474024958262941678463467411251327607644662399765538369514222710446620672000 : Nat).testBit z.val = true → z.val = 57 ∨ z.val = 81 ∨ z.val = 113 ∨ z.val = 136 ∨ z.val = 153 ∨ z.val = 169 ∨ z.val = 176 ∨ z.val = 183 ∨ z.val = 190 ∨ z.val = 208 ∨ z.val = 216 ∨ z.val = 233 ∨ z.val = 253 by decide +kernel) ⟨k, hlo⟩ hk
  dsimp only at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
  · rw [h0] at hok; exact Bool.noConfusion (j2.symm.trans hok)
  · rw [h1] at hok; exact Bool.noConfusion (j12.symm.trans hok)
  · rw [h2] at hok; exact Bool.noConfusion (j8.symm.trans hok)
  · rw [h3] at hok; exact Bool.noConfusion (j6.symm.trans hok)
  · rw [h4] at hok; exact Bool.noConfusion (j3.symm.trans hok)
  · rw [h5] at hok; exact Bool.noConfusion (j0.symm.trans hok)
  · rw [h6] at hok; exact Bool.noConfusion (j9.symm.trans hok)
  · rw [h7] at hok; exact Bool.noConfusion (j7.symm.trans hok)
  · rw [h8] at hok; exact Bool.noConfusion (j11.symm.trans hok)
  · rw [h9] at hok; exact Bool.noConfusion (j5.symm.trans hok)
  · rw [h10] at hok; exact Bool.noConfusion (j4.symm.trans hok)
  · rw [h11] at hok; exact Bool.noConfusion (j1.symm.trans hok)
  · rw [h12] at hok; exact Bool.noConfusion (j10.symm.trans hok)
