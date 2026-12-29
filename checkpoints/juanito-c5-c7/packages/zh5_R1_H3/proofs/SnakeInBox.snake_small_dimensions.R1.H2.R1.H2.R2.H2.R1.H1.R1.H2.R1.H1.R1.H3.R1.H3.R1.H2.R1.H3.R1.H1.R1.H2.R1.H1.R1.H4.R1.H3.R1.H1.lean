import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
    let pg : List Nat := (if page<79 then (if page<39 then (if page<19 then (if page<9 then (if page<4 then (if page<2 then (if page<1 then [0x3,0x83,0x801804,0xc01804,0x1401804,0x2401804,0x4401804,0xc02004,0x1402004,0x2402004,0x4402004,0x40c4308c1302c0701404,0x8821884,0x8c21884,0x9421884,0xa421884] else [0xc421884,0x8c22084,0x9422084,0xa422084,0xc422084,0x60cc328c9322c8721484,0x21806,0x380a01804,0x580a01804,0x980a01804,0x1180a01804,0x580e01804,0x980e01804,0x1180e01804,0x981601804,0x1181601804]) else (if page<3 then [0x1182601804,0x105114250540d02406,0x2388a21884,0x2588a21884,0x2988a21884,0x3188a21884,0x2588e21884,0x2988e21884,0x3188e21884,0x2989621884,0x3189621884,0x318a621884,0x185314a52548d22486,0x22008,0x400a02004,0x600a02004] else [0xa00a02004,0x1200a02004,0x601002004,0xa01002004,0x1201002004,0xa01802004,0x1201802004,0x1202802004,0x10711c2705c0f02408,0x2408a22084,0x2608a22084,0x2a08a22084,0x3208a22084,0x2609022084,0x2a09022084,0x3209022084])) else (if page<6 then (if page<5 then [0x2a09822084,0x3209822084,0x320a822084,0x18731ca725c8f22488,0x2280a,0x681202808,0xa81202808,0x1281202808,0xa81a02808,0x1281a02808,0x1282a02808,0x681202806,0xa81202806,0x1281202806,0xa81a02806,0x1281a02806] else [0x1282a02806,0xa81a0480a,0x1281a0480a,0x1282a0480a,0x1282a0680a,0x1090a4190440a01c05,0x109124190440a01c05,0x109124290440a01c05,0x109124290640a01c05,0x109124290641102807,0x109124290641102805,0x2689222888,0x3289222888,0x3289a22888,0x2689222886,0x3289222886]) else (if page<7 then [0x3289a22886,0x3289a2488a,0x1892a4992448a21c85,0x189324992448a21c85,0x189324a92448a21c85,0x189324a92648a21c85,0x189324a92649122887,0x189324a92649122885,0x2300c,0x700e03004,0x701003004,0xb01c03004,0x1301c03004,0x2708e23084,0x2709023084,0x2b09c23084] else (if page<8 then [0x3309c23084,0x2380e,0x781203806,0xb81203806,0x1381203806,0xb81e0480e,0x1381e0480e,0x1382e0480e,0xb81e03806,0x1381e03806,0x1382e03806,0x1382e0780e,0x10d0b41d0440e02c05,0x10d1341d0440e02c05,0x10d1342d0440e02c05,0x10d1342d074110380b] else [0x10d1342d0740e02c05,0x2789223886,0x2b89223886,0x3389223886,0x3389e2488e,0x338ae2488e,0x3389e23886,0x338ae23886,0x338ae2788e,0x18d2b49d2448e22c85,0x18d3349d2448e22c85,0x18d334ad2448e22c85,0x18d334ad274912388b,0x18d334ad2748e22c85,0x24010,0x801204008])))) else (if page<14 then (if page<11 then (if page<10 then [0xc01204008,0x1401204008,0xc02004810,0x1402004810,0x1403004810,0xc02004008,0x1402004008,0x1403004008,0x1403008010,0x10f0bc1f0441002c07,0x10f13c1f0441002c07,0x10f13c2f0441002c07,0x10f13c2f07c110400b,0x10f13c2f07c1002c07,0x2809224088,0x2c09224088] else [0x3409224088,0x340a024890,0x340b024890,0x2c0a024088,0x340a024088,0x340b024088,0x340b028090,0x18f2bc9f2449022c87,0x18f33c9f2449022c87,0x18f33caf2449022c87,0x18f33caf27c912408b,0x18f33caf27c9022c87,0x24812,0x48100380a,0x148120400e,0x148120400a]) else (if page<12 then [0x1483204810,0x148120380a,0x1110c4210480f03409,0x111144210480f03409,0x111144310841203c0d,0x111144310841203c09,0x111144310841203409,0x248902388a,0x2c8922408e,0x2c8922408a,0x348b224890,0x2c8922388a,0x348b22488e,0x348b22488a,0x191344a12488f23489,0x25014] else (if page<13 then [0x701605004,0x701805004,0xd01c05004,0x1501c05004,0x2709625084,0x2709825084,0x2d09c25084,0x3509c25084,0x25816,0x781a05806,0xd81e06816,0x1581e06816,0xd81a05806,0x1581a05806,0x1583606816,0xd81e05806] else [0x1581e05806,0x1583607816,0x1583605806,0x1150d41d0641604c05,0x1151541d0641604c05,0x115154350741905813,0x115154350641604c05,0x115154350741604c05,0x2789a25886,0x2d89e26896,0x3589e26896,0x2d89a25886,0x3589a25886,0x358b626896,0x2d89e25886,0x3589e25886]))) else (if page<16 then (if page<15 then [0x358b627896,0x358b625886,0x1952d49d2649624c85,0x1953549d2649624c85,0x195354b52749624c85,0x26018,0x801a06008,0xe02006818,0x1602006818,0xe01a06008,0x1601a06008,0x1603806818,0xe02006008,0x1602006008,0x1603808018,0x1603806008] else [0x1170dc1f0641804c07,0x11715c1f0641804c07,0x11715c3707c1906013,0x11715c370641804c07,0x11715c3707c1804c07,0x2809a26088,0x2e0a026898,0x360a026898,0x2e09a26088,0x3609a26088,0x360b826898,0x2e0a026088,0x360a026088,0x360b828098,0x360b826088,0x1972dc9f2649824c87]) else (if page<17 then [0x19735c9f2649824c87,0x19735cb727c9824c87,0x2681a,0x68180580a,0xe81a06016,0x1681a06016,0x1681a0600a,0x1683a06818,0x1681a0580a,0x1683a0680a,0x1190e4210681705409,0x119164210681705409,0x119164390841a05c15,0x119164390841a05c09,0x119164390841a05409,0x268982588a] else (if page<18 then [0x2e89a26096,0x2e89a2588a,0x1992e4a12689725489,0x199364a12689725489,0x199364b92849a25c95,0x199364b92849a25c89,0x199364b92849a25489,0x1b,0x9b,0x200781c,0x1e07014,0x1e0700c,0x3c0781c,0x5c0781c,0x2007014,0x200700c] else [0x3c0801c,0x5c0801c,0x3c07014,0x5c07014,0x3c0700c,0x5c0700c,0x5c0f01c,0x46c5b0ec1f0741c04c0b,0xa02789c,0x9e27094,0x9e2708c,0xbc2789c,0xdc2789c,0xa027094,0xa02708c,0xbc2809c]))))) else (if page<29 then (if page<24 then (if page<21 then (if page<20 then [0xdc2809c,0xbc27094,0xdc27094,0xbc2708c,0xdc2708c,0xdc2f09c,0x66cdb2ec9f2749c24c8b,0x2781e,0x781c0580e,0xf81e07016,0x1781e07016,0xf81e0700e,0x1781e0700e,0x1783e0781c,0x11d1743d0841e0540d,0x2789c2588e] else [0x2f89e27096,0x3789e27096,0x3789e2708e,0x19d374bd2849e2548d,0x28020,0x801c06010,0x1002007018,0x1802007018,0x1002007010,0x1802007010,0x180400801c,0x11f17c3f0842005c0f,0x2809c26090,0x300a027098,0x380a027098,0x300a027090]) else (if page<22 then [0x380a027090,0x380c02809c,0x19f37cbf284a025c8f,0x28822,0x1884208820,0x188420881e,0x188420881a,0x1884208812,0x388c2288a0,0x388c22889e,0x388c22889a,0x388c228892,0x29024,0x1902609004,0x1902809004,0x1902c09004] else (if page<23 then [0x1903409004,0x390a629084,0x390a829084,0x390ac29084,0x390b429084,0x29826,0xd82e0a826,0xb82a09806,0x1982e0a826,0xd82a09806,0x198360a826,0x1982a09806,0xd82e09806,0x198360b826,0x1982e09806,0x1983609806] else [0x125194350b42909823,0x1251942d0a42608c05,0x125194350a42608c05,0x125194350b42608c05,0x2d8ae29886,0x398b62b8a6,0x398ae29886,0x398b629886,0x1a52d4ad2a4a628c85,0x1a5394b52b4a9298a3,0x1a5394ad2a4a628c85,0x1a5394b52a4a628c85,0x1a5394b52b4a628c85,0x2a028,0xe0300a828,0xc02a0a008]))) else (if page<26 then (if page<25 then [0x1a0300a828,0xe02a0a008,0x1a0380a828,0x1a02a0a008,0xe0300a008,0x1a0380c028,0x1a0300a008,0x1a0380a008,0x12719c370bc290a023,0x12719c2f0a42808c07,0x12719c370a42808c07,0x12719c370bc2808c07,0x2e0b02a088,0x3a0b82c0a8,0x3a0b02a088,0x3a0b82a088] else [0x1a72dcaf2a4a828c87,0x1a739cb72bca92a0a3,0x1a739caf2a4a828c87,0x1a739cb72a4a828c87,0x1a739cb72bca828c87,0xe82a0a026,0xa8280980a,0x1a82a0a026,0xc82a0a00a,0x1a8320a828,0xe82a0a00a,0x1a83a0a828,0x1a82a0a00a,0x1a8320a826,0xe82a0980a,0x1a83a0a826]) else (if page<27 then [0x1a82a0980a,0x1a83a0a80a,0x1290e4310a82709409,0x1291a4390c42a09c25,0x1291a4310a82709409,0x1291a4390a82709409,0x1291a4390c42a09c09,0x1291a4390c42a09409,0x2b02c,0xf0300b82c,0x1b0300b82c,0x1b03c0b82c,0x1b03c0c02c,0x12b0ec2f0b42c08c0b,0x12b1ac2f0b42c08c0b,0x12b1ac3b0b42c08c0b] else (if page<28 then [0x12b1ac3b0bc2c08c0b,0x3b0b02b8ac,0x3b0bc2b8ac,0x3b0bc2c0ac,0x1ab2ecaf2b4ac28c8b,0x1ab3acaf2b4ac28c8b,0x1ab3acbb2b4ac28c8b,0x1ab3acbb2bcac28c8b,0x2b82e,0xc82e0b026,0xf82e0b026,0xb82c0980e,0x1b82e0b026,0xf82e0b00e,0x1b83e0b82c,0x1b82e0b00e] else [0xc82e0980e,0x1b8320b826,0x1b8320b80e,0xf82e0980e,0x1b83e0b826,0x1b82e0980e,0x1b83e0b80e,0x12d0f4310b82b0940d,0x12d1b43d0c42e0ac25,0x12d1b4310b82b0940d,0x12d1b43d0c42e0ac0d,0x12d1b43d0b82b0940d,0x12d1b43d0c42e0940d,0x2c8ae2b08e,0x3b8b22b8ac,0x2c8ae2988e])))) else (if page<34 then (if page<31 then (if page<30 then [0x3b8b22b8a6,0x3b8b22b88e,0x1ad3b4bd2b8ab2948d,0x2c030,0xc8300a010,0x1c0320c028,0x100300b028,0xc02c0a010,0x1c0300b028,0x100300b010,0x1c0400c02c,0x1c0300b010,0x100300a010,0x1c0400c028,0x1c0300a010,0x1c0400c010] else [0x12f0fc310c02b09c0f,0x12f1bc3f0c4300ac27,0x12f1bc310c02b09c0f,0x12f1bc3f0c4300ac0f,0x12f1bc3f0c43009c0f,0x12f1bc3f0c02b09c0f,0x2c8b02b090,0x3c0b22c0ac,0x2c8b02a090,0x3c0b22c0a8,0x3c0b22c090,0x1af3bcbf2c0ab29c8f,0x2c832,0x108320c02e,0x108320c02a,0x108320c012]) else (if page<32 then [0x1c8420c830,0x108320b82a,0x108320b812,0x1c8420c82e,0x108320a812,0x1c8420c82a,0x1c8420c812,0x1311c4320bc2d0a411,0x308b22c0ae,0x308b22c092,0x3c8c22c8b0,0x308b22b892,0x3c8c22c8ae,0x3c8c22c892,0x1b13c4b22bcad2a491,0x2d034] else (if page<33 then [0xf0380d834,0x1d0380d834,0x1d03c0d834,0x1d03c0e034,0x1330ec370d43408c13,0x1331cc370d43408c13,0x1331cc3b0d43408c13,0x1331cc3b0dc3408c13,0x2f0b82d8b4,0x3d0b82d8b4,0x3d0bc2d8b4,0x3d0bc2e0b4,0x1b33ccb72d4b428c93,0x1b33ccbb2d4b428c93,0x1b33ccbb2dcb428c93,0x2d836] else [0xe8360d016,0xf8360d026,0xf8360d016,0x1d83e0d834,0xd83409816,0x1d8360d026,0x1d8360d016,0xe83609816,0x1d83a0d826,0x1d83a0d816,0xf83609816,0x1d83e0d826,0x1d83e0d816,0x1d83609816,0x1350f4390d83309415,0x1351d43d0e4360cc25]))) else (if page<36 then (if page<35 then [0x1351d43d0e4360cc15,0x1351d4390d83309415,0x1351d43d0d83309415,0x1351d43d0e43609415,0x3d8be2d8b4,0x2d8b429896,0x3d8b62d0a6,0x3d8b62d096,0x3d8ba2d896,0x2f8b629896,0x3d8b629896,0x1b52f4b92d8b329495,0x1b53d4bd2e4b62cca5,0x1b53d4bd2e4b62cc95,0x1b53d4b92d8b329495,0x1b53d4bd2d8b329495] else [0x1b53d4bd2e4b629495,0x2e038,0x1e03a0e034,0x1e03a0e028,0x1e03a0e018,0x100380d028,0x100380d018,0x1e0400e034,0xe0340a018,0x1e0380d028,0x1e0380d018,0x100380a018,0x1e0400e028,0x1e0400e018,0x1e0380a018,0x1370fc390e03309c17]) else (if page<37 then [0x1371dc3f0e4380cc27,0x1371dc3f0e4380cc17,0x1371dc390e03309c17,0x1371dc3f0e43809c17,0x1371dc3f0e03309c17,0x300b82d098,0x3e0c02e0b4,0x2e0b42a098,0x3e0b82d0a8,0x3e0b82d098,0x3e0c02e098,0x3e0b82a098,0x1b72fcb92e0b329c97,0x1b73dcbf2e4b82cca7,0x1b73dcbf2e4b82cc97,0x1b73dcb92e0b329c97] else (if page<38 then [0x1b73dcbf2e4b829c97,0x1b73dcbf2e0b329c97,0x2e83a,0x1083a0e036,0x1083a0e02a,0x1083a0e01a,0x1e8420e838,0x1083a0d82a,0x1083a0d81a,0x1e8420e836,0x1083a0a81a,0x1e8420e82a,0x1e8420e81a,0x1391e43a0dc350a419,0x308ba2e0b6,0x308ba2e09a] else [0x3e8c22e8b8,0x308ba2d89a,0x3e8c22e8b6,0x3e8c22e89a,0x2f03c,0xf83c0d01c,0xf83c0b01c,0x1f03e0f01c,0x1003c0d01c,0x1003c0b01c,0x1f0400f01c,0xf0340b01c,0x1f03c0d01c,0x1f03c0b01c,0x13b1ec3f0f43c0cc2b,0x2f8bc2d09c])))))) else (if page<59 then (if page<49 then (if page<44 then (if page<41 then (if page<40 then [0x2f8bc2b09c,0x3f0be2f09c,0x300bc2d09c,0x3f0c02f09c,0x2f0b42b09c,0x3f0bc2d09c,0x3f0bc2b09c,0x1bb3ecbf2f4bc2ccab,0x2f83e,0x1083e0f036,0x1083e0f02e,0x1f8420f83c,0x1083e0d82e,0x1083e0d81e,0x1f8420f836,0x1083e0b81e] else [0x1f8420f82e,0x1f8420f81e,0x13d1f43e0ec350b41d,0x308be2f0b6,0x308be2f0ae,0x3f8c22f8bc,0x308be2d8ae,0x308be2d89e,0x3f8c22f8b6,0x308be2b89e,0x3f8c22f8ae,0x3f8c22f89e,0x30040,0x108400f038,0x108400f030,0x200421003c]) else (if page<42 then [0x108400e030,0x108400e020,0x2004210038,0x108400c020,0x2004210030,0x2004210020,0x13f1fc400ec370bc1f,0x308c02f0b8,0x308c02f0b0,0x400c2300bc,0x308c02e0b0,0x308c02e0a0,0x400c2300b8,0x308c02c0a0,0x400c2300b0,0x400c2300a0] else (if page<43 then [0x41,0xc1,0x421003e,0x421003a,0x4210032,0x4210022,0x8210840,0x420f83a,0x420f832,0x420f822,0x821083e,0x420e832,0x420e822,0x821083a,0x420c822,0x8210832] else [0x504811083f0f4390c421,0xc2300be,0xc2300ba,0xc2300b2,0xc2300a2,0x102308c0,0xc22f8ba,0xc22f8b2,0xc22f8a2,0x102308be,0xc22e8b2,0xc22e8a2,0x102308ba,0xc22c8a2,0x102308b2,0x102308a2]))) else (if page<46 then (if page<45 then [0x31044,0x1904611004,0x1904811004,0x1904c11004,0x1905411004,0x390c631084,0x390c831084,0x390cc31084,0x390d431084,0x31846,0x1584e12846,0x1984e12846,0x1384a11806,0x1985612846,0x1584a11806,0x1984a11806] else [0x1985613846,0x1584e11806,0x1984e11806,0x1985611806,0x145194551344911843,0x1451544d1244610c05,0x1451944d1244610c05,0x145194551244610c05,0x145194551344610c05,0x358ce328c6,0x398ce328c6,0x338ca31886,0x398d6328c6,0x358ca31886,0x398ca31886,0x398d6338c6]) else (if page<47 then [0x358ce31886,0x398ce31886,0x398d631886,0x1c5354cd324c630c85,0x1c5394cd324c630c85,0x1c5394d5324c630c85,0x1c5394d5334c630c85,0x32048,0x1605012848,0x1a05012848,0x1404a12008,0x1a05812848,0x1604a12008,0x1a04a12008,0x1a05814048,0x1605012008] else (if page<48 then [0x1a05012008,0x1a05812008,0x14719c5713c4912043,0x14715c4f1244810c07,0x14719c4f1244810c07,0x14719c571244810c07,0x14719c5713c4810c07,0x360d0328c8,0x3a0d0328c8,0x340ca32088,0x3a0d8328c8,0x360ca32088,0x3a0ca32088,0x3a0d8340c8,0x360d032088,0x3a0d032088] else [0x3a0d832088,0x1c739cd733cc9320c3,0x1c739ccf324c830c87,0x1c739cd7324c830c87,0x1c739cd733cc830c87,0x3284a,0x1484a12046,0x1684a12046,0x1a84a12046,0x128481180a,0x1a85212848,0x1484a1200a,0x1a85a12848,0x1a84a1200a,0x1a85212846,0x1484a1180a])))) else (if page<54 then (if page<51 then (if page<50 then [0x1a85a12846,0x1684a1180a,0x1a84a1180a,0x1a85a1280a,0x1491a4591444a11c45,0x149164511284711409,0x1491a4511284711409,0x1491a4591284711409,0x1491a4591444a11c09,0x1491a4591444a11409,0x348ca320c6,0x368ca320c6,0x3a8ca320c6,0x328c83188a,0x3a8d2328c8,0x348ca3208a] else [0x3a8da328c8,0x368ca3208a,0x3a8ca3208a,0x3a8d2328c6,0x348ca3188a,0x3a8da328c6,0x3a8ca3188a,0x3a8d23288a,0x3a8da3288a,0x1c93a4d9344ca31cc5,0x1c9364d1328c731489,0x1c93a4d1328c731489,0x1c93a4d9328c731489,0x1c93a4d9344ca31c89,0x1c93a4d9344ca31489,0x3304c]) else (if page<52 then [0x170501384c,0x1b0501384c,0x1b05c1384c,0x1b05c1404c,0x14b16c4f1344c10c0b,0x14b1ac4f1344c10c0b,0x14b1ac5b1344c10c0b,0x14b1ac5b13c4c10c0b,0x370d0338cc,0x3b0d0338cc,0x3b0dc338cc,0x3b0dc340cc,0x1cb36ccf334cc30c8b,0x1cb3acdb334cc30c8b,0x1cb3acdb33ccc30c8b,0x3384e] else (if page<53 then [0x1484e1300e,0x1784e13046,0x1b84e13046,0x1384c1180e,0x1b85e1384c,0x1784e1300e,0x1b84e1300e,0x1b85e13846,0x1784e1180e,0x1b84e1180e,0x1b85e1380e,0x14d1b45d1444e12c45,0x14d174511384b1140d,0x14d1b4511384b1140d,0x14d1b45d1444e12c0d,0x14d1b45d1384b1140d] else [0x14d1b45d1444e1140d,0x378ce330c6,0x3b8ce330c6,0x338cc3188e,0x3b8de338cc,0x378ce3308e,0x3b8ce3308e,0x3b8d2338c6,0x348ce3188e,0x3b8de338c6,0x378ce3188e,0x3b8ce3188e,0x1cd3b4dd344ce32cc5,0x1cd374d1338cb3148d,0x1cd3b4d1338cb3148d,0x1cd3b4dd344ce32c8d]))) else (if page<56 then (if page<55 then [0x1cd3b4dd338cb3148d,0x1cd3b4dd344ce3148d,0x34050,0x1485013048,0x1c0521404c,0x1485012010,0x1805013048,0x1c05013048,0x1404c12010,0x1c0601404c,0x1805013010,0x1c05013010,0x1c06014048,0x1805012010,0x1c05012010,0x1c06014010] else [0x14f1bc5f1445012c47,0x14f17c511404b11c0f,0x14f1bc511404b11c0f,0x14f1bc5f1445012c0f,0x14f1bc5f1445011c0f,0x14f1bc5f1404b11c0f,0x3c0d2340c8,0x380d0330c8,0x3c0d0330c8,0x340cc32090,0x3c0e0340cc,0x380d033090,0x3c0d033090,0x3c0e0340c8,0x380d032090,0x3c0d032090]) else (if page<57 then [0x1cf3bcdf344d032cc7,0x1cf37cd1340cb31c8f,0x1cf3bcd1340cb31c8f,0x1cf3bcdf344d032c8f,0x1cf3bcdf344d031c8f,0x1cf3bcdf340cb31c8f,0x34852,0x188521404e,0x188521404a,0x1c86214850,0x1885214012,0x188521384a,0x1c8621484e,0x1885213812,0x1c8621484a,0x1885212812] else (if page<58 then [0x1c86214812,0x1511c45213c4d12411,0x388d2340ce,0x388d2340ca,0x3c8e2348d0,0x388d234092,0x388d2338ca,0x3c8e2348ce,0x388d233892,0x3c8e2348ca,0x388d232892,0x3c8e234892,0x1d13c4d233ccd32491,0x35054,0x1705815854,0x1d05815854] else [0x1d05c15854,0x1d05c16054,0x15316c571545410c13,0x1531cc571545410c13,0x1531cc5b1545410c13,0x1531cc5b15c5410c13,0x370d8358d4,0x3d0d8358d4,0x1d336cd7354d430c93,0x1d33ccd7354d430c93,0x1d33ccdb354d430c93,0x1d33ccdb35cd430c93,0x35856,0x1d85a15854,0x1685615016,0x1785615046]))))) else (if page<69 then (if page<64 then (if page<61 then (if page<60 then [0x1d85e15854,0x1785615016,0x1d85615046,0x1585411816,0x1d85615016,0x1d85a15846,0x1685611816,0x1d85a15816,0x1d85e15846,0x1785611816,0x1d85e15816,0x1d85611816,0x1551d45d1645614c45,0x155174591585311415,0x1551d45d1645614c15,0x1551d4591585311415] else [0x1551d45d1585311415,0x1551d45d1645611415,0x378d6350c6,0x3d8de358d4,0x378d635096,0x3d8d6350c6,0x358d431896,0x3d8d635096,0x3d8de358c6,0x378d631896,0x3d8de35896,0x3d8d631896,0x1d53d4dd364d634cc5,0x1d5374d9358d331495,0x1d53d4dd364d634c95,0x1d53d4d9358d331495]) else (if page<62 then [0x1d53d4dd358d331495,0x1d53d4dd364d631495,0x36058,0x1e05a16054,0x1e05a16048,0x1685812018,0x1e05a16018,0x1805815048,0x1e06016054,0x1805815018,0x1e05815048,0x1605412018,0x1e05815018,0x1e06016048,0x1805812018,0x1e06016018] else (if page<63 then [0x1e05812018,0x1571dc5f1645814c47,0x15717c591605311c17,0x1571dc5f1645814c17,0x1571dc591605311c17,0x1571dc5f1645811c17,0x1571dc5f1605311c17,0x3e0da360c8,0x3e0da36098,0x380d8350c8,0x3e0e0360d4,0x380d835098,0x3e0d8350c8,0x360d432098,0x3e0d835098,0x3e0e0360c8] else [0x380d832098,0x3e0e036098,0x3e0d832098,0x1d73dcdf364d834cc7,0x1d737cd9360d331c97,0x1d73dcdf364d834c97,0x1d73dcd9360d331c97,0x1d73dcdf364d831c97,0x1d73dcdf360d331c97,0x3685a,0x1885a16056,0x1885a1604a,0x1e86216858,0x1885a1601a,0x1885a1584a,0x1e86216856]))) else (if page<66 then (if page<65 then [0x1885a1581a,0x1e8621684a,0x1885a1281a,0x1e8621681a,0x1591e45a15c5512419,0x388da360d6,0x388da360ca,0x3e8e2368d8,0x388da3609a,0x388da358ca,0x3e8e2368d6,0x388da3589a,0x3e8e2368ca,0x388da3289a,0x3e8e23689a,0x1d93e4da35cd532499] else [0x3705c,0x1785c1501c,0x1785c1301c,0x1f05e1701c,0x1805c1501c,0x1805c1301c,0x1f0601701c,0x170541301c,0x1f05c1501c,0x1f05c1301c,0x15b1ec5f1745c14c4b,0x378dc3509c,0x378dc3309c,0x3f0de3709c,0x380dc3509c,0x380dc3309c]) else (if page<67 then [0x3f0e03709c,0x370d43309c,0x3f0dc3509c,0x3f0dc3309c,0x1db3ecdf374dc34ccb,0x3785e,0x1885e17056,0x1885e1704e,0x1f8621785c,0x1885e1584e,0x1f86217856,0x1885e1581e,0x1f8621784e,0x1885e1381e,0x1f8621781e,0x15d1f45e16c551341d] else (if page<68 then [0x388de370d6,0x388de370ce,0x3f8e2378dc,0x388de358ce,0x3f8e2378d6,0x388de3589e,0x3f8e2378ce,0x388de3389e,0x3f8e23789e,0x3f8de358ce,0x1dd3f4de36cd53349d,0x38060,0x1886017058,0x1886017050,0x200621805c,0x1886016050] else [0x2006218058,0x1886016020,0x2006218050,0x1886014020,0x2006218020,0x15f1fc6016c5713c1f,0x388e0370d8,0x388e0370d0,0x400e2380dc,0x388e0360d0,0x400e2380d8,0x388e0360a0,0x400e2380d0,0x388e0340a0,0x400e2380a0,0x1df3fce036cd733c9f])))) else (if page<74 then (if page<71 then (if page<70 then [0x61,0xe1,0x621805e,0x621805a,0x6218052,0x8218860,0x6218022,0x621785a,0x6217852,0x821885e,0x6217822,0x6216852,0x821885a,0x6216822,0x8218852,0x6214822] else [0x584811885f1745914421,0xe2380de,0xe2380da,0xe2380d2,0xe2380a2,0xe2378da,0xe2378d2,0x102388de,0xe2378a2,0xe2368d2,0x102388da,0xe2368a2,0x102388d2,0xe2348a2,0x78501388df374d9344a1,0x63]) else (if page<72 then [0xe3,0x6819864,0x6c19864,0x7419864,0x6619044,0x6619024,0x6c1a064,0x741a064,0x6819044,0x6819024,0x741b064,0x6c19044,0x6c19024,0x7419044,0x7419024,0x58c731ac671946410c23] else (if page<73 then [0xe8398e4,0xec398e4,0xf4398e4,0xe6390c4,0xe6390a4,0xec3a0e4,0xf43a0e4,0xe8390c4,0xe8390a4,0xf43b0e4,0xec390c4,0xec390a4,0xf4390c4,0xf4390a4,0x78cf33ace7394e430ca3,0x39866] else [0x1b86a19864,0x1d86a19864,0x1a86619046,0x1a86619026,0x1d86e19864,0x1b86619046,0x1b86619026,0x1d86619046,0x1d86619026,0x1986411826,0x1651d46d1a46611425,0x3b8ea398e4,0x3d8ea398e4,0x3a8e6390c6,0x3a8e6390a6,0x3d8ee398e4]))) else (if page<76 then (if page<75 then [0x3b8e6390c6,0x3b8e6390a6,0x3d8e6390c6,0x3d8e6390a6,0x398e4318a6,0x1e53d4ed3a4e6314a5,0x3a068,0x1c06a1a064,0x1e06a1a064,0x1a86819048,0x1a86819028,0x1e0701a064,0x1c06819048,0x1c06819028,0x1e06819048,0x1e06819028] else [0x1a06412028,0x1671dc6f1a46811c27,0x3c0ea3a0e4,0x3e0ea3a0e4,0x3a8e8390c8,0x3a8e8390a8,0x3e0f03a0e4,0x3c0e8390c8,0x3c0e8390a8,0x3e0e8390c8,0x3e0e8390a8,0x3a0e4320a8,0x1e73dcef3a4e831ca7,0x3a86a,0x1e8721a868,0x1c86a1a04a]) else (if page<77 then [0x1c86a1a02a,0x1e86a1a04a,0x1e86a1a02a,0x1a8681282a,0x1e8721a866,0x1c86a1984a,0x1c86a1982a,0x1e86a1984a,0x1e86a1982a,0x1a8661282a,0x1e8721a84a,0x1e8721a82a,0x1c86a1282a,0x1e86a1282a,0x1691e4711a86719449,0x1691e4711a86719429] else (if page<78 then [0x1691c46a19c6512429,0x1691e46a19c6512429,0x1691e4711a86712429,0x1691e4711a86512429,0x3e8f23a8e8,0x3c8ea3a0ca,0x3e8ea3a0ca,0x3e8f23a8e6,0x3c8ea398ca,0x3e8ea398ca,0x3e8f23a8ca,0x1e93e4f13a8e7394c9,0x1e93e4f13a8e7394a9,0x1e93c4ea39ce5324a9,0x1e93e4ea39ce5324a9,0x1e93e4f13a8e7324a9] else [0x1e93e4f13a8e5324a9,0x3b06c,0x1c06e1b064,0x1f06e1b064,0x1b86c1904c,0x1b86c1902c,0x1f0701b064,0x1c06c1904c,0x1c06c1902c,0x1f06c1904c,0x1f06c1902c,0x1b0641302c,0x16b1ec6f1b46c12c2b,0x3c0ee3b0e4,0x3f0ee3b0e4,0x3b8ec390cc]))))))) else (if page<119 then (if page<99 then (if page<89 then (if page<84 then (if page<81 then (if page<80 then [0x3b8ec390ac,0x3f0f03b0e4,0x3c0ec390cc,0x3c0ec390ac,0x3f0ec390cc,0x3f0ec390ac,0x3b0e4330ac,0x1eb3ecef3b4ec32cab,0x3b86e,0x1f8721b86c,0x1c86e1b04e,0x1c86e1b02e,0x1f86e1b04e,0x1f86e1b02e,0x1b86c1382e,0x1f8721b866] else [0x1c86e1984e,0x1c86e1982e,0x1f8721b84e,0x1f8721b82e,0x1c86e1382e,0x1f86e1984e,0x1f86e1982e,0x1b8661382e,0x1f86e1382e,0x16d1f4711b86b1944d,0x16d1f4711b86b1942d,0x16d1c46e1ac651342d,0x16d1f4711b86b1342d,0x16d1f46e1ac651342d,0x16d1f4711b8651342d,0x3f8f23b8ec]) else (if page<82 then [0x3c8ee3b0ce,0x3c8ee3b0ae,0x3f8ee3b0ce,0x3f8ee3b0ae,0x3b8ec338ae,0x3f8f23b8e6,0x3c8ee398ce,0x3f8f23b8ce,0x3f8f23b8ae,0x3c8ee338ae,0x3f8ee398ce,0x3f8ee398ae,0x3b8e6338ae,0x3f8ee338ae,0x1ed3f4f13b8eb394cd,0x1ed3f4f13b8eb394ad] else (if page<83 then [0x1ed3c4ee3ace5334ad,0x1ed3f4ee3ace5334ad,0x1ed3f4f13b8e5334ad,0x3c070,0x200721c06c,0x1c8701b050,0x1c8701b030,0x200721c068,0x1c8701a050,0x1c8701a030,0x200721c050,0x200721c030,0x1c87014030,0x200701b050,0x200701b030,0x1c06c14030] else [0x200701a050,0x200701a030,0x1c06814030,0x2007014030,0x16f1fc711c06b19c4f,0x16f1fc711c06b19c2f,0x16f1c4701ac6713c2f,0x16f1fc711c06b13c2f,0x16f1fc711c06713c2f,0x16f1fc701ac6713c2f,0x400f23c0ec,0x3c8f03b0d0,0x3c8f03b0b0,0x400f23c0e8,0x3c8f03a0d0,0x400f23c0d0]))) else (if page<86 then (if page<85 then [0x400f23c0b0,0x3c8f0340b0,0x400f03b0d0,0x400f03b0b0,0x3c0ec340b0,0x400f03a0d0,0x400f03a0b0,0x3c0e8340b0,0x400f0340b0,0x1ef3fcf13c0eb39ccf,0x1ef3fcf13c0eb39caf,0x1ef3c4f03ace733caf,0x1ef3fcf13c0eb33caf,0x1ef3fcf13c0e733caf,0x1ef3fcf03ace733caf,0x3c872] else [0x1c8701b86a,0x1c8701b852,0x1c8701b832,0x1c8701a852,0x1c8701a832,0x1c86e1a852,0x171204721bc6d1a451,0x171204721bc6d1a431,0x171204721bc6d14431,0x171204721bc6914431,0x171204721b46914431,0x3c8f03b8ea,0x3c8f03b8b2,0x3c8f03a8d2,0x3c8f03a8b2,0x3c8f0348b2]) else (if page<87 then [0x3c8ee3a8d2,0x3c8ee3a8b2,0x3c8ee348b2,0x3c8ea348b2,0x1f1404f23bced3a4d1,0x3d074,0x1e0761d064,0x1f0761d064,0x1d87419054,0x1d87419034,0x1f0781d064,0x1e07419054,0x1e07419034,0x1f07419054,0x1f07419034,0x1d06415034] else (if page<88 then [0x1731ec771d47414c33,0x3e0f63d0e4,0x3f0f63d0e4,0x3d8f4390d4,0x3d8f4390b4,0x3f0f83d0e4,0x3e0f4390d4,0x3e0f4390b4,0x3f0f4390d4,0x3f0f4390b4,0x3d0e4350b4,0x1f33ecf73d4f434cb3,0x3d876,0x1f87a1d874,0x1e8761d056,0x1e8761d036] else [0x1f8761d056,0x1f8761d036,0x1d87415836,0x1f87a1d866,0x1f87a1d856,0x1f87a1d836,0x1e87619856,0x1e87619836,0x1e87615836,0x1f87619856,0x1f87619836,0x1f87615836,0x1d86615836,0x1751f4791d87319455,0x1751f4791d87319435,0x1751f4791d87315435])))) else (if page<94 then (if page<91 then (if page<90 then [0x1751e4761cc6515435,0x1751f4761cc6515435,0x1751f4791d86515435,0x3f8fa3d8f4,0x3e8f63d0d6,0x3e8f63d0b6,0x3f8f63d0d6,0x3f8f63d0b6,0x3d8f4358b6,0x3f8fa3d8e6,0x3f8fa3d8d6,0x3f8fa3d8b6,0x3e8f6398d6,0x3e8f6398b6,0x3e8f6358b6,0x3f8f6398d6] else [0x3f8f6398b6,0x3f8f6358b6,0x3d8e6358b6,0x1f53f4f93d8f3394d5,0x1f53f4f93d8f3394b5,0x1f53f4f93d8f3354b5,0x1f53e4f63cce5354b5,0x1f53f4f63cce5354b5,0x1f53f4f93d8e5354b5,0x3e078,0x2007a1e074,0x1e8781d058,0x1e8781d038,0x2007a1e068,0x2007a1e058,0x2007a1e038]) else (if page<92 then [0x1e8781a058,0x1e8781a038,0x1e87816038,0x200781d058,0x200781d038,0x1e07416038,0x200781a058,0x200781a038,0x2007816038,0x1e06816038,0x1771fc791e07319c57,0x1771fc791e07319c37,0x1771fc791e07315c37,0x1771e4781cc6715c37,0x1771fc791e06715c37,0x1771fc781cc6715c37] else (if page<93 then [0x400fa3e0f4,0x3e8f83d0d8,0x3e8f83d0b8,0x400fa3e0e8,0x400fa3e0d8,0x400fa3e0b8,0x3e8f83a0d8,0x3e8f83a0b8,0x3e8f8360b8,0x400f83d0d8,0x400f83d0b8,0x3e0f4360b8,0x400f83a0d8,0x400f83a0b8,0x400f8360b8,0x3e0e8360b8] else [0x1f73fcf93e0f339cd7,0x1f73fcf93e0f339cb7,0x1f73fcf93e0f335cb7,0x1f73e4f83cce735cb7,0x1f73fcf83cce735cb7,0x3e87a,0x1e8781d86a,0x1e8781d85a,0x1e8781d83a,0x1e8781a85a,0x1e8781a83a,0x1e8781683a,0x1e8761a85a,0x1e8761a83a,0x1e8761683a,0x1792047a1dc751a459]))) else (if page<96 then (if page<95 then [0x1792047a1dc751a439,0x1792047a1dc7516439,0x1792047a1dc6916439,0x1792047a1d46916439,0x3e8f83d8ea,0x3e8f83d8da,0x3e8f83d8ba,0x3e8f83a8da,0x3e8f83a8ba,0x3e8f8368ba,0x3e8f63a8ba,0x1f9404fa3dcf53a4d9,0x1f9404fa3dcf53a4b9,0x1f9404fa3dcf5364b9,0x1f9404fa3dce9364b9,0x1f9404fa3d4e9364b9] else [0x3f07c,0x2007e1f074,0x2007e1f06c,0x2007e1f05c,0x2007e1f03c,0x1f87c1d05c,0x1f87c1d03c,0x1f87c1b05c,0x1f87c1b03c,0x2007c1d05c,0x2007c1d03c,0x2007c1b05c,0x2007c1b03c,0x17b1fc7d1f0731ac5b,0x17b1fc7d1f0731ac3b,0x17b1fc7d1f07316c3b]) else (if page<97 then [0x17b1fc7d1f06b16c3b,0x17b1f47c1cc6b16c3b,0x17b1fc7c1cc6b16c3b,0x400fe3f0f4,0x400fe3f0ec,0x400fe3f0dc,0x400fe3f0bc,0x3f8fc3d0dc,0x3f8fc3d0bc,0x3f8fc3b0dc,0x3f8fc3b0bc,0x400fc3d0dc,0x400fc3d0bc,0x400fc3b0dc,0x400fc3b0bc,0x1fb3fcfd3f0f33acdb] else (if page<98 then [0x1fb3fcfd3f0f33acbb,0x1fb3fcfd3f0f336cbb,0x1fb3fcfd3f0eb36cbb,0x1fb3f4fc3cceb36cbb,0x1fb3fcfc3cceb36cbb,0x3f87e,0x1f87c1d86e,0x1f87c1d85e,0x1f87c1d83e,0x1f87c1b85e,0x1f87c1b83e,0x1f87c1783e,0x1f8761b85e,0x1f8761b83e,0x1f8761783e,0x1f86e1783e] else [0x17d2047e1ec751b45d,0x17d2047e1ec751b43d,0x17d2047e1ec751743d,0x17d2047e1ec6d1743d,0x17d2047e1d46d1743d,0x3f8fc3d8ee,0x3f8fc3d8de,0x3f8fc3b8de,0x3f8fc378be,0x3f8f63b8de,0x3f8f6378be,0x3f8ee378be,0x1fd404fe3ecf53b4dd,0x1fd404fe3ecf53b4bd,0x1fd404fe3ecf5374bd,0x1fd404fe3eced374bd]))))) else (if page<109 then (if page<104 then (if page<101 then (if page<100 then [0x1fd3f8fb3d4ed374bd,0x1fd404fe3d4ed374bd,0x40080,0x2007c1e070,0x2007c1e060,0x2007c1e040,0x2007c1c060,0x2007c1c040,0x2007c18040,0x200781c060,0x200781c040,0x2007818040,0x2007018040,0x17f204801ec771bc5f,0x17f204801ec771bc3f,0x17f204801ec7717c3f] else [0x17f204801ec6f17c3f,0x17f204801dc6f17c3f,0x400fc3e0f0,0x400fc3e0e0,0x400fc3c0e0,0x400fc380c0,0x400f83c0e0,0x400f83c0c0,0x400f8380c0,0x400f0380c0,0x1ff405003ecf73bcdf,0x1ff405003ecf73bcbf,0x1ff405003ecf737cbf,0x1ff405003ecef37cbf,0x1ff405003dcef37cbf,0x40882]) else (if page<102 then [0x2088018842,0x2087e18842,0x2087a18842,0x2087218842,0x40900388c2,0x408fe388c2,0x408fa388c2,0x408f2388c2,0x80d04,0x81a04,0x81d04,0x82a08,0x82d04,0x83a0c,0x83d04,0x84a10] else (if page<103 then [0x84d04,0x85a14,0x85d04,0x86a18,0x81506,0x81d06,0x82d06,0x83d06,0x84d06,0x85d06,0x80d08,0x82508,0x82d08,0x83d08,0x84d08,0x8150a] else [0x8250a,0x82d0a,0x83d0a,0x84d0a,0x85d0a,0x8150e,0x81d0e,0x8350e,0x83d0e,0x84d0e,0x85d0e,0x80d10,0x82510,0x83510,0x83d10,0x84d10]))) else (if page<106 then (if page<105 then [0x85d10,0x81512,0x82512,0x83512,0x83d12,0x84d12,0x85d12,0x81516,0x81d16,0x82d16,0x84516,0x84d16,0x85d16,0x80d18,0x82518,0x82d18] else [0x84518,0x84d18,0x85d18,0x8151a,0x8251a,0x82d1a,0x8451a,0x84d1a,0x85d1a,0x80d1c,0x81d1c,0x8351c,0x8451c,0x84d1c,0x85d1c,0x8151e]) else (if page<107 then [0x81d1e,0x8351e,0x8451e,0x84d1e,0x85d1e,0x80d20,0x82520,0x83520,0x84520,0x84d20,0x85d20,0x81526,0x81d26,0x82d26,0x83d26,0x85526] else (if page<108 then [0x85d26,0x80d28,0x82528,0x82d28,0x83d28,0x85528,0x85d28,0x8152a,0x8252a,0x82d2a,0x83d2a,0x8552a,0x85d2a,0x80d2c,0x81d2c,0x8352c] else [0x83d2c,0x8552c,0x85d2c,0x8152e,0x81d2e,0x8352e,0x83d2e,0x8552e,0x85d2e,0x80d30,0x82530,0x83530,0x83d30,0x85530,0x85d30,0x83d32])))) else (if page<114 then (if page<111 then (if page<110 then [0x80d34,0x81d34,0x82d34,0x84534,0x85534,0x85d34,0x81536,0x81d36,0x82d36,0x84536,0x85536,0x85d36,0x80d38,0x82538,0x82d38,0x84538] else [0x85538,0x85d38,0x82d3a,0x8453a,0x8553a,0x85d3a,0x80d3c,0x81d3c,0x8453c,0x8553c,0x85d3c,0x8153e,0x81d3e,0x8353e,0x8453e,0x8553e]) else (if page<112 then [0x85d3e,0x80d40,0x82540,0x83540,0x84540,0x85540,0x85d40,0x81542,0x82542,0x83542,0x84542,0x85542,0x85d42,0x81546,0x81d46,0x82d46] else (if page<113 then [0x83d46,0x84d46,0x86546,0x80d48,0x82548,0x82d48,0x83d48,0x84d48,0x86548,0x8154a,0x8254a,0x82d4a,0x83d4a,0x84d4a,0x8654a,0x80d4c] else [0x81d4c,0x8354c,0x83d4c,0x84d4c,0x8654c,0x8154e,0x81d4e,0x8354e,0x83d4e,0x84d4e,0x8654e,0x80d50,0x82550,0x83550,0x83d50,0x84d50]))) else (if page<116 then (if page<115 then [0x86550,0x83552,0x84d52,0x86552,0x80d54,0x81d54,0x82d54,0x84554,0x84d54,0x86554,0x81556,0x81d56,0x82d56,0x84556,0x84d56,0x86556] else [0x80d58,0x82558,0x82d58,0x84558,0x84d58,0x86558,0x8155a,0x82d5a,0x8455a,0x84d5a,0x8655a,0x80d5c,0x81d5c,0x8355c,0x8455c,0x84d5c]) else (if page<117 then [0x8655c,0x8155e,0x81d5e,0x8355e,0x8455e,0x84d5e,0x8655e,0x80d60,0x82560,0x83560,0x84560,0x84d60,0x86560,0x81562,0x82562,0x83562] else (if page<118 then [0x84562,0x84d62,0x86562,0x80d64,0x81d64,0x82d64,0x83d64,0x85564,0x86564,0x81d66,0x82d66,0x83d66,0x85566,0x86566,0x80d68,0x82568] else [0x82d68,0x83d68,0x85568,0x86568,0x8156a,0x8256a,0x82d6a,0x83d6a,0x8556a,0x8656a,0x80d6c,0x81d6c,0x8356c,0x83d6c,0x8556c,0x8656c])))))) else (if page<139 then (if page<129 then (if page<124 then (if page<121 then (if page<120 then [0x8156e,0x81d6e,0x8356e,0x83d6e,0x8556e,0x8656e,0x80d70,0x82570,0x83570,0x83d70,0x85570,0x86570,0x81572,0x82572,0x83572,0x83d72] else [0x85572,0x86572,0x80d74,0x81d74,0x82d74,0x84574,0x85574,0x86574,0x81576,0x81d76,0x82d76,0x84576,0x85576,0x86576,0x80d78,0x82578]) else (if page<122 then [0x82d78,0x84578,0x85578,0x86578,0x8157a,0x8257a,0x82d7a,0x8457a,0x8557a,0x8657a,0x80d7c,0x81d7c,0x8357c,0x8457c,0x8557c,0x8657c] else (if page<123 then [0x8157e,0x81d7e,0x8357e,0x8457e,0x8557e,0x8657e,0x80d80,0x82580,0x83580,0x84580,0x85580,0x86580,0x86d84,0x87a1c,0x87d84,0x88a20] else [0x88d84,0x89a24,0x89d84,0x8aa28,0x8ad84,0x8ba2c,0x8bd84,0x8ca30,0x87586,0x87d86,0x88d86,0x89d86,0x8bd86,0x86d88,0x88d88,0x89d88]))) else (if page<126 then (if page<125 then [0x8ad88,0x8bd88,0x8758a,0x8858a,0x88d8a,0x89d8a,0x8ad8a,0x8bd8a,0x8758e,0x87d8e,0x8958e,0x89d8e,0x8ad8e,0x8bd8e,0x86d90,0x88590] else [0x89590,0x89d90,0x8ad90,0x8bd90,0x87592,0x88592,0x89592,0x89d92,0x8ad92,0x8bd92,0x87596,0x87d96,0x88d96,0x8a596,0x8ad96,0x8bd96]) else (if page<127 then [0x86d98,0x88598,0x88d98,0x8a598,0x8ad98,0x8bd98,0x8759a,0x8859a,0x88d9a,0x8a59a,0x8ad9a,0x8bd9a,0x86d9c,0x87d9c,0x8959c,0x8a59c] else (if page<128 then [0x8ad9c,0x8bd9c,0x8759e,0x87d9e,0x8959e,0x8a59e,0x8ad9e,0x8bd9e,0x86da0,0x885a0,0x895a0,0x8a5a0,0x8ada0,0x8bda0,0x875a6,0x87da6] else [0x88da6,0x89da6,0x8b5a6,0x8bda6,0x86da8,0x885a8,0x88da8,0x89da8,0x8b5a8,0x8bda8,0x86dac,0x895ac,0x89dac,0x8b5ac,0x8bdac,0x875ae])))) else (if page<134 then (if page<131 then (if page<130 then [0x87dae,0x895ae,0x89dae,0x8b5ae,0x8bdae,0x86db0,0x885b0,0x895b0,0x89db0,0x8b5b0,0x8bdb0,0x875b2,0x885b2,0x895b2,0x89db2,0x8b5b2] else [0x8bdb2,0x86db4,0x87db4,0x88db4,0x8a5b4,0x8b5b4,0x8bdb4,0x875b6,0x87db6,0x88db6,0x8a5b6,0x8b5b6,0x8bdb6,0x86db8,0x885b8,0x88db8]) else (if page<132 then [0x8a5b8,0x8b5b8,0x8bdb8,0x86dbc,0x87dbc,0x895bc,0x8a5bc,0x8b5bc,0x8bdbc,0x875c6,0x87dc6,0x88dc6,0x89dc6,0x8adc6,0x8c5c6,0x86dc8] else (if page<133 then [0x885c8,0x88dc8,0x89dc8,0x8adc8,0x8c5c8,0x875ca,0x885ca,0x88dca,0x89dca,0x8adca,0x8c5ca,0x86dcc,0x87dcc,0x895cc,0x89dcc,0x8adcc] else [0x8c5cc,0x875ce,0x87dce,0x895ce,0x89dce,0x8adce,0x8c5ce,0x86dd0,0x885d0,0x895d0,0x89dd0,0x8add0,0x8c5d0,0x875d2,0x885d2,0x895d2]))) else (if page<136 then (if page<135 then [0x89dd2,0x8add2,0x86dd4,0x87dd4,0x88dd4,0x8a5d4,0x8add4,0x8c5d4,0x875d6,0x87dd6,0x88dd6,0x8a5d6,0x8add6,0x8c5d6,0x86dd8,0x885d8] else [0x88dd8,0x8a5d8,0x8add8,0x8c5d8,0x88dda,0x8adda,0x87ddc,0x8a5dc,0x8addc,0x875de,0x895de,0x8a5de,0x8adde,0x8c5de,0x86de0,0x895e0]) else (if page<137 then [0x8a5e0,0x8ade0,0x8c5e0,0x875e2,0x885e2,0x895e2,0x8a5e2,0x8ade2,0x8c5e2,0x86de4,0x87de4,0x88de4,0x89de4,0x8b5e4,0x8c5e4,0x87de6] else (if page<138 then [0x88de6,0x89de6,0x8b5e6,0x86de8,0x885e8,0x88de8,0x89de8,0x8c5e8,0x875ea,0x885ea,0x88dea,0x89dea,0x8b5ea,0x8c5ea,0x86dec,0x87dec] else [0x895ec,0x89dec,0x8b5ec,0x8c5ec,0x87dee,0x895ee,0x89dee,0x8b5ee,0x86df0,0x885f0,0x895f0,0x89df0,0x8b5f0,0x875f2,0x885f2,0x895f2]))))) else (if page<149 then (if page<144 then (if page<141 then (if page<140 then [0x89df2,0x8b5f2,0x8c5f2,0x86df4,0x87df4,0x875f6,0x87df6,0x88df6,0x8a5f6,0x8b5f6,0x86df8,0x885f8,0x88df8,0x8a5f8,0x8b5f8,0x8c5f8] else [0x875fa,0x885fa,0x88dfa,0x8a5fa,0x8b5fa,0x8c5fa,0x86dfc,0x87dfc,0x895fc,0x8a5fc,0x8b5fc,0x875fe,0x87dfe,0x895fe,0x8a5fe,0x8b5fe]) else (if page<142 then [0x8c5fe,0x86e00,0x88600,0x89600,0x8a600,0x8b600,0x8c600,0x910440c,0x9123011,0x500c,0x2500c,0x23014,0x990640c,0x9923019,0x900c,0x2900c] else (if page<143 then [0x23024,0x2908c,0xa90a40c,0xa923029,0xad0b40c,0xad2302d,0xaf0bc0c,0xaf2302f,0xb50d40c,0xb523035,0xb70dc0c,0xb723037,0x1100c,0x3100c,0x23044,0x3108c] else [0xc91240c,0xc923049,0xcd1340c,0xcd2304d,0xcf13c0c,0xcf2304f,0xd51540c,0xd523055,0xd715c0c,0xd723057,0xf11c40c,0xf123071,0xf91e40c,0xf923079,0xfd1f40c,0xfd2307d]))) else (if page<146 then (if page<145 then [0xff1fc0c,0xff2307f,0x9105011,0x9424411,0x2649106411,0x9109011,0xa424411,0x2a4910a411,0x2b4910b411,0x2bc910bc11,0x2d4910d411,0x2dc910dc11,0x9111011,0xc424411,0x3249112411,0x3349113411] else [0x33c9113c11,0x3549115411,0x35c9115c11,0x3c4911c411,0x3e4911e411,0x3f4911f411,0x3fc911fc11,0x9906414,0x9925019,0x9014,0x29014,0x25024,0x29094,0xa90a414,0xa925029,0xad0b414]) else (if page<147 then [0xad2502d,0xaf0bc14,0xaf2502f,0xb50d414,0xb525035,0xb70dc14,0xb725037,0x11014,0x31014,0x25044,0x31094,0xc912414,0xc925049,0xcd13414,0xcd2504d,0xcf13c14] else (if page<148 then [0xcf2504f,0xd515414,0xd525055,0xd715c14,0xd725057,0xf11c414,0xf125071,0xf91e414,0xf925079,0xfd1f414,0xfd2507d,0xff1fc14,0xff2507f,0x9909019,0xa426419,0x2a4990a419] else [0x2b4990b419,0x2bc990bc19,0x2d4990d419,0x2dc990dc19,0x9911019,0xc426419,0x3249912419,0x3349913419,0x33c9913c19,0x3549915419,0x35c9915c19,0x3c4991c419,0x3e4991e419,0x3f4991f419,0x3fc991fc19,0xa90a424])))) else (if page<154 then (if page<151 then (if page<150 then [0xa929029,0xad0b424,0xad2902d,0xaf0bc24,0xaf2902f,0xb50d424,0xb529035,0xb70dc24,0xb729037,0x11024,0x31024,0x29044,0x310a4,0xc912424,0xc929049,0xcd13424] else [0xcd2904d,0xcf13c24,0xcf2904f,0xd515424,0xd529055,0xd715c24,0xd729057,0xf11c424,0xf129071,0xf91e424,0xf929079,0xfd1f424,0xfd2907d,0xff1fc24,0xff2907f,0x2b4a90b429]) else (if page<152 then [0x2bca90bc29,0x2d4a90d429,0x2dca90dc29,0xa911029,0xc42a429,0x324a912429,0x334a913429,0x33ca913c29,0x354a915429,0x35ca915c29,0x3c4a91c429,0x3e4a91e429,0x3f4a91f429,0x3fca91fc29,0x2bcad0bc2d,0x2d4ad0d42d] else (if page<153 then [0x2dcad0dc2d,0xad1102d,0xc42b42d,0x324ad1242d,0x334ad1342d,0x33cad13c2d,0x354ad1542d,0x35cad15c2d,0x3c4ad1c42d,0x3e4ad1e42d,0x3f4ad1f42d,0x3fcad1fc2d,0x2d4af0d42f,0x2dcaf0dc2f,0xaf1102f,0xc42bc2f] else [0x324af1242f,0x334af1342f,0x33caf13c2f,0x354af1542f,0x35caf15c2f,0x3c4af1c42f,0x3e4af1e42f,0x3f4af1f42f,0x3fcaf1fc2f,0x2dcb50dc35,0xb511035,0xc42d435,0x324b512435,0x334b513435,0x33cb513c35,0x354b515435]))) else (if page<156 then (if page<155 then [0x35cb515c35,0x3c4b51c435,0x3e4b51e435,0x3f4b51f435,0x3fcb51fc35,0xb711037,0xc42dc37,0x324b712437,0x334b713437,0x33cb713c37,0x354b715437,0x35cb715c37,0x3c4b71c437,0x3e4b71e437,0x3f4b71f437,0x3fcb71fc37] else [0xc912444,0xc931049,0xcd13444,0xcd3104d,0xcf13c44,0xcf3104f,0xd515444,0xd531055,0xd715c44,0xd731057,0xf11c444,0xf131071,0xf91e444,0xf931079,0xfd1f444,0xfd3107d]) else (if page<157 then [0xff1fc44,0xff3107f,0x334c913449,0x33cc913c49,0x354c915449,0x35cc915c49,0x3c4c91c449,0x3e4c91e449,0x3f4c91f449,0x3fcc91fc49,0x33ccd13c4d,0x354cd1544d,0x35ccd15c4d,0x3c4cd1c44d,0x3e4cd1e44d,0x3f4cd1f44d] else (if page<158 then [0x3fccd1fc4d,0x354cf1544f,0x35ccf15c4f,0x3c4cf1c44f,0x3e4cf1e44f,0x3f4cf1f44f,0x3fccf1fc4f,0x35cd515c55,0x3c4d51c455,0x3e4d51e455,0x3f4d51f455,0x3fcd51fc55,0x3c4d71c457,0x3e4d71e457,0x3f4d71f457,0x3fcd71fc57] else [0x3e4f11e471,0x3f4f11f471,0x3fcf11fc71,0x3f4f91f479,0x3fcf91fc79,0x3fcfd1fc7d]))))))))
    let code := pg[k]?.getD 0
    ((List.range 8).foldl (fun (st : Nat × Nat) _ =>
      if st.1 == 0 then st else (st.1 >>> 10, st.2 ||| (1 <<< ((st.1 &&& 1023) - 1)))) (code, 0)).2)

set_option maxRecDepth 65536 in
def idxTree : Idx4 := (.node (.node (.node (.node (.node (.tip 0) (.tip 1) (.tip 0) (.tip 0)) (.node (.tip 7) (.tip 9) (.tip 7) (.tip 7)) (.node (.tip 11) (.tip 15) (.tip 11) (.tip 11)) (.node (.tip 19) (.tip 23) (.tip 19) (.tip 19))) (.node (.node (.tip 25) (.tip 46) (.tip 25) (.tip 25)) (.node (.tip 47) (.tip 49) (.tip 47) (.tip 47)) (.node (.tip 52) (.tip 55) (.tip 52) (.tip 52)) (.tip 61)) (.node (.node (.tip 68) (.tip 70) (.tip 68) (.tip 68)) (.node (.tip 72) (.tip 76) (.tip 72) (.tip 72)) (.node (.tip 78) (.tip 81) (.tip 78) (.tip 78)) (.tip 83)) (.node (.node (.tip 96) (.tip 107) (.tip 96) (.tip 96)) (.node (.tip 119) (.tip 139) (.tip 119) (.tip 119)) (.node (.tip 142) (.tip 144) (.tip 142) (.tip 142)) (.tip 146))) (.node (.node (.node (.tip 148) (.tip 167) (.tip 148) (.tip 148)) (.node (.tip 169) (.tip 175) (.tip 169) (.tip 169)) (.node (.tip 177) (.tip 180) (.tip 177) (.tip 177)) (.node (.tip 193) (.tip 194) (.tip 193) (.tip 193))) (.node (.node (.tip 195) (.tip 199) (.tip 195) (.tip 195)) (.node (.tip 200) (.tip 217) (.tip 200) (.tip 200)) (.node (.tip 219) (.tip 221) (.tip 219) (.tip 219)) (.tip 229)) (.node (.node (.tip 240) (.tip 241) (.tip 240) (.tip 240)) (.node (.tip 250) (.tip 258) (.tip 250) (.tip 250)) (.node (.tip 271) (.tip 276) (.tip 271) (.tip 271)) (.tip 277)) (.node (.node (.tip 278) (.tip 279) (.tip 278) (.tip 278)) (.node (.tip 280) (.tip 288) (.tip 280) (.tip 280)) (.node (.tip 295) (.tip 310) (.tip 295) (.tip 295)) (.tip 323))) (.node (.node (.node (.tip 332) (.tip 338) (.tip 332) (.tip 332)) (.node (.tip 340) (.tip 343) (.tip 340) (.tip 340)) (.node (.tip 344) (.tip 345) (.tip 344) (.tip 344)) (.node (.tip 346) (.tip 348) (.tip 346) (.tip 346))) (.node (.node (.tip 349) (.tip 350) (.tip 349) (.tip 349)) (.node (.tip 351) (.tip 352) (.tip 351) (.tip 351)) (.node (.tip 353) (.tip 354) (.tip 353) (.tip 353)) (.tip 356)) (.node (.node (.tip 358) (.tip 363) (.tip 358) (.tip 358)) (.node (.tip 382) (.tip 383) (.tip 382) (.tip 382)) (.node (.tip 419) (.tip 425) (.tip 419) (.tip 419)) (.tip 426)) (.node (.node (.tip 431) (.tip 440) (.tip 431) (.tip 431)) (.node (.tip 445) (.tip 455) (.tip 445) (.tip 445)) (.node (.tip 457) (.tip 460) (.tip 457) (.tip 457)) (.tip 467))) (.node (.node (.node (.tip 480) (.tip 481) (.tip 480) (.tip 480)) (.node (.tip 483) (.tip 484) (.tip 483) (.tip 483)) (.node (.tip 485) (.tip 492) (.tip 485) (.tip 485)) (.node (.tip 493) (.tip 494) (.tip 493) (.tip 493))) (.node (.node (.tip 495) (.tip 497) (.tip 495) (.tip 495)) (.node (.tip 500) (.tip 506) (.tip 500) (.tip 500)) (.node (.tip 508) (.tip 509) (.tip 508) (.tip 508)) (.tip 518)) (.node (.node (.tip 527) (.tip 547) (.tip 527) (.tip 527)) (.node (.tip 555) (.tip 556) (.tip 555) (.tip 555)) (.node (.tip 575) (.tip 576) (.tip 575) (.tip 575)) (.tip 579)) (.node (.node (.tip 588) (.tip 589) (.tip 588) (.tip 588)) (.node (.tip 591) (.tip 607) (.tip 591) (.tip 591)) (.node (.tip 609) (.tip 610) (.tip 609) (.tip 609)) (.tip 611)))) (.node (.node (.node (.node (.tip 613) (.tip 614) (.tip 613) (.tip 613)) (.node (.tip 620) (.tip 621) (.tip 620) (.tip 620)) (.node (.tip 632) (.tip 634) (.tip 632) (.tip 632)) (.node (.tip 636) (.tip 639) (.tip 636) (.tip 636))) (.node (.node (.tip 640) (.tip 648) (.tip 640) (.tip 640)) (.node (.tip 668) (.tip 672) (.tip 668) (.tip 668)) (.node (.tip 673) (.tip 680) (.tip 673) (.tip 673)) (.tip 682)) (.node (.node (.tip 688) (.tip 690) (.tip 688) (.tip 688)) (.node (.tip 691) (.tip 695) (.tip 691) (.tip 691)) (.node (.tip 698) (.tip 701) (.tip 698) (.tip 698)) (.tip 702)) (.node (.node (.tip 706) (.tip 708) (.tip 706) (.tip 706)) (.node (.tip 709) (.tip 710) (.tip 709) (.tip 709)) (.node (.tip 711) (.tip 712) (.tip 711) (.tip 711)) (.tip 721))) (.node (.node (.node (.tip 723) (.tip 729) (.tip 723) (.tip 723)) (.node (.tip 742) (.tip 756) (.tip 742) (.tip 742)) (.node (.tip 757) (.tip 759) (.tip 757) (.tip 757)) (.node (.tip 771) (.tip 773) (.tip 771) (.tip 771))) (.node (.node (.tip 809) (.tip 813) (.tip 809) (.tip 809)) (.node (.tip 814) (.tip 829) (.tip 814) (.tip 814)) (.node (.tip 831) (.tip 848) (.tip 831) (.tip 831)) (.tip 866)) (.node (.node (.tip 884) (.tip 896) (.tip 884) (.tip 884)) (.node (.tip 897) (.tip 900) (.tip 897) (.tip 897)) (.node (.tip 906) (.tip 909) (.tip 906) (.tip 906)) (.tip 914)) (.node (.node (.tip 915) (.tip 916) (.tip 915) (.tip 915)) (.node (.tip 918) (.tip 921) (.tip 918) (.tip 918)) (.node (.tip 932) (.tip 938) (.tip 932) (.tip 932)) (.tip 940))) (.node (.node (.node (.tip 964) (.tip 993) (.tip 964) (.tip 964)) (.node (.tip 997) (.tip 1011) (.tip 997) (.tip 997)) (.node (.tip 1013) (.tip 1015) (.tip 1013) (.tip 1013)) (.node (.tip 1020) (.tip 1023) (.tip 1020) (.tip 1020))) (.node (.node (.tip 1048) (.tip 1051) (.tip 1048) (.tip 1048)) (.node (.tip 1052) (.tip 1058) (.tip 1052) (.tip 1052)) (.node (.tip 1059) (.tip 1061) (.tip 1059) (.tip 1059)) (.tip 1065)) (.node (.node (.tip 1066) (.tip 1074) (.tip 1066) (.tip 1066)) (.node (.tip 1075) (.tip 1076) (.tip 1075) (.tip 1075)) (.node (.tip 1078) (.tip 1080) (.tip 1078) (.tip 1078)) (.tip 1086)) (.node (.node (.tip 1087) (.tip 1088) (.tip 1087) (.tip 1087)) (.node (.tip 1090) (.tip 1092) (.tip 1090) (.tip 1090)) (.node (.tip 1104) (.tip 1105) (.tip 1104) (.tip 1104)) (.tip 1107))) (.node (.node (.node (.tip 1110) (.tip 1117) (.tip 1110) (.tip 1110)) (.node (.tip 1118) (.tip 1119) (.tip 1118) (.tip 1118)) (.node (.tip 1120) (.tip 1134) (.tip 1120) (.tip 1120)) (.node (.tip 1135) (.tip 1136) (.tip 1135) (.tip 1135))) (.node (.node (.tip 1141) (.tip 1145) (.tip 1141) (.tip 1141)) (.node (.tip 1148) (.tip 1151) (.tip 1148) (.tip 1148)) (.node (.tip 1156) (.tip 1160) (.tip 1156) (.tip 1156)) (.tip 1163)) (.node (.node (.tip 1165) (.tip 1169) (.tip 1165) (.tip 1165)) (.node (.tip 1178) (.tip 1192) (.tip 1178) (.tip 1178)) (.node (.tip 1199) (.tip 1213) (.tip 1199) (.tip 1199)) (.tip 1218)) (.node (.node (.tip 1224) (.tip 1230) (.tip 1224) (.tip 1224)) (.node (.tip 1242) (.tip 1254) (.tip 1242) (.tip 1242)) (.node (.tip 1258) (.tip 1266) (.tip 1258) (.tip 1258)) (.tip 1268)))) (.node (.node (.node (.node (.tip 1272) (.tip 1276) (.tip 1272) (.tip 1272)) (.node (.tip 1277) (.tip 1278) (.tip 1277) (.tip 1277)) (.node (.tip 1286) (.tip 1289) (.tip 1286) (.tip 1286)) (.node (.tip 1301) (.tip 1303) (.tip 1301) (.tip 1301))) (.node (.node (.tip 1315) (.tip 1326) (.tip 1315) (.tip 1315)) (.node (.tip 1327) (.tip 1329) (.tip 1327) (.tip 1327)) (.node (.tip 1330) (.tip 1331) (.tip 1330) (.tip 1330)) (.tip 1332)) (.node (.node (.tip 1343) (.tip 1374) (.tip 1343) (.tip 1343)) (.node (.tip 1380) (.tip 1383) (.tip 1380) (.tip 1380)) (.node (.tip 1385) (.tip 1386) (.tip 1385) (.tip 1385)) (.tip 1388)) (.node (.node (.tip 1389) (.tip 1390) (.tip 1389) (.tip 1389)) (.node (.tip 1397) (.tip 1400) (.tip 1397) (.tip 1397)) (.node (.tip 1402) (.tip 1404) (.tip 1402) (.tip 1402)) (.tip 1405))) (.node (.node (.node (.tip 1406) (.tip 1411) (.tip 1406) (.tip 1406)) (.node (.tip 1412) (.tip 1414) (.tip 1412) (.tip 1412)) (.node (.tip 1425) (.tip 1435) (.tip 1425) (.tip 1425)) (.node (.tip 1441) (.tip 1449) (.tip 1441) (.tip 1441))) (.node (.node (.tip 1450) (.tip 1452) (.tip 1450) (.tip 1450)) (.node (.tip 1453) (.tip 1454) (.tip 1453) (.tip 1453)) (.node (.tip 1455) (.tip 1457) (.tip 1455) (.tip 1455)) (.tip 1458)) (.node (.node (.tip 1476) (.tip 1477) (.tip 1476) (.tip 1476)) (.node (.tip 1483) (.tip 1486) (.tip 1483) (.tip 1483)) (.node (.tip 1491) (.tip 1493) (.tip 1491) (.tip 1491)) (.tip 1494)) (.node (.node (.tip 1504) (.tip 1505) (.tip 1504) (.tip 1504)) (.node (.tip 1506) (.tip 1507) (.tip 1506) (.tip 1506)) (.node (.tip 1518) (.tip 1519) (.tip 1518) (.tip 1518)) (.tip 1520))) (.node (.node (.node (.tip 1521) (.tip 1522) (.tip 1521) (.tip 1521)) (.node (.tip 1537) (.tip 1541) (.tip 1537) (.tip 1537)) (.node (.tip 1542) (.tip 1560) (.tip 1542) (.tip 1542)) (.node (.tip 1562) (.tip 1568) (.tip 1562) (.tip 1562))) (.node (.node (.tip 1570) (.tip 1571) (.tip 1570) (.tip 1570)) (.node (.tip 1572) (.tip 1574) (.tip 1572) (.tip 1572)) (.node (.tip 1575) (.tip 1581) (.tip 1575) (.tip 1575)) (.tip 1585)) (.node (.node (.tip 1598) (.tip 1599) (.tip 1598) (.tip 1598)) (.node (.tip 1600) (.tip 1601) (.tip 1600) (.tip 1600)) (.node (.tip 1612) (.tip 1613) (.tip 1612) (.tip 1612)) (.tip 1614)) (.node (.node (.tip 1616) (.tip 1617) (.tip 1616) (.tip 1616)) (.node (.tip 1618) (.tip 1620) (.tip 1618) (.tip 1618)) (.node (.tip 1621) (.tip 1622) (.tip 1621) (.tip 1621)) (.tip 1623))) (.node (.node (.node (.tip 1624) (.tip 1625) (.tip 1624) (.tip 1624)) (.node (.tip 1627) (.tip 1628) (.tip 1627) (.tip 1627)) (.node (.tip 1629) (.tip 1630) (.tip 1629) (.tip 1629)) (.node (.tip 1631) (.tip 1632) (.tip 1631) (.tip 1631))) (.node (.node (.tip 1633) (.tip 1634) (.tip 1633) (.tip 1633)) (.node (.tip 1635) (.tip 1665) (.tip 1635) (.tip 1635)) (.node (.tip 1670) (.tip 1677) (.tip 1670) (.tip 1670)) (.tip 1680)) (.node (.node (.tip 1691) (.tip 1723) (.tip 1691) (.tip 1691)) (.node (.tip 1729) (.tip 1732) (.tip 1729) (.tip 1729)) (.node (.tip 1734) (.tip 1735) (.tip 1734) (.tip 1734)) (.tip 1738)) (.node (.node (.tip 1740) (.tip 1741) (.tip 1740) (.tip 1740)) (.node (.tip 1744) (.tip 1748) (.tip 1744) (.tip 1744)) (.node (.tip 1754) (.tip 1756) (.tip 1754) (.tip 1754)) (.tip 1760)))) (.node (.node (.node (.node (.tip 1786) (.tip 1787) (.tip 1786) (.tip 1786)) (.node (.tip 1788) (.tip 1795) (.tip 1788) (.tip 1788)) (.node (.tip 1799) (.tip 1800) (.tip 1799) (.tip 1799)) (.node (.tip 1814) (.tip 1823) (.tip 1814) (.tip 1814))) (.node (.node (.tip 1824) (.tip 1828) (.tip 1824) (.tip 1824)) (.node (.tip 1840) (.tip 1844) (.tip 1840) (.tip 1840)) (.node (.tip 1870) (.tip 1871) (.tip 1870) (.tip 1870)) (.tip 1874)) (.node (.node (.tip 1875) (.tip 1879) (.tip 1875) (.tip 1875)) (.node (.tip 1881) (.tip 1896) (.tip 1881) (.tip 1881)) (.node (.tip 1905) (.tip 1914) (.tip 1905) (.tip 1905)) (.tip 1932)) (.node (.node (.tip 1940) (.tip 1941) (.tip 1940) (.tip 1940)) (.node (.tip 1944) (.tip 1945) (.tip 1944) (.tip 1944)) (.node (.tip 1946) (.tip 1956) (.tip 1946) (.tip 1946)) (.tip 1958))) (.node (.node (.node (.tip 1961) (.tip 1962) (.tip 1961) (.tip 1961)) (.node (.tip 1965) (.tip 1967) (.tip 1965) (.tip 1965)) (.node (.tip 1969) (.tip 1971) (.tip 1969) (.tip 1969)) (.node (.tip 1973) (.tip 1975) (.tip 1973) (.tip 1973))) (.node (.node (.tip 1994) (.tip 2000) (.tip 1994) (.tip 1994)) (.node (.tip 2001) (.tip 2023) (.tip 2001) (.tip 2001)) (.node (.tip 2024) (.tip 2025) (.tip 2024) (.tip 2024)) (.tip 2026)) (.node (.node (.tip 2032) (.tip 2038) (.tip 2032) (.tip 2032)) (.node (.tip 2042) (.tip 2087) (.tip 2042) (.tip 2042)) (.node (.tip 2088) (.tip 2089) (.tip 2088) (.tip 2088)) (.tip 2090)) (.node (.node (.tip 2091) (.tip 2092) (.tip 2091) (.tip 2091)) (.node (.tip 2093) (.tip 2095) (.tip 2093) (.tip 2093)) (.node (.tip 2096) (.tip 2097) (.tip 2096) (.tip 2096)) (.tip 2107))) (.node (.node (.node (.tip 2108) (.tip 2114) (.tip 2108) (.tip 2108)) (.node (.tip 2119) (.tip 2120) (.tip 2119) (.tip 2119)) (.node (.tip 2125) (.tip 2126) (.tip 2125) (.tip 2125)) (.node (.tip 2137) (.tip 2138) (.tip 2137) (.tip 2137))) (.node (.node (.tip 2149) (.tip 2150) (.tip 2149) (.tip 2149)) (.node (.tip 2158) (.tip 2160) (.tip 2158) (.tip 2158)) (.node (.tip 2161) (.tip 2162) (.tip 2161) (.tip 2161)) (.tip 2181)) (.node (.node (.tip 2182) (.tip 2183) (.tip 2182) (.tip 2182)) (.node (.tip 2184) (.tip 2221) (.tip 2184) (.tip 2184)) (.node (.tip 2223) (.tip 2225) (.tip 2223) (.tip 2223)) (.tip 2236)) (.node (.node (.tip 2240) (.tip 2241) (.tip 2240) (.tip 2240)) (.node (.tip 2242) (.tip 2253) (.tip 2242) (.tip 2242)) (.node (.tip 2254) (.tip 2257) (.tip 2254) (.tip 2254)) (.tip 2259))) (.node (.node (.node (.tip 2271) (.tip 2330) (.tip 2271) (.tip 2271)) (.node (.tip 2332) (.tip 2385) (.tip 2332) (.tip 2332)) (.node (.tip 2386) (.tip 2390) (.tip 2386) (.tip 2386)) (.tip 2392)) (.node (.node (.tip 2395) (.tip 2398) (.tip 2395) (.tip 2395)) (.node (.tip 2399) (.tip 2400) (.tip 2399) (.tip 2399)) (.node (.tip 2401) (.tip 2402) (.tip 2401) (.tip 2401)) (.tip 2404)) (.node (.node (.tip 2406) (.tip 2410) (.tip 2406) (.tip 2406)) (.node (.tip 2412) (.tip 2414) (.tip 2412) (.tip 2412)) (.node (.tip 2432) (.tip 2439) (.tip 2432) (.tip 2432)) (.tip 2472)) (.node (.node (.tip 2473) (.tip 2474) (.tip 2473) (.tip 2473)) (.node (.tip 2478) (.tip 2508) (.tip 2478) (.tip 2478)) (.node (.tip 2514) (.tip 2519) (.tip 2514) (.tip 2514)) (.tip 2526)))))

def s0 : Store4 := build4 bankFn idxTree

set_option maxRecDepth 65536 in
theorem idx_ok : allLt 2534 idxTree = true := by decide +kernel

set_option maxRecDepth 65536 in
def p0 : Prog := (q (q (q (q (pg 4 0x5ca223c075054511160b2839a88870b941cd444181ca0e6a21fc265033510f6032819a887707140cd4439868a066a21bc145033510d6162819a886707ec1cd443186f60e6a217c17b033510b617d819a8857056c0cd442985b6066a213c25b0335109602d839a884706ec1cd442186760e6a20fc13b0735107615d819a883702ec0cd44198476066a20bc03b0335105618d83728827046c0b94411853605ca207c09b02e5103610d81728817006c0b9440983e605ca203c13301d1101615980e8880702cc0744401846603a21ffc03304d10ff61b1820087f7058c10043f985c608021fbc0e304010fd6131800087e7018c00043f18386048a1f7c34302450fb60a1812287d70b0c09143e98186048a1f3c24302450f9602182a287c7068c15143e186460a8a1efc28304d10f76041826887b7080c13443d9800609a21ebc1b104010f56198820087a704c410043d1856200021e7c0b100010f361188000879700c400043c9802203a21e3c36901d10f160b4826887870ba413443c1845208021dfc02900010ef61c480008777062400043b984c200021dbc1a104010ed619080008767048400043b1854200021d7c0a100010eb611080008757008400043a9870200021d3c18104010e9618082008747040400043a1850200021cfc0810001) (pg 4 0x12bc14c44af895e003a257c19d00f912b6030806889570bcc0b944a981e605ca253c27302e5129603981728947074c0b944a186a60dca24fc15306e5127616983728937034c1b9449984a60dca24bc05302e512560d9817289270e4c0b94491832605ca247c2eb06e512360758372891709ac1b9448980d60dca243c1cb06e512161a581728907052c0b943fd87fa0e6a1fdc3fb07350fe61fc839a87ef0fdc1cd43f587ea066a1f9c3f303351206051812288ff088c091447d80460a8a23dc383054511e60c182a288ef0c0c151447583f2048a239c379024511c60bc812288df0be4091446d8672048a235c139024511a615c812288cf02e4151446584720a8a231c039054511861cc82a288bf066415143d787ae0e6a1eac3d507350f4e1e9839a87a30f440cd43cf879e066a1e6c3cd03350f2e1e5819a88bb1174091445d83220dca22dc45b0245116e188837288b31164091445982220dca22bc4570545115e148817288ab11541514455812205ca1e0c3c101d10efe1df8268877b0ef413443bb877609a21dcc3b904d1101e20382aa880b10141b5445388a60dca229c1f502451146228837288a30dd4091444f889e0dca227c175024511362268372889b0bd4091444b889605ca225c0f5054511262248172889309d41514447888e)) (q (pg 4 0x13426bc4d702d911be230846e8a1b0c3c1cb450b843a0df2284c03d070d141e01e82a68a0b043c1a7450388ae140e28184128a07140c184450389fe069a280c327082512b622e84ac880b101420a4405831e095a220c44107c9110605e808688df034414c4475800e0f921f3c3e700d10f9e1f3847588ea11be237844188820752220c44106a91106220814c8887110c202445f88be0a6227fc0bd027913f6064811289f70c2c27dc489045513e610e80a689ef112c27bc1ad09ef124413644f5836e1052279c21d067913c60d2821889df0c3c14b44ed89da053a276c28f055d12e625c8414897312e409744eb831e06ba274c44b09d306b407644e788ba0d22272c10f025d138e08780f689c30f54270c3d709c313840cf44e1890201e226fc12d01d9137626e841289bb137419544dd89ba049a26ec09d030d136e105802a89b30f5c07c44d789ae075226bc4c300ed12f625e8312897b12f416744d589aa09da26ac28f029d134e087809689a3112c07644cf899e0d3a267c10f05ed133621a810c8997063c19b44c988e60db2263c3ef0829131625880768987023c1bb44c1813a0b7225fc10f056d12f604780b68977043c1774437886e06e225cc10f036d12de00e83a2896b08740f344b389660e8a259c0bd047912c604780ee895f) (pg 4 0xf461e8843688870ff422143bd87a20ef21dcc3cf07710efe1df83f48ac70c3c18b4561861e085a2afc30f002d157618780ae8ab7043c0eb4559821e07ba29fc19d0a7d155e0ce815c899304742644555871e09ba1e3c18f078d116e0c7845a8aa7063c11b43a3807a0e8a2a8c03d020d150e04e85428a9f02740a3441d843a107225bc21d096d153610e81668a9708741134549843a0a1a2a3c21d01f9105606b84148a8b015c20a4459819e116222dc24f08b50f1e02783c68a87031c06d441d808e10722a0c2470839104e0d3841287cb081c1f243c580ba0f121d1c39d074514fe18e83a289930a741d143e7889a0f9a26bc44d09ad137e22584de88a31144264453d888e035229dc44700a9101e22382d4877b0ef40dc43f787ee022a1fdc3fb080d14e61fd82aa8a6f11740e4453588ba01a2299c449006914c622582ec8a5f11340ea452d88a603121e0c3c106d50fe61fc818a8a5711341aa4529889a0552293c45706110ee61dc80708a4b11241ca4523889208d2290c4490169116e22d81e88a3f11440b6451d888e095228dc44b00d91466225826c87e70fcc1454437877a10da28bc3f30215145622783348a2711441b64511889e06d21ddc3bb0091143e1dd824887eb0fd40b5445988b20842221c3c10885131e0db84c689af))) (q (q (pg 4 0x153e0ee854f87c2153e1e7854f879a153e1448018882f106c20bc4170a9f0f3c2a7c3cb0a9f153c260c4c10aef0c140b84575879a15d61e5815089e3002427845738a0a15ce1e982d8877f0ffc1dfc43d077d1486235811e876b125c1dac3b50a4115c62b882928ae310041fe43bd842a0ef600a85408a3f127c20244cf899e037a267c47f099f0f4c267c3d7099f133c06f44cf899e0b62267c4cf0a3d144e1f685128a3f11fc28fc49f0a211316262851e898b131413c443f887e0ef221dc1fd08770bf421dc43b03b110ee21d8158887710ec1de456f889215be23e83e48a67145c0254523842a148a1dac085076b04142a043b387660ed61da8298887311f421cc3670873073421cc4390a4110e621c85328873021421c456d892615b600685188ad703442b5c1d1043115a621b851889d31244274456783ca15022b2c3650a3111e623c83e4887310e42a043f5815a0fd60168540886f0cb421bc22d0a810f0615684068933126427a43c7852a0f1e08a83c68a7f00fc29f44c9807e1322259c03f09650e8e01f83a2896f00fc25b4541807e150220ec03f083914a6026852e87530ea429343c9807e0f2616083c984820e8a1dbc3b707930f2410443fb880614e2263c3f1098d10ce21983fa8887110c29443e788ba0f9a1fec3fd0781) (pg 4 0x135e06884d789ae11ba26bc04109af070426bc4d702a1135e01284d7824a135e26b823e89af135c13d44d789ae109e2478427884e1396272852c89cb139412c44e589ca055a272c4e505ad139605484e589ca156e2ad83e789860f9a262c447098b131416f44c588961316262825e89830f2423c454f8722153e00f854f843e153e002854f870a153e2a782be8a9f03842a7c54f06e1153e1e4835c899f133c06f44cf870a133a20bc417063d105e23a8450876b0d9c1da447581f611d60e0823e8a6f010429b455787220f2e00f83cb843e0f22262c24d098911461f5845187da11461eb845187a6135626a82d889ab135422844c587d213161f684c587ae13161ea84c487bf0f7c1dc440f81a20d621fec3e907fb0fb41fec3d707fb0f541fec24d04f115a607385688867045c219c197086710cc125444585a211161b08445888a0a62222c3c904f9100601b840182de10062008445888a0ff2222c0cd088b1114207c3d501f1104624f8538874705041d1c0c107450eae1d58150876311ac0af43af875e0ec61d8809287c30c641f0c3e108231044207c40f07970f3c1e5c3cb0aaf155c23a45578aae105e2358417882e0a7a20bc10905e10f861f08417890a02fa1f0c3e1082f11ac14f43e182560f8608483e187c2105e23e8417882e)) (q (pg 4 0x122c262448b8916108602284218842153e2a7831e8a9f01442a7c54f08eb11d4271c4e30a59138e271815689c7138c1ab44e389c60b5a271c4e30987130c202c4050a5510162028512880b0ad42024421808a108624584218842037a210c3e908430fac210c3ed084310841d3c3d7074f0f4c1d3c3a70ac30c342b0c56105b115862b98561899e15862b081ce8ac307dc2b0c5610a5314a429545298a521146228843288a311441fc445181f61142262c46d098b1124262c4c501bd131622384c5898a0b7a262c44b098b131412f44c583e2131613884c587d213161f584c5863213161f684c5813e13161eb84c587a613161d284c5874e1316262833e898b0024262c557098b09f4262c4c5096312c418f44b1861a12c625882d8896315cc258c4cf096312c403744b189620b3a258c02f096308bc258c1f709630b84258c4b107fb02241fec3fd08b311640cf445981a2116622c846e88b3116400c4459804a11661a8845988b214aa22cc459087511660d4845988b2128625083c68943128422dc2a908b5131618c84c58aae131616384c582fa131613e84c584ba131600484c58892131626280de898b111c262c4c505bd131622584c5898a097a262c3e3098b0fa4262c3ed098b1084262c051098b153c262c475098b131426bc4d7033d) (pg 4 0x14fa264c01f099112de00f84b688c7007c231c46309ff13fc1d4c3a90965145e1928516875300241d445178952101a201c1970807045c201c4030195100e20182ca885304b428e4497892e10a21d9c2250a8112e622e84b9897210c21f1c4bb07c70f5413c43b9814a0ee2293c4630a4d148e25a8406885b0cbc29a4537819214da218c329086303242734535808214d2293c0090a4d100e20184308a230e142884571806e15c609b85718ae21512256c1290959102e205842d885a1472216c42d080d11f623e8523810a148a283c50707c715441f1442b895210ae2158406885710ac025442b88560a62215c42b07670ecc28b444f88ba113a278c46309e10e7e1cf844489e313c400c444588c21112214c42908710ed623e83b4889f113c2434499889e1262232c46508f115ae230856a8a6b11c429ac3290a6910c621885388a3f0ab40494487890e147a1f8c46b07e30fc408f43e387e6084a2abc49f09e90fc618c83f188ae0fc61f885578aae037a2abc5570add0fc618c83f187e20f8e1f184c087c70c341f144c18982105a260c3f109830c6426043e389820c7a260c45709830e44260c01f0983087c26043f187de0fc61f483f186320fc61f883e388960f8e1f18447888e1126224848b8916097a245c48b05bd122e24580de8917)))) (q (q (q (pg 4 0xf5c2b2c565098d15962b285728acb15941f144df88d6137e26f811e88c3115c230c461033d125624a8485890a132622b84c989921402264c4c90a05132626484dc89930d84264c1e3099114ae09a852a8827115c209c4830827118c20943b380f60ece146853089bf115c2b744638906118e10f84638482118a23bc47707c915961c685648ad702942b543a38746039a214c0e708530344214c42909bd10a620484288803100427e440188021512200c0130801148e29183d88a470ab4291c52300cd159e1068566880f06141fb4435841e10d60738435892210d61568435894e10d621a8518886b10d428e4435886a101a21ac43507650f6624883d9855a1342230c46107b303441ec445f81ba117e13e845f841e117e22f83df87be14f21efc3df02310f7e21783de878b13241e2451f8922147e253851e895f12bc28b44af864a12ba1ecc1ad07b3112c1ecc2fd07b307f41ecc0e707b30f641f243d987b20d621ecc3d909ed13fe22584ff89fe0f9227fc1fd09fd0f6e13e83db81ba0f6e1ed801887b70f6c14c43db87b60ee21ecc3d907a113fe27f843a87f70fec20a43fb87f6032a214c12d08530bf4214c1fd0853083c214c42906b110a61ee842887bb0f7421f44ff87b205621d1c01f07450f2600f83c8878b007c1e2453f803e) (pg 4 0x154e2a9836e8aa707dc2a9c5530997132c22144d587d6135607384d5892613561a684d589aa0b7a226c48f089b137c226c44d05bd1136226852f8a5e12e625c80de897312e402f44b9897206fa25cc4b9033d14be1f5852f869a14be29782de8a5f039c297c49109ab135420d44d586b6135612284d589aa14c226ac4d509a113561b284d5871a135626a852f87d214be0fb852e89eb127427ac18d09eb0fbc27ac3eb09eb113427ac4d509e913561eb857288e711cc26a4443888613f21dac46b06bd125e0738497811a125e24b83b58ada0ed225cc49d0971131e13e84c78012131e24184c7898e0f6a263c4c70031131e07884c7898e149a263c2c1098f131c15e44c7848212da24cc1170933065c24cc499098d126624c84118822092a20dc41b0901106e20d83cf88320f3e1e784f1879a13c61a384f184fa13c2240c48104bd120624082de8903137c240c48108c1120624084bb8976037a25dc47f0977124425dc44b0977039c25dc48f097712ec2b244bb866612ee24f84bb893a12ee25d84a48977011425dc4bb0a57055c295c1f70a5714ac29644bb883e12ee1eb84bb87a612ee1d284bb87aa12ee26984bb8a0a12ee25d84138ab2104e20980d88827104c03c441387ee104e0a480aa894b129419f44a5894a104a2b2c4810acb)) (q (pg 4 0x118e1e4846388c6120e241842b801210ae13e842b841e10ae183842b804e10aa23fc39108ff016423fc3cb09bd1236246847f893e151226fc4df08ff11fc1f6447f81f611fe23f80de88ff11fc239c30d08e70f4c239c3d708e50fb61f6825e87db0fb427443b389260eca274c4e90a41155e246855689d3123c274c34109d3087c274c44b09d3137c274c4e905bd13a607384e989d21352274c0d109d313a41f5c3eb07df0fbc27ac4f501bd13d61c884f5884613d627a805e89eb13d4263c457098f131c0df44c7898e0f92263c493098f0ecc263c4c70ae9131e263849986b6126624c833e8933141424cc04509330c2c24c450587ae14161e9850587221416073850584fa141626985058a0a12fe25f856b8ad615ca2b5c56b01b115ae1b2856b8ad614622b5c56b0ad115ae1c6856b8ad60eae1d5833e87570c2c1d5c3ab09f50eae0a483128aeb039c2bac4930aeb0ecc2bac0d10aeb087c2bac27d0aeb09742bac57507570eac1d6c3ad09a10eb61d68436875b07441d6c3ad00310eb61d6853f8a7e143e22b850f83c2143e0de850f8a1e13fa274c34d09d3039c274c4e9083513a61ad84e889ab135416f44d589aa113226ac1eb09ab13541f4c3e9033d0fa61f483e387ae0f8e1f1805e87c703241f1c2cd07c70f8c27043e387c6) (pg 4 0x14161b2850580de14161b785058a0a136626c851889b3136406c44d989b2067a26cc38d09b3052426c44ed81ce13b61eb84ed87a613b623884ed80b213b621484ed89da067a276c0c909db13b425e44ed892613b627681be89db0ca4276c4ed086113b627680d8897b12f429844bd897a134225ec365097b0e3425ec4bd05b112460d58491859212461c5849180b2124624884a6892301ec248c1db09230f2421a44a7855a129e2538491892213ce22584f389e60f62279c4f30a4513ce279806689e713cc07344f389e60b9a279c4f304cd13ce15284f3844a13ce27985478a8e142e28585498a92152e2a584f989f215362a684b5896a0ebe1d783f387e614721f9c3f3096d0fce1f9850687e70fcc1eec3dd087b10f41df443d887a0ffe1ff840f881e147a207c40f07870f0c20e43c387860eea1e1c28d078709441e1c00b07870f0c22ac455088311042a1444188820252220c19508810ebe24883af894e0ebe15683ae8a47129c29143a1874211fa1d0c38b07430e841e043a187420f361e6841988320f861f084a9895204fa254c325095312a4284c0090a13142422f45098a1212ba284c5090aa31544299c2ad0a650f061e0847e87830e2c1e0c21f07830f0419f43c187920f0619283c189520f061e084628783083c1e04463864a))) (q (q (pg 4 0x10c6238843180b210c619484318862127624e84ff89fe139a27fc4ff01fd13fe0d484ff88ae13fe06884fe877b0ccc1dec3bd0937126c2b3449b871a126e096849b89360c4a24dc0c90937126c13f449b893614922b3c20f0acf039c2b3c5670a75159e2b3851c8acf08942b3c4090acf159c28c452586ce14960968525839a149629283f48a4b14940ef45118a221342288c5110a3514462048511862a1472292c2050a49127e24f85108947128c255c4ab07890e8e1d1852287470e8c1ec45238a46129a291c3250a4512261c8848988a6122624483a089131224286c4710a1b1174286c50d08fd143628685638ac615762ae84ef89de11b610f846d889611b623683d387a60f5e1eb84238846124622b849189220f261e4805e87930c2c1e4c3c9083f107c1f2441f8206107e20f84ec883f0d6c20fc07b083f107c26dc4db037d136e19484db89b615562aa80d88aab155403745558aaa13ae27583b7876e0fea1dbc3b709cd107e277841f8616107e244841f883e00aa20fc41f09f5107e225841f883e0f9220fc103083f039c20fc41f074b0f5c1d2c3d3074b0e941eac3d50abf114c2afc4710abf11742afc55f089f07ac227c493089f113c1fb444f88d6113e227811e889f15bc227c44f01bd113e22784ce889f113c282c5050aad) (pg 4 0x11f623e831288fb11f41d84435871610d610f843580f610d60ed8435886a12b625684018802118e231817e880312b4200c20f0803100428bc517067d1006244840180f610060ed8401895a100621a84018716100610f8401871a1006096840188020ef2200c48f0803114c200c47108030cbc200c0c908031004273440188ba100609b8400877b118c03f44ad80f612b60ed84ad886a12b6256805e895b12b41de44ad892612b60f584ad83b612b603d84ad86b612b610784ad81ce12b613e84ad88e212b624484ad865e12b6256849788ba125e247849788a6125e0bb8497826e125e22584978616125e24b8544892f125c246c48d0adb10942b6c56d0817102c28c440b88161502205c36508170894205c40b085f10bc29d442f885e0f92217c1ed085f10bc269c10309a7134c04c44d382c2134e269840289a7134c2acc559080f101c06f4407880e00aa203c4070a29109622e8425891e10962298425861610961c68425884a15c2246c45d091b114c246c48d01bd125e249849781ce125e24b849d811a127624e8518893b0e3424ec12d093b0ec418943b181920ec21dec07b077b076c1dec435077b0ef402f43bd83b60ef603d83bd89120ef619783bd88ba0ef624783bd88a60ef609b83bd86160ef61de8544877b0ef424ec431037d)) (q (pg 4 0xcbc21ac38b086b016421ac21f086b039c21ac43507470e8c214c42907670ecc2b743b3876614d629a837e8adf112c2b7c4570adf15bc1f2456f820615be02c856f871615be1d1856f81ce15be0bb856f8ade10b621681fe885b10b4249c49306fd124e249849f893e14c224fc365093f127c235c46b05fd11ae235839f873e13421cfc39f06bd0e7e1cf83f4873f08941cfc39f08ef115c23bc47707c911de23b847b81c211ee23d84a38582128e14284a3894612522b7c56f076910a602c8429886a10a62148471843e11c61c58471874611c6238845d89121176197845d88ba14de29b83bc88bb016422ec42908bb039c22ec47108bb1174247c48f08a7114c218c32f08630c2c218c4310a8910c6218847c88630ecc218c431084910c610684318862146e29b827e884b039c212c137084b0cbc212c4250a3510961c68425884a0c4a212c0c9084b14d413f447d88ba11f6247847d88a611f623e854488fb016423ec42908fb083c23ec0e708fb071c23ec32f08fb11f4212c431084b1094204c40909a11026204851a88131024266c493099b133428e447d841e11f6073847d889611f623e85118a221342288c511081b10341f2447d88ba11f6247847d88a611f623e854488fb0ccc23ec30b08fb0d9c23ec13708fb0e3423ec47d07e9) (q (pg 1 0x11a6234845788ae0c7a22bc4570897112c232446980b211a6234846788ce137e1e584de88d311a4244c4670911137e26f831e89130f2c244c489086b) (pg 0 0x7041f8c3f1047d0fc61f883cb8796097a1e5c39107970f2c234c4690a41))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem bank_eval_ok : (runProg 5 (evenMask 5) (s0, get4 s0 0) p0).2 = 3533700974855727115575304012197301215547805916116298413658331837548855808 := by decide +kernel

end ZH5BoolLeaf

open ReplayFast ZH5BoolLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  have hb : Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.zh5BankH3 = bankFn := Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.zh5BankH3
  have hs0 : Good4 f s0 := by
    unfold s0
    rw [← hb]
    exact good4_build4 hf idxTree idx_ok
  have res : Sat f 3533700974855727115575304012197301215547805916116298413658331837548855808 := finish_target 5 5 hs0 p0 bank_eval_ok
  obtain ⟨k, hk, hok⟩ := res
  have hlo : k < 242 := by
    by_contra! hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3533700974855727115575304012197301215547805916116298413658331837548855808 < 2^242 by decide +kernel) (Nat.pow_le_pow_right (by decide) hge))] at hk
    contradiction
  have hc := (show ∀ z : Fin 242, (3533700974855727115575304012197301215547805916116298413658331837548855808 : Nat).testBit z.val = true → z.val = 9 ∨ z.val = 17 ∨ z.val = 41 ∨ z.val = 47 ∨ z.val = 56 ∨ z.val = 62 ∨ z.val = 112 ∨ z.val = 138 ∨ z.val = 153 ∨ z.val = 163 ∨ z.val = 177 ∨ z.val = 216 ∨ z.val = 222 ∨ z.val = 241 by decide +kernel) ⟨k, hlo⟩ hk
  dsimp only at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · rw [h0] at hok; exact Bool.noConfusion (j3.symm.trans hok)
  · rw [h1] at hok; exact Bool.noConfusion (j4.symm.trans hok)
  · rw [h2] at hok; exact Bool.noConfusion (j6.symm.trans hok)
  · rw [h3] at hok; exact Bool.noConfusion (j8.symm.trans hok)
  · rw [h4] at hok; exact Bool.noConfusion (j11.symm.trans hok)
  · rw [h5] at hok; exact Bool.noConfusion (j12.symm.trans hok)
  · rw [h6] at hok; exact Bool.noConfusion (j2.symm.trans hok)
  · rw [h7] at hok; exact Bool.noConfusion (j13.symm.trans hok)
  · rw [h8] at hok; exact Bool.noConfusion (j9.symm.trans hok)
  · rw [h9] at hok; exact Bool.noConfusion (j14.symm.trans hok)
  · rw [h10] at hok; exact Bool.noConfusion (j1.symm.trans hok)
  · rw [h11] at hok; exact Bool.noConfusion (j7.symm.trans hok)
  · rw [h12] at hok; exact Bool.noConfusion (j10.symm.trans hok)
  · rw [h13] at hok; exact Bool.noConfusion (j5.symm.trans hok)
