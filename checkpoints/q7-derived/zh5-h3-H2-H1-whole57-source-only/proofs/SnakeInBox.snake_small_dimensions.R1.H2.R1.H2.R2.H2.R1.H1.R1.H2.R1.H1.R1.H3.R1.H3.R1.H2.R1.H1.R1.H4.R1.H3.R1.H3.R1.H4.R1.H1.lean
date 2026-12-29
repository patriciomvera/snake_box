import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
def idxTree : Idx4 := (.node (.node (.node (.node (.node (.tip 0) (.tip 1) (.tip 0) (.tip 0)) (.node (.tip 9) (.tip 13) (.tip 9) (.tip 9)) (.node (.tip 14) (.tip 15) (.tip 14) (.tip 14)) (.tip 17)) (.node (.node (.tip 21) (.tip 35) (.tip 21) (.tip 21)) (.node (.tip 36) (.tip 37) (.tip 36) (.tip 36)) (.node (.tip 42) (.tip 43) (.tip 42) (.tip 42)) (.tip 57)) (.node (.node (.tip 58) (.tip 60) (.tip 58) (.tip 58)) (.node (.tip 64) (.tip 65) (.tip 64) (.tip 64)) (.node (.tip 81) (.tip 83) (.tip 81) (.tip 81)) (.tip 93)) (.node (.node (.tip 96) (.tip 97) (.tip 96) (.tip 96)) (.node (.tip 105) (.tip 106) (.tip 105) (.tip 105)) (.tip 107) (.tip 108))) (.node (.node (.node (.tip 109) (.tip 110) (.tip 109) (.tip 109)) (.node (.tip 112) (.tip 119) (.tip 112) (.tip 112)) (.node (.tip 157) (.tip 180) (.tip 157) (.tip 157)) (.tip 181)) (.node (.node (.tip 182) (.tip 190) (.tip 182) (.tip 182)) (.node (.tip 196) (.tip 197) (.tip 196) (.tip 196)) (.node (.tip 198) (.tip 199) (.tip 198) (.tip 198)) (.tip 206)) (.node (.node (.tip 217) (.tip 219) (.tip 217) (.tip 217)) (.node (.tip 227) (.tip 228) (.tip 227) (.tip 227)) (.node (.tip 235) (.tip 240) (.tip 235) (.tip 235)) (.tip 245)) (.node (.node (.tip 248) (.tip 249) (.tip 248) (.tip 248)) (.node (.tip 250) (.tip 255) (.tip 250) (.tip 250)) (.tip 257) (.tip 258))) (.node (.node (.node (.tip 269) (.tip 270) (.tip 269) (.tip 269)) (.node (.tip 271) (.tip 276) (.tip 271) (.tip 271)) (.node (.tip 277) (.tip 278) (.tip 277) (.tip 277)) (.tip 279)) (.node (.node (.tip 280) (.tip 295) (.tip 280) (.tip 280)) (.node (.tip 298) (.tip 302) (.tip 298) (.tip 298)) (.node (.tip 310) (.tip 326) (.tip 310) (.tip 310)) (.tip 329)) (.node (.node (.tip 340) (.tip 341) (.tip 340) (.tip 340)) (.node (.tip 342) (.tip 343) (.tip 342) (.tip 342)) (.node (.tip 344) (.tip 345) (.tip 344) (.tip 344)) (.tip 346)) (.node (.node (.tip 347) (.tip 348) (.tip 347) (.tip 347)) (.node (.tip 349) (.tip 350) (.tip 349) (.tip 349)) (.tip 351) (.tip 352))) (.node (.node (.node (.tip 353) (.tip 354) (.tip 353) (.tip 353)) (.node (.tip 356) (.tip 358) (.tip 356) (.tip 356)) (.node (.tip 378) (.tip 402) (.tip 378) (.tip 378)) (.tip 418)) (.node (.node (.tip 440) (.tip 456) (.tip 440) (.tip 440)) (.node (.tip 457) (.tip 458) (.tip 457) (.tip 457)) (.node (.tip 489) (.tip 497) (.tip 489) (.tip 489)) (.tip 498)) (.node (.node (.tip 499) (.tip 500) (.tip 499) (.tip 499)) (.node (.tip 501) (.tip 502) (.tip 501) (.tip 501)) (.tip 504) (.tip 505)) (.node (.node (.tip 507) (.tip 510) (.tip 507) (.tip 507)) (.node (.tip 525) (.tip 526) (.tip 525) (.tip 525)) (.tip 542) (.tip 543)))) (.node (.node (.node (.node (.tip 556) (.tip 560) (.tip 556) (.tip 556)) (.node (.tip 561) (.tip 576) (.tip 561) (.tip 561)) (.node (.tip 589) (.tip 590) (.tip 589) (.tip 589)) (.tip 596)) (.node (.node (.tip 597) (.tip 599) (.tip 597) (.tip 597)) (.node (.tip 600) (.tip 602) (.tip 600) (.tip 600)) (.node (.tip 618) (.tip 629) (.tip 618) (.tip 618)) (.tip 645)) (.node (.node (.tip 648) (.tip 651) (.tip 648) (.tip 648)) (.node (.tip 655) (.tip 658) (.tip 655) (.tip 655)) (.node (.tip 661) (.tip 666) (.tip 661) (.tip 661)) (.tip 668)) (.node (.node (.tip 670) (.tip 672) (.tip 670) (.tip 670)) (.node (.tip 673) (.tip 684) (.tip 673) (.tip 673)) (.tip 688) (.tip 695))) (.node (.node (.node (.tip 696) (.tip 706) (.tip 696) (.tip 696)) (.node (.tip 707) (.tip 709) (.tip 707) (.tip 707)) (.node (.tip 710) (.tip 711) (.tip 710) (.tip 710)) (.tip 712)) (.node (.node (.tip 742) (.tip 756) (.tip 742) (.tip 742)) (.node (.tip 759) (.tip 761) (.tip 759) (.tip 759)) (.node (.tip 772) (.tip 773) (.tip 772) (.tip 772)) (.tip 809)) (.node (.node (.tip 812) (.tip 813) (.tip 812) (.tip 812)) (.node (.tip 814) (.tip 823) (.tip 814) (.tip 814)) (.node (.tip 829) (.tip 846) (.tip 829) (.tip 829)) (.tip 866)) (.node (.node (.tip 873) (.tip 879) (.tip 873) (.tip 873)) (.node (.tip 897) (.tip 899) (.tip 897) (.tip 897)) (.tip 900) (.tip 915))) (.node (.node (.node (.tip 918) (.tip 921) (.tip 918) (.tip 918)) (.node (.tip 922) (.tip 938) (.tip 922) (.tip 922)) (.node (.tip 951) (.tip 954) (.tip 951) (.tip 951)) (.tip 963)) (.node (.node (.tip 971) (.tip 997) (.tip 971) (.tip 971)) (.node (.tip 1010) (.tip 1011) (.tip 1010) (.tip 1010)) (.node (.tip 1015) (.tip 1018) (.tip 1015) (.tip 1015)) (.tip 1021)) (.node (.node (.tip 1024) (.tip 1045) (.tip 1024) (.tip 1024)) (.node (.tip 1046) (.tip 1051) (.tip 1046) (.tip 1046)) (.node (.tip 1052) (.tip 1061) (.tip 1052) (.tip 1052)) (.tip 1062)) (.node (.node (.tip 1066) (.tip 1067) (.tip 1066) (.tip 1066)) (.node (.tip 1076) (.tip 1078) (.tip 1076) (.tip 1076)) (.tip 1080) (.tip 1083))) (.node (.node (.node (.tip 1087) (.tip 1088) (.tip 1087) (.tip 1087)) (.node (.tip 1090) (.tip 1095) (.tip 1090) (.tip 1090)) (.node (.tip 1097) (.tip 1100) (.tip 1097) (.tip 1097)) (.tip 1101)) (.node (.node (.tip 1104) (.tip 1105) (.tip 1104) (.tip 1104)) (.node (.tip 1114) (.tip 1120) (.tip 1114) (.tip 1114)) (.node (.tip 1121) (.tip 1123) (.tip 1121) (.tip 1121)) (.tip 1126)) (.node (.node (.tip 1134) (.tip 1135) (.tip 1134) (.tip 1134)) (.node (.tip 1136) (.tip 1141) (.tip 1136) (.tip 1136)) (.tip 1145) (.tip 1148)) (.node (.node (.tip 1150) (.tip 1159) (.tip 1150) (.tip 1150)) (.node (.tip 1162) (.tip 1166) (.tip 1162) (.tip 1162)) (.tip 1184) (.tip 1186)))) (.node (.node (.node (.node (.tip 1188) (.tip 1208) (.tip 1188) (.tip 1188)) (.node (.tip 1209) (.tip 1213) (.tip 1209) (.tip 1209)) (.node (.tip 1228) (.tip 1233) (.tip 1228) (.tip 1228)) (.tip 1241)) (.node (.node (.tip 1255) (.tip 1262) (.tip 1255) (.tip 1255)) (.node (.tip 1266) (.tip 1298) (.tip 1266) (.tip 1266)) (.node (.tip 1306) (.tip 1312) (.tip 1306) (.tip 1306)) (.tip 1315)) (.node (.node (.tip 1322) (.tip 1349) (.tip 1322) (.tip 1322)) (.node (.tip 1352) (.tip 1355) (.tip 1352) (.tip 1352)) (.node (.tip 1359) (.tip 1368) (.tip 1359) (.tip 1359)) (.tip 1395)) (.node (.node (.tip 1401) (.tip 1404) (.tip 1401) (.tip 1401)) (.node (.tip 1412) (.tip 1419) (.tip 1412) (.tip 1412)) (.tip 1427) (.tip 1433))) (.node (.node (.node (.tip 1434) (.tip 1435) (.tip 1434) (.tip 1434)) (.node (.tip 1440) (.tip 1449) (.tip 1440) (.tip 1440)) (.node (.tip 1475) (.tip 1476) (.tip 1475) (.tip 1475)) (.tip 1477)) (.node (.node (.tip 1480) (.tip 1515) (.tip 1480) (.tip 1480)) (.node (.tip 1518) (.tip 1519) (.tip 1518) (.tip 1518)) (.node (.tip 1523) (.tip 1524) (.tip 1523) (.tip 1523)) (.tip 1538)) (.node (.node (.tip 1539) (.tip 1540) (.tip 1539) (.tip 1539)) (.node (.tip 1541) (.tip 1542) (.tip 1541) (.tip 1541)) (.node (.tip 1571) (.tip 1572) (.tip 1571) (.tip 1571)) (.tip 1573)) (.node (.node (.tip 1574) (.tip 1578) (.tip 1574) (.tip 1574)) (.node (.tip 1582) (.tip 1583) (.tip 1582) (.tip 1582)) (.tip 1585) (.tip 1590))) (.node (.node (.node (.tip 1601) (.tip 1612) (.tip 1601) (.tip 1601)) (.node (.tip 1613) (.tip 1614) (.tip 1613) (.tip 1613)) (.node (.tip 1616) (.tip 1617) (.tip 1616) (.tip 1616)) (.tip 1619)) (.node (.node (.tip 1620) (.tip 1621) (.tip 1620) (.tip 1620)) (.node (.tip 1622) (.tip 1625) (.tip 1622) (.tip 1622)) (.node (.tip 1627) (.tip 1629) (.tip 1627) (.tip 1627)) (.tip 1631)) (.node (.node (.tip 1633) (.tip 1635) (.tip 1633) (.tip 1633)) (.node (.tip 1659) (.tip 1663) (.tip 1659) (.tip 1659)) (.node (.tip 1669) (.tip 1681) (.tip 1669) (.tip 1669)) (.tip 1684)) (.node (.node (.tip 1686) (.tip 1687) (.tip 1686) (.tip 1686)) (.node (.tip 1693) (.tip 1719) (.tip 1693) (.tip 1693)) (.tip 1720) (.tip 1721))) (.node (.node (.node (.tip 1722) (.tip 1723) (.tip 1722) (.tip 1722)) (.node (.tip 1731) (.tip 1732) (.tip 1731) (.tip 1731)) (.node (.tip 1733) (.tip 1734) (.tip 1733) (.tip 1733)) (.tip 1735)) (.node (.node (.tip 1736) (.tip 1751) (.tip 1736) (.tip 1736)) (.node (.tip 1752) (.tip 1753) (.tip 1752) (.tip 1752)) (.node (.tip 1754) (.tip 1756) (.tip 1754) (.tip 1754)) (.tip 1759)) (.node (.node (.tip 1784) (.tip 1785) (.tip 1784) (.tip 1784)) (.node (.tip 1786) (.tip 1788) (.tip 1786) (.tip 1786)) (.tip 1799) (.tip 1811)) (.node (.node (.tip 1817) (.tip 1844) (.tip 1817) (.tip 1817)) (.node (.tip 1870) (.tip 1871) (.tip 1870) (.tip 1870)) (.tip 1873) (.tip 1894)))) (.node (.node (.node (.node (.tip 1918) (.tip 1921) (.tip 1918) (.tip 1918)) (.node (.tip 1946) (.tip 1953) (.tip 1946) (.tip 1946)) (.node (.tip 1955) (.tip 1957) (.tip 1955) (.tip 1955)) (.tip 1963)) (.node (.node (.tip 1964) (.tip 1965) (.tip 1964) (.tip 1964)) (.node (.tip 1967) (.tip 1968) (.tip 1967) (.tip 1967)) (.node (.tip 1969) (.tip 1970) (.tip 1969) (.tip 1969)) (.tip 1971)) (.node (.node (.tip 1972) (.tip 1973) (.tip 1972) (.tip 1972)) (.node (.tip 1975) (.tip 2006) (.tip 1975) (.tip 1975)) (.node (.tip 2012) (.tip 2014) (.tip 2012) (.tip 2012)) (.tip 2018)) (.node (.node (.tip 2019) (.tip 2022) (.tip 2019) (.tip 2019)) (.node (.tip 2024) (.tip 2025) (.tip 2024) (.tip 2024)) (.tip 2026) (.tip 2030))) (.node (.node (.node (.tip 2032) (.tip 2049) (.tip 2032) (.tip 2032)) (.node (.tip 2057) (.tip 2077) (.tip 2057) (.tip 2057)) (.node (.tip 2082) (.tip 2088) (.tip 2082) (.tip 2082)) (.tip 2093)) (.node (.node (.tip 2098) (.tip 2107) (.tip 2098) (.tip 2098)) (.node (.tip 2113) (.tip 2117) (.tip 2113) (.tip 2113)) (.node (.tip 2118) (.tip 2119) (.tip 2118) (.tip 2118)) (.tip 2120)) (.node (.node (.tip 2121) (.tip 2125) (.tip 2121) (.tip 2121)) (.node (.tip 2137) (.tip 2149) (.tip 2137) (.tip 2137)) (.node (.tip 2158) (.tip 2161) (.tip 2158) (.tip 2158)) (.tip 2162)) (.node (.node (.tip 2181) (.tip 2182) (.tip 2181) (.tip 2181)) (.node (.tip 2185) (.tip 2186) (.tip 2185) (.tip 2185)) (.tip 2188) (.tip 2189))) (.node (.node (.node (.tip 2213) (.tip 2218) (.tip 2213) (.tip 2213)) (.node (.tip 2219) (.tip 2240) (.tip 2219) (.tip 2219)) (.node (.tip 2241) (.tip 2242) (.tip 2241) (.tip 2241)) (.tip 2243)) (.node (.node (.tip 2244) (.tip 2245) (.tip 2244) (.tip 2244)) (.node (.tip 2252) (.tip 2253) (.tip 2252) (.tip 2252)) (.node (.tip 2257) (.tip 2259) (.tip 2257) (.tip 2257)) (.tip 2263)) (.node (.node (.tip 2264) (.tip 2269) (.tip 2264) (.tip 2264)) (.node (.tip 2272) (.tip 2274) (.tip 2272) (.tip 2272)) (.node (.tip 2276) (.tip 2277) (.tip 2276) (.tip 2276)) (.tip 2278)) (.node (.node (.tip 2279) (.tip 2305) (.tip 2279) (.tip 2279)) (.node (.tip 2309) (.tip 2317) (.tip 2309) (.tip 2309)) (.tip 2326) (.tip 2328))) (.node (.node (.node (.tip 2331) (.tip 2342) (.tip 2331) (.tip 2331)) (.node (.tip 2364) (.tip 2365) (.tip 2364) (.tip 2364)) (.node (.tip 2368) (.tip 2369) (.tip 2368) (.tip 2368)) (.tip 2383)) (.node (.node (.tip 2385) (.tip 2386) (.tip 2385) (.tip 2385)) (.node (.tip 2387) (.tip 2388) (.tip 2387) (.tip 2387)) (.node (.tip 2389) (.tip 2391) (.tip 2389) (.tip 2389)) (.tip 2394)) (.node (.node (.tip 2397) (.tip 2399) (.tip 2397) (.tip 2397)) (.node (.tip 2401) (.tip 2405) (.tip 2401) (.tip 2401)) (.tip 2411) (.tip 2413)) (.node (.node (.tip 2414) (.tip 2447) (.tip 2414) (.tip 2414)) (.node (.tip 2456) (.tip 2481) (.tip 2456) (.tip 2456)) (.tip 2497) (.tip 2514)))))

def s0 : Store4 := build4 bankFn idxTree

set_option maxRecDepth 65536 in
theorem idx_ok : allLt 2534 idxTree = true := by decide +kernel

set_option maxRecDepth 65536 in
def p0 : Prog := (q (q (q (q (pg 4 0x38a1fdc3fb00750fee0ca826287f30fe401d43f9862a098a1fbc3f700750fde08a826287eb019406d43f3838a036a1f8c0a501b50fbe11280da87db009412d43eb810a036a1f4c20501b50f9e00280da87cb07ec06d43e382f6036a1f0c2fb01b50f7e07d80da87bb09ec06d43db80f6096a1ecc1db04b50f5e0ad825a87ab0b6c12d43d380b608ea1e8c1bb04750f3e19d823a879b04ec11d43cb857600ea1e4c0bb00750f1e0a98030878b0b4c01843c381a606421e0c25303210efe0c58200877b0c2c10043bb821608021dcc28b04010ede0458000876b082c00043b38016038a1d8c1e301c50ebe0b18262875b0b8c13143ab864600c21d4c12303210e9e04c8200874b086410043a3803208021d0c1f100010e7e0b88000873b0bc4000439b81e200021ccc1b103210e5e1988190872b04c40184393856200c21c8c0b100610e3e1188190871b0ca4100438b825208021c4c2a904010e1e0548200870b02241004383841208021c0c00904010dfe0f0800086fb0584000437b85c200021bcc0e100010dde160820086eb03041004373848208021b8c04104010dbe0d0820086db0c84100436b824208021b4c2a104010d9e050820086cb08841004363804208021b0c18104010d7e180820086bb0404100435b850208021acc0810001) (pg 4 0x86c01d445d803600ea22dc17304751166179823a88af03cc11d445584e600ea229c073007511460e9803a889f014c01d444d836600ea225c33300751126049823a888f084c11d4445802608ea221c1eb04750efe1df80da877b0ef406d43bb8776036a1dcc3b901b50ede1db825a876b0ed412d444180c6038a21fc1c301c510f61a180e28877050c13144398586098a21bc0c304c510d612180e28867010c07144318346038a217c2a304c510b605182628857088c13144298046098a213c18304c5109603c80e288470764071442182b2038a20fc2d904c5107606c826288370964131441980b2098a20bc1b904c5105619c8262874f0e9c06d43a5874a036a1d1c3a301b50e861d0825a873f0e7c12d439d873a096a1cdc39b04b5104e20980e2882701c411d44118822038a208c1d10475103e20780e2881f0d4411d440d881a038a206c1510475102e205826288170b4401d44098812098a204c0d10075101e2038262880f094401d4405880a098a202c05100750e361c6803087170e2c0184389871200c21c3c38700610e161c2803087070e0c0184381870200c21bfc37f03210df61be819086f70dec0c8437986f206421d5c3ab01f1100e1d582f88803100411d4401816a038a1ffc3ff04750ffe11a80e287fb0ff411d43fd806a)) (q (pg 4 0x136e204801089b30ffc1764413882608a226bc401055913561ff80ec89a70ffc0b644d186f60422267c38902d113361c382c889970eec09544c983ce0e5225ec4bd04790d9e1b3820286d30da4125436986d206aa1d7c05d075d131e15a833c898b0fec262c4190689130e02a827c898301bc1e944bf880202b225ec13503a912ee02a807c89730bbc1f044b3824e12ca25bc227096f03bc1f044b585fa0f2a1bbc41106ef0dcc1bb446b882211aa1b1c32706c512ce1538362896312c41d744b184aa0b72257c247095f011c1b144ad84ba0eba1bbc37702210ea61d481ac8907120c1b144ab81fa0f2a254c4430495129e20084a7805a02b2252c36b0195128e06e83ae89430ad406a449f834e06ba24ec24702cd126e20882908933049c0734497824e0c5a1f7c3ef064912262448296892b124c08b4493814e0c3a248c127065d123e1b9816a891b091c0e7448b88da0a5a244c227026d121624281aa890f04d414e448586e6032a241c227004d120624082ae8903089c0a7447f836a007223ec47d035d11f60d3819688f7029c05b4479886611e6106820288ef091c0274475826a0a1a239c33503e911c602a827488df04d411e446d844e063a235c061062111a60cd823a88cf0c6c11d4465823608ea231c29b0475118604d803a88bf) (pg 4 0xdee1bc837b86f6139a1dbc499076f0fb425943ed838213e21e0c3c107db0fb41dbc06b076d0dfe24c837f86fe13da1bfc46b06fd10de21b843b88760e3a247c36f091d14c603083bf83820d8a1f9c3f3077d14be13484f8896f12dc133437f838212ca1b6c36d06ff0dac101438d819a1322201c38b08050eae1c583aa877b0e141de43bf877e0e321dbc3b706fd137e1c584de87c3069c1f04363834e0d8a296c1a7012d14ae0d3820e8a53049c0574527824e08ba292c127038d148e09381468a4306d418e451f866a07f228ec3350179146e063802e8a33031c0474395848e0e5228bc247068d12e605384b88a2b029c087451384aa00f21e5c05507950e3e02a838e8a2301540ee450f80aa0d52286c05502a9142e02a82d48a1301540ae4507856a021a1f0c16f07c114160f783e087a709bc1e94503851e09e21cac00f07290f2e0be83ca871f03d41c7450187ee0052201c3a708050eae1d383aa89ff102410844fd877200aa1dec3bd02950dfe1bf82ca89f7102c0c444f98822044227bc411062113d61d2831887fb0ff414a44f3870e0322278c38905d10e361c6829289df0e8c08c44ed87fa0252275c3fd042913a6205802889cf102c18444e587f20532271c3f9069913861fd834489bf0e9c07c44dd880208b21dac3b50455))) (q (q (pg 4 0xdae1f2836b86d613f601984fc8a970ddc2a544a580c212921c6c38d0a890e36290810689b3043425f43e987d213621f4c3e9071914f622c853d849a14f2255c197094d117e1fb845f88be12aa1f6c06907d913b623384ec89130634244c489097d122624483fc8a031184280446188c2153e22f81fe8a9b109407b454b8382092a220c4410a9703141fe4549884603da2a3c425007d12062218481815612062408132890312040d544e9851213a21c5c38b09350e2e1b284f888070cb42724387870e07da1fac3f508050e26236838886eb0dd4181438987120e2e1c5830289b7108c0eb438787120e1e1c3849a889b113426d43bb8776151e1dc854783560bfa27ac18d097d0dd61ba84f48a8b114c2714543892e135a209c28509ad0e061c183818702104a245c48b097d122e24581028a830a640fc453f806e12fa276c0c509d914f615284d88a77119426043e9859a13621d5c3ab09d50eae1d583fc875701341d5c24d07570eac1f4c3e905890fa61f481028a730e840fc4537873608e21cac39509a90fbe15b83ef802e0fbe1f784d487df0fbc26944f1882213c620684f0872b03341cac2cd072914d625785048a6705fc299c09f0a6701fc299c277096510ee21e810289ff06a427f437b87360dee1cf80b889db1104276441f883e) (pg 4 0x11ae2a5846b894a0d8a252c4a508d50dbe22c836e86d302ac1b444bb892212ee252837e8a23144425dc4bb07830f041e54441831a110221bc1a509c113f627e8436871f13f41c7436f819e0dbe127836f86de0f1e1e3848e878f0f1c07543af87ee0ebe21c83ae876f10241dbc42f075d0e2e24c838b87160eda29bc39f0a6d0fc613883f181ae12ba1bac37502050f1e1e383f08a77110c29d436586ca0d9a273c28909cd113623f81bc878b064c1e244ff849211aa220c46708810e560e483948a8b11d42a24541885615021d5c43f0755122e20a848a89631054258448188ca12021bcc43f06f110b621684fe885310a422644e9882e13a227fc44f09fd0fc61f883bc87830f041a5444d829211321bcc18d07490e5e1cb834887470e8c0cc43a3874605d21d1c48707450df622c84c089170674245c29907470e7c11c43a7874e0e8e1d18495892a000a24ac49509ad12c621584b0874b0e9c1d2c3a5091514ee200853a89fb13f41bec37d02ad0df61be82d686fb10541bec37d06f30de420fc41f0571107e20f819c883f143420fc41f09b50fce23384c0878b0f141f944eb887e13aa1fec3cd091310fc24444fd8842075a1b5c51d0239136e26d81b68a4f149c1b5c49706d712441b5c36b09ad0dae1b5824a86d70dac025436b888a)) (q (pg 4 0xe541df4395872a12ba1cac3d1072b0e5427c439580920e5228dc51b0a3314641ba43bf89fe0efe1df84f6894b127c1dd436588b20d921bec44506f90fb624e83ed89fe0fb61f684ae87d30adc1f4452d833a14b629680be8a5b0e6c296c39f0a5b08e41efc421007d15361ce854d87361536217854d8a9a06622a6c1410a990f761ee83df87be14b629684f48a5b14b40cb452d893e14b629684a5894a0eea252c3cf094b110c252453588d6135a259c4910967152c25943c7878e065a1e3c3c7006d0f1e24e83c687130e241c343898712087a1c4c38904cd0e260c68388894b0b1424443c789fe0f1a274c14109d112e610684d68a5f0704297436f879a0dba1bdc28906f50d962198365811a0d9609284d286db0db41b2c36501950f861f084b9897212962528534894b0b9c252c12f09490da61ce819888530504214438f825a0e3a232c46506d30da4278436986d212aa232c0ab08cb11941b8c37107810dc624f837186e212a21b8c371091b1234099448d891a14fa278c0ab09e3110c278c46509e31004278c36909e3019c278c2cf09e30d3c278c19709e313c415944f189e204ca278c4f109b913c627883c5878a0f4a1b4c44306d3127c1b4c36906c50f1e1f683628783065c25f446b88d6065a235c46b006d11ae24f846b893a) (q (pg 4 0x146e28d82368a370b3428dc04d0a37145428d445188a20f2a228c45108ab115427ec4fd096312c4280c1870a010eae19b83ab842e0eae0c683ab875613d21d5c3ab022d0eae1d58296875714541d5c46d07551036206840f881e0fa2252c32b094b129425c44a5894a145a252c4a5032d0e9601683a5874a1196016846489ab10cc26ac20d09a9146e26f851a87670ffc1d9c3b3086310c421ac43508c7118c260437d87fe0df61be85118a221302288c51104bd14461a985118512144628884168a2314440ce45118a26144628884c5840e13121f2c3e507c70f8c269443b827210ea231c46308d311a4264438f88160f2a201c40309c9100e201838e86bb0d741af437386e60dba1f8c01f07e10d7e1af84ba86fb0ffc1be436f87a20dba1bdc4190471105e20b837a89cf105c27343f1837e0fc21c0c449070309841c045178866145e28b84b88a2f145c0cb4517893e145e28b81168a2f124c28bc20d0a2f0db428bc517006d145e28b84f38a5613ce1d384f388d613ce279836289e713cc1f3c3e708f10f9e1f384ee87cf0f9c24243f587ea125225bc4b70a97152c282454b8a960f822a5c4770a9511ee23d84b888f711ec01b447b893a11ee27f847b88f6045a23dc47b0a6314c40cb4531841a14c621985318a6214d2298c531072b) (pg 4 0x143e01c850f8a1e0ff2287c2850a1f143c22dc45b0771116e22d845788ae1296252851b8a3603fa1dcc41107730ffc1dcc3b909810ee623381de8a1f0cdc287c44103bd10f621e80be887b007c21ec423087b10f407b443d887a0ff221ec43d0a1d10f621e83b987ee0ee620883b981ae0ee614283b987720f321dcc0e9077300b41dcc3b907490ee61dc8480879b102c1e6c3cd0a1314241be450988960b7a287c01f0a1f108c287c50f01ed143e0df850f850a143e287850981ae142628483fc8a1309c4284c46b0a1312e4284c48b027d143e142850f81ae143e28785098a12130e261853b881614ee29d83fc8a770ffc29dc4110a7714ec260453b84e214ee0f9853b8a7610561fb84158396105620a83b583d20ed619583b588d60ed61da8534876b12e41dac3b5097d0ed613283b5876a04fa1dac28d076b10ac1dac359076b0e841dac3d7076b0ed416f43b5876a0e5e1cb8540872f112c1cbc51d072f0e5c1194397872e12b21fec3fd053d0ff61fe80be87fb10841fec3fd0a910ff61fe819e87fb0ff401f43fd882a0ff621783fd873e0ff61ce83fd87360ff60a083fd87fa06621fec3fd02e90ff624382388a370f3428dc3370a3710fc28dc18d0a37146c1fe451b8a3613d228dc51b0755146e28d84ea8a37091428dc51b022d))))) (q (q (q (pg 4 0x11ec1d54437850a10de2628437886e10f221bc421086f10dc01f4437883a10de2228437879e10de21b81de886f10dc12f4437886e105a21bc437091110de2898437840e10da262c4c5017d131621084c5898a10f2262c4c5007d131620e84c58886131626280de898b131429b44c5808a131628984c4878f0f1c25c443d887a067a21ec43d08fb14f401f453d884202fa1d8c3b10a7910f621e833e887b007c21ec0d7087b10f423ec32b08fb11f423b447d88fa05fa23ec28508fb11f41dd447d88fa13d223bc43d08ef11dc1fe4477850a11de1bc847788d611de27a81de86f30de403f443d887a11de23b83f781ae0fda23bc47704fd11de1958477850a11de23b83ba88ef11dc230c03708c3129c230c4b908c3118425f446188c204fa230c28d08c3108c23043f787ee02fa1fbc43d07ef0a141fbc27107ef0fdc1fe43f788460fde1fb853487ef11ac1fbc20d07ef129c1fbc3f7097d0fde1fb813e87ef0a34230c46107ef0fdc24543f787ee114622880f688a3114406f445188a20b7a228c40b08a30114228c44b08a110f621e83fc887b07a421ec43d070310fc1c0443f887e027a21fc43f07110e0621e838180720e061c083fc870305141c0c3810a1d0e0619b8381858e0e061c08441888209da220c4410a05143e21e850f828a) (pg 4 0xe9e22183a7856e0e9e04183a786560e9e1d3837386e612e21b9c373032d0dce1b9811686e70dcc14b4373893e0dce29583738a2a0dce249837387760dce1b6837386e6120a1b9c2ab06e70dcc125437386e606aa1b9c37307cb0f94277c4ef09a913be27783f487ff0a141ffc535053d0ece1d983ff866e0ffe1ff846788ce103620684ec881b0734206c06d081b103426044b7883614b22a0c3a10a83150401f44d989b212da26cc46b09b1105e20b803e882f105c12f43f387e6037a1f9c44307e51136226819887fb0ff421643fd87fa01d21fec47f06d30e6c1b443b384da0eca262c467098b031417543cf887a03da21ec423017d12f61d084bd897a0a7a25ec4bd007d12f625e8540897b050425ec4bd0859111e223833e888f111c0cf4447888e10f2223c443088f1124223c447079f0f3c262c4c507f913160f484c5866e131614284c5898a10fe21f837986f210de21b83c785ee0f1e1e38176878f015c1e3c3c708db0634236c46d09e911b6236848888db11b41ee446d88da13aa236c46d022d11b6236829688db0134236c2cd08db1454236c46d09bf137c21d443781ae10de21b83fc886f0a1421bc4c5086f0de421bc1e9086f10fc21bc437087910de2238437888610de1e78437886e0eae1ee80fe87bb0cac1eec3dd0757)) (q (pg 4 0x1476138851d884e147628e80de8a3b1474222c445027d11162228433850a10ce21984e9837e13a627484b689d31434274c53d09d30adc274c08309d314d4274c4e9097113a6274829e89d313a40cb44e989d2045a274c4e9093f127c295c52b0a2b1454249c49306db0db412f436d86da116622c836586ca13ba222c433088b06fc222c145088b1434222c41b088b0f44222c44508f711ec20b447b88f6097a23dc47b07dd11ee289847b89d211ee0c2847b840e11ee23d829e88f711ec270447b88f60ffe02281de8a3b06fc28ec01f0a3b035c28ec51d07470e8c1ff43a3873a0e8e20d83a382820e8a28ec51d01bd14761d0851d873614761fd851d8a1a147620d851d888a147628e836a8a3b147420b451d8a3a097a28ec51d02391476289851d8a3a139a28ec51d075f081c1d7c3af02f10ebe1d784e0875f044c1d7c313075f09ac1c743a385320e8a1d8c01f0763035c1d8c20d07630ec409f43b184ca0ec629e83b184e20ec625e83b18762077a1d8c285076112f620d84bd884e12f620584bd897a0eba25ec46f0a810ec613283b1841a0ec61d8813e87630dac1d8c1e5076305941d8c1bf07630ec42a043b187620af21d8c3b109790ec629083b18762105a1d8c2b707630ec426c436b888a0dae1b5841686d70dac2a043a78866) (q (pg 4 0x14e6210854386ae150a1c5c01f07170a141c5c38b07050e2e1c58538871706fc1c5c497071712e41c5c38b027d0e2e238838b87be0e2e1c5837f885a0c7a216c14108590e2e1c5838287170afc1c5c07707d7125c1f5c3eb07150fae1f5837e87d70fac294c529097d14a604885298a52149a294c0b30a51131e14684c7884e131e1ce84c78742131e2638368898f131c16f44c7898e0bd2263c30d098f131c1ddc3bb03bd0eee21c828287d7125c1f5c3eb07150fae1f5837e87d70fac25f43eb81220fae1f585268a87124408f4539850a14e629c85438a860e0a248c49107770cac1ddc3bb06bb12641aec35d096514e629c83828a73125c29cc4b90a7314e409f453984ca14e2294c52906ef12641bbc377099514e609e8539884e14e61cd853887070e0c0cf438381ae0e0e00f838387060e8e1d1847c87470e8c1d843a388860e8e21383a38a7a0e8e1d183a6874706fc1d1c27107450e9e1d3813e874f0a141d3438387060ec21c1c443070714f41c1c0cf070709941c1c20d07070e0c09f4383897a0e0e1c180be87070e0c1d9c01f07650e0e1c18385870a13162628276876714f41d9c265076708341d9c3b3027d0ece25e83b387660ec21d9c44307670ecc0ef43b1876211f21d8c3b10a3b14f428ec51d096d147600f851d81ae) (pg 4 0xff621783fc8a4b09c4292c0d70a4b0a14292c4710a4b1494223452587d60a7a238c43d08e1124624884a28923148411c447188e203da238c471033d0fae1f5849087d7110c1f5447184e211c6238852488e30504238c471085911c601c8471883611c6213847188e20e0a238c49708e311c41bf447188e210a621484c7898e0da2263c4c708df11bc0ba446f88de15061428541897215062a084dc8a83150409f454184ca1502292c2850a4b14941c14525892e149625c85258a4a04fa292c5250859149601c85258932149629285238a460d86041836186c20e2a1b0c36106b70d6c1c9c39307230e4425ec4bd04ad12f625e84d6897b12f425f44bd84ca12f600684bd897a133626684cf899e14ca267c4cf0935133e18684ce87170e2c1c1438b871610821c5c443071712641c5c3870717124414f442188420e0a210c49908430e1c210c0d7084306fc210c3eb053d10b621680be86ff109c1bfc41b06ff05041bfc21d06d110b6142842d885a0e0a216c497085b12e4216c42d027d10b6216837e885b11c4216c42d084310841c5442188861086210838288431264210c387084310842a1c23f0a850dfe213837f88360dfe10e837f86fe14e21bfc14106d114e61388539850a14e629c83828a73126429cc3870a7314e41c545398886)))) (q (q (pg 4 0x14de1cd8537883214de29b85078a0e017a283c43d0a0f141c0af45078a0e0dea283c5070719141e283809c8a0f141c0ce45078a0e0472283c5130a0f121c283c0e50a0f141c28fc51f0795147e28f83c3840e0f0e18383c387860c121e1c3c309c10f0e1e184e487870f0c1db43c383da0f0e1e183a887a30f44290c52102bd148621e852087a30f4423e43d187a20a7a1e8c35307a30e7c1e8c39b07a30f441bd43d18a260f4618383d187a2138a1e8c26507a30a141e8c3d1079314d4290c53700bd14de082819e87d706fc1f543ed837e0fb229ac1bf0a6911ae0df846a88bb0fe422e43eb81ae0faa1f6c0d707d914d606b853488d7035c235441b883613ea1c6c38d0a6d0fae13883eb803e0faa1f6c01f07db09c41f6453584e214d600f853488d709c4235c01f08d5101e203805e880f0d042a4442b8856067a215c42b080f101c05f44078742101e1cf84078736101e20385218a4207e2290c5210579148629083df86f60f7a203c43d080f0b940af4405880a101e20383c98792100a22ec45d071f114c1c7c44b071d10f621e819e887b10f4238c4710933126422344998932149224cc499092f125c1c34525837e149624b8524892f125c07b4497850a125e0a08497883a125e2388497892e111a24bc497097312e41fec3fd027d) (pg 4 0x114c1d0c3a1094f129c19f44a7894e112e22582de8897112c1d6c3ad08e90eb61d685458a8a117a23ac43d08eb11d40af447588a611d620e8475873a11d61cd847588ea06621d0c41d07430e84226c39d089b0e6c226c439089b109c226c44d05050fee1fd819e87f704141fdc3fb00bd0fee20e83fb87f60e7e1ce839f87360e7e1cf842388460cfa211c4390847109c211c423017d108e21181988847108c23fc47f0817102c07b440b8816128a1cfc39f006d0e7e20e839f873e121e1ce84878736121e1f68487890e0a7a243c42f090f121c05f4487890e0662243c48702e9121e24383de881310241fcc3f9089f114c227c44f0969101620282de880b117406f449187f212461cf8491873612421bdc10500bd144e1cf85138736144e289837a8a27144c0ce45138a261016183840488eb10f423ac47502bd11d623a817488eb11d427143db87b60f421edc3db0943128401f44a18942067a250c41d0943113c250c40909430fec250c35309430d64250c4a10a99128625082f48943128410e44a188e6128625084258a1a109621283ca884b001c212c42509c1109621284fb89f603da27dc14109f70e6427d439984d60e661cc84d087b70f6c1e843db889e0f6e20483db87f60f6e1a983db87b60f661ec83d787ae0f561ea8537873e)) (q (pg 4 0x10040ef440188020f6e1ed843d850a10f6082843d887a017a21ec43d07d70fac24ec49d02bd127624e845d88ba12fa22ec30d08bb117416f445d88ba0fca24ec105093b127402f449d887a127624e815e893b0a1424ec50d093b127414f449d8856127624e813e893b127401b449d893a11aa24ec49d0887110c27f4443888614be29784048a1b14341e7450d883a1436286852c8a1b1434217c42f073b0e741cdc39b08e70504239c473033111ce239841a88e711cc285c0070a17142c270450b873a142e217850b883a142e1cd850b8a160662285c4730a17142c1acc10506b30d6402f4359887a0d661ac815e86b30d641ccc399081110e621c847d88fa04fa23ec42b033d10ae082842b8856017a21cc43908f913fe24e84ff89fe0fc221cc439033d10e621c80be887310e429e44398872109e21383fa884f109c20cc419080f101c0af4407887a101a20cc4190a27144c248453d8a7a02fa29ec53d0a9114f629e83ed87da00fa1f6c3ed067d0fb61f683fa87db0fb40cf43ed88320fb61c683ed82820fb61a083ed87da0a7a1f6c3ed00bd0fb61f68413806e104a1c6c265071b08341c6c38d02bd0fee14283fb87f6067a1fdc10507f70fec02f43fb887a0fee1fd815e87f70fec229c45309ad114e22984be88a70994229c28d08a7) (q (pg 1 0x1044224c44901ed1126224837a889311241c6c285071b0e3429a438d871a151a208c41d0823104429644118a1a1046208829e8823104421cc4390803) (pg 0 0x20e819e883b1074215c42b0a1b143409f450d8a1a1046208829e8823))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem bank_eval_ok : (runProg 5 (evenMask 5) (s0, get4 s0 0) p0).2 = 904625697271845068439917371819173922339528343152457742851641653293731807232 := by decide +kernel

end ZH5BoolLeaf

open ReplayFast ZH5BoolLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro f hf j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  have hb : Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.zh5BankH3 = bankFn := Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.zh5BankH3
  have hs0 : Good4 f s0 := by
    unfold s0
    rw [← hb]
    exact good4_build4 hf idxTree idx_ok
  have res : Sat f 904625697271845068439917371819173922339528343152457742851641653293731807232 := finish_target 5 5 hs0 p0 bank_eval_ok
  obtain ⟨k, hk, hok⟩ := res
  have hlo : k < 250 := by
    by_contra! hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 904625697271845068439917371819173922339528343152457742851641653293731807232 < 2^250 by decide +kernel) (Nat.pow_le_pow_right (by decide) hge))] at hk
    contradiction
  have hc := (show ∀ z : Fin 250, (904625697271845068439917371819173922339528343152457742851641653293731807232 : Nat).testBit z.val = true → z.val = 18 ∨ z.val = 35 ∨ z.val = 46 ∨ z.val = 60 ∨ z.val = 80 ∨ z.val = 85 ∨ z.val = 105 ∨ z.val = 108 ∨ z.val = 113 ∨ z.val = 168 ∨ z.val = 177 ∨ z.val = 184 ∨ z.val = 216 ∨ z.val = 249 by decide +kernel) ⟨k, hlo⟩ hk
  dsimp only at hc
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · rw [h0] at hok; exact Bool.noConfusion (j5.symm.trans hok)
  · rw [h1] at hok; exact Bool.noConfusion (j13.symm.trans hok)
  · rw [h2] at hok; exact Bool.noConfusion (j6.symm.trans hok)
  · rw [h3] at hok; exact Bool.noConfusion (j10.symm.trans hok)
  · rw [h4] at hok; exact Bool.noConfusion (j4.symm.trans hok)
  · rw [h5] at hok; exact Bool.noConfusion (j12.symm.trans hok)
  · rw [h6] at hok; exact Bool.noConfusion (j3.symm.trans hok)
  · rw [h7] at hok; exact Bool.noConfusion (j11.symm.trans hok)
  · rw [h8] at hok; exact Bool.noConfusion (j2.symm.trans hok)
  · rw [h9] at hok; exact Bool.noConfusion (j0.symm.trans hok)
  · rw [h10] at hok; exact Bool.noConfusion (j1.symm.trans hok)
  · rw [h11] at hok; exact Bool.noConfusion (j8.symm.trans hok)
  · rw [h12] at hok; exact Bool.noConfusion (j9.symm.trans hok)
  · rw [h13] at hok; exact Bool.noConfusion (j7.symm.trans hok)
