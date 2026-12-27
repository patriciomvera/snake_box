import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


namespace ReplayFast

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

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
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

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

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
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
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
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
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

end ReplayFast

namespace C6Projection
def evens : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t
def mkStore : Nat → List Nat → Replay.Store
  | 0, xs => .tip (Replay.readBits 40 (xs.headD 0))
  | _+1, [] => .tip 0
  | _+1, [a] => .tip (Replay.readBits 40 a)
  | d+1, a::b::t => .fork (mkStore d (evens (a::b::t))) (mkStore d (evens (b::t)))
end C6Projection
namespace C6R7LiteralCase0
def rootWords : List Nat := [0x2,0x82,0x1a,0x9a,0x62,0xe2,0x10,0x90,0x2041081101201401802003,0x8a03402803,0x2082102202402803004005,0x4e05c03803,0x8e05c03803,0x9204404807,0x5204404805,0x9204404805,0x5206408809,0x9206408809,0x920a408809,0x12222408809,0x3a04406805,0x5a04406805,0x9a0740880d,0x9a0b40880d,0x1222340880d,0x9e04407807,0x9e07c0880f,0x9e0bc0880f,0x21c2382702e03c03c05006,0x12223c0880f,0x87903,0x1220440780d,0x12204407809,0x1220840880f,0x12204406809,0x1220840880d,0x1220c40880d,0x12208408809,0x1220c408809,0x1220c410811,0x12214410811,0x2201401802002203806008,0x14224410811,0x16224418811,0x1a224428811,0x6a0740c815,0x12a0d40c815,0x4504a03403805409004,0x8a903,0xae07c0c817,0xae0640b807,0x4584b01e03005c09006,0x8b903,0xe40c817,0x2301601c0200320580a008,0x2341681d01e03806c0900a,0x13a26c0e81b,0x13e26c0f81b,0x17626c1d81b,0x1b626c2d81b,0x8d903,0x8d917,0x2382702e03c0400740a00c,0x3e06c0b80f,0x7e07c0d817,0x23c2782f03e04007c0b00e,0x820840f811,0xc20840f811,0x820840e811,0xc20840e811,0x820840c811,0xc20840c811,0xc210410811,0x6a0b414825,0x6a0a412805,0xca0d414825,0x14a0d414825,0x14a0d416825,0x720d414825,0x14e0bc14827,0xce0a413807,0x14e19c14827,0x2502a0340380600a412008,0x2502a0340380600a413008,0x2502a03403005209812008,0x2502a0340380600a413024,0xf21a41c829,0xd60ec1782b,0x2582b03603c0600b41200c,0x2582b03603c05a0a81200c,0x2582b03603c0600b41500c,0x2582b03603c0600b415024,0x96929,0xde0fc1782b,0x7e0bc1380f,0xde0fc17827,0x25c2b83703e0600bc1300e,0x25c2b83703e0600bc1500e,0xfe1bc1f82f,0x620bc16811,0x620bc14811,0x820c417811,0xe20c417811,0x620b414811,0x820c416811,0xe20c416811,0x820c414811,0xe20c414811,0xe210418811,0x4c8590720740cc11012,0x9991b,0x7a0d419825,0xea0f41a833,0xea0d419825,0xea0f41a825,0xea0f41a815,0x16a1d41e835,0xea0d412815,0x2682d03a03c0700d412014,0x2682d03a03c06a0c812014,0x2682d03a03c0700d419014,0x820f41c835,0xf21d41c835,0x9a929,0x820e41a829,0x820e41a819,0xf21041c835,0x720d414819,0xf20e41a829,0xf20e41a819,0xf21041c829,0xf21041c819,0x1721e420839,0xf20e414819,0x7e0f41d81b,0xf60fc1d81b,0xf60ec1981b,0x820f41d835,0x820f41a82d,0x820f41a81d,0xfa1041e835,0x17a1041e835,0xfa1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0x17a1f41e835,0x17a1f41e82d,0x1021f42083d,0x1822f42083d,0x820fc1d82f,0x820fc1781f,0xfe1041f82f,0xfe1041f81f,0x17e1fc2083f,0x1822fc2083f,0x1821041e839,0x1821041c831,0x280300400410780e018020,0x2803004004107c0e018020,0x2803004004107c0f018020,0x2803004004107c0f01c020,0x2803004004107c0f01c030,0x2803002083e0780e018020,0x2802002083e0780e018020,0xa0919,0xa091d,0xa091f,0xa0929,0xa0935,0xca13424845,0x9a12422805,0x5106206409811421004,0xa2903,0xae13c24847,0x9e12423807,0xce15c24847,0xae12423807,0xce12423807,0xce15c27847,0xb215c24847,0xd212423809,0x290320340580a012422008,0x290320340580a012423008,0x2903203405009211822008,0x2903202c05009211822008,0x290320340580a012423044,0x2901a02c05009211822008,0xa491d,0xa4929,0xa4941,0xd613c2684b,0x2943283505a09c12c2100a,0x2943283505a09812c2100a,0xa5903,0xa591b,0xba13425845,0xda13425845,0x9a12c2280d,0xda17426845,0xda1342280d,0x19a1b426845,0x2983303605c0a01342200c,0x2983303605c0a01342500c,0xfa1b42e84d,0xa6929,0x29c3383705e0a013c2300e,0x29c3382f05009e1282300e,0x29c3383705e0a013c25046,0x29c1b82f05009e1282300e,0xa791d,0xa7929,0xa7949,0xa213c24811,0xc214427811,0xe214427811,0xa213424811,0xc214426811,0xe214426811,0xc214424811,0xe214424811,0xe218428811,0x548690720b414c21012,0xa9903,0xa991b,0xa9933,0xee1642b847,0xee17c2b847,0xee15c23817,0x2ac3583b05e0ae14823016,0x2ac3583b05e0b015c23016,0x2ac3583b0580ae14823016,0x2ac3583b05e0b015c29016,0x2ac3582f0580ae14823016,0xc217c2c857,0xc21642b849,0xf21842c857,0xc21642b819,0xf21642b849,0xb215c24819,0xf21642b819,0x1b21e42c857,0xf21842c849,0xc216424819,0xf21842c819,0x1b21e430859,0xf216424819,0x1b21e42c819,0xba16c2581b,0xf61742d81b,0xf616c2981b,0xf616c2581b,0xc21742d84d,0xfa1842e85b,0xfa1842e84d,0x1ba1842e84d,0xfa1842e81d,0x1ba1f43085d,0xfa1742681d,0x1ba1f42e84d,0x5706e0600ba1682601c,0xae91b,0xc217c2d857,0xc217c2b84f,0xfe1842f857,0xc217c2b81f,0x1be1842f857,0xfe1842f84f,0x1be1fc3085f,0xfe17c2b84f,0x1be1fc2f857,0x1c237c3085f,0x1c21842f85d,0x1c21842e821,0x1c220430859,0x2c0380400610b816028020,0x2c0380400610bc16028020,0x2c0380400610bc17028020,0x2c0380400610bc1702c020,0x2c03803085e0b816028020,0x2c0380400610bc1702c050,0x2c02003085e0b816028020,0xb0905,0xb0911,0xb0919,0xb091d,0xb0929,0xb092d,0xb092f,0xb0935,0xb0941,0xb0949,0xb094f,0xb0957,0x1c61cc35863,0x2c41c8350660c818c21022,0xb1903,0xb1917,0xb191b,0xb1933,0xb1953,0xda1a432863,0xea1b432863,0xda19431845,0xea19431845,0xee1bc33863,0x2cc3983b06e0d019c23026,0xb394f,0xe21a433849,0xf21a433849,0xd219c24829,0xe21a432849,0xf21a432849,0xd219424829,0xf21c434849,0xf21c434829,0x1d21e438869,0xe21a424829,0x1d21c434849,0x1d21c434829,0xf21a424829,0x1d21e434849,0x1d21e434829,0x1d21a424829,0x1e23a438869,0xde1b435863,0xf61b435863,0xf61bc35863,0xde1ac3184b,0xf61ac3182b,0xe21b43584d,0xfa1b43584d,0xfa1b43582d,0xe21b43284d,0xfa1c43684d,0xfa1c43682d,0x1da1f43886d,0xe21b42682d,0x1da1c43684d,0x1da1c43682d,0xfa1b43284d,0xfa1b43282d,0xfa1b42682d,0x1da1f43684d,0x1da1b42682d,0x1021f43886d,0x1e23b43886d,0xe21bc3582f,0xfe1c437867,0xe21bc3382f,0xfe1c43784f,0xfe1c43782f,0x1de1fc3886f,0xe21bc2782f,0x1de1c43784f,0x1de1c43782f,0xde1ac2782f,0xfe1bc3382f,0xfe1bc2782f,0x1de1fc3784f,0x1de1fc3782f,0x1de1bc2782f,0x1021fc3886f,0x1e23bc3886f,0xe21bc36869,0x1e21c437869,0x1e21c436869,0x1e21c434851,0x1e21c434831,0x2e03c0400710d81a028030,0x2e03c0400710dc1a028030,0x2e03c0400710dc1b028030,0x2e03c03886e0d81a028030,0x2e03c0400710dc1b034050,0x2e02003886e0d81a028030,0xb891d,0xb8929,0xb892d,0xb892f,0xb8935,0xb8941,0xb8949,0xb894d,0xb894f,0xb8957,0xb8961,0xb8967,0xf61cc31853,0xf61cc31833,0xfa1e43a873,0xf21d439835,0xfa1d439835,0xfa1e43a865,0xfa1e43a835,0x1ea1f43c875,0x1ea1e43a835,0xfa1d432835,0x1ea1f43a835,0x5d07a07c0ea1c832034,0xba903,0xfe1e43b873,0xf21dc39857,0xfe1e43b867,0xfe1e43b857,0x1ee1fc3c877,0xf21dc33857,0x1ee1e43b857,0xfe1dc33857,0x1f23dc3c877,0xf21dc3a869,0xf21dc3a839,0xf21dc34839,0x1f21e43b869,0xf21d434839,0x2f03e0400790e81a02c038,0x2f03e0400790ec1a02c038,0x2f03e0400790ec1d02c038,0x2f03e0400790ec1d034038,0x2f03e0400790ec1d034058,0x2f02003c8760e81a02c038,0xbc919,0xbc91d,0xbc929,0xbc92f,0xbc935,0xbc941,0xbc949,0xbc94f,0xbc957,0xbc961,0xbc971,0xfe1f43d873,0xfe1f43d86b,0xfe1f43d85b,0xfe1f43d83b,0x1f61fc3e87b,0xfa1ec3583b,0x2f43e83f07b0e41a82d03a,0x2f43e83e07b0e41a82d03a,0xbd91b,0xbd933,0xbd963,0xfa1ec3a86d,0xfa1ec3a83d,0xfa1ec2e83d,0x2f83f04007d0e81b02e03c,0x2f83f03e87a0e81b02e03c,0x2f83f04007d0f41b02e03c,0x2f83f04007d0f41d02e03c,0x2f83f04007d0f41d03603c,0x2f83f04007d0f41d03605c,0xbe91d,0xbe929,0xbe92d,0xbe935,0xbe941,0xbe949,0xbe94f,0xbe957,0xbe961,0xbe971,0xbe979,0xfe1ec3b83f,0xfe1ec3783f,0xfe1ec2f83f,0x1fe1fc3b86f,0x2fc3f84007f0ec1b82f03e,0x2fc3f84007f0f41b82f03e,0x2fc3f84007f0f41d82f03e,0x2fc3f84007f0f41d83705e,0xbf91d,0xbf929,0xbf935,0xbf941,0xbf949,0xbf94f,0xbf961,0xbf971,0xbf979,0xbf97d,0x1021fc3e871,0x1021fc3e861,0x1021fc3e841,0x1021fc3c871,0x1021fc3c861,0x1021fc38861,0x1021fc38841,0x1021fc30841,0x1021f43c871,0x1021f43c841,0x1021f438861,0x1021f438841,0x1021f430841,0x1021e438861,0x1021e438841,0x2022043c871,0x1021e430841,0x1021c430841,0x21441803,0x21c41803,0x2a448889,0x32448889,0x1922a448889,0x19a2744888d,0x19a2b44888d,0x15e27c4888f,0x19e27c4888f,0x19e2bc4888f,0x3385709e11e2284300e,0x12223c46811,0x12223c44811,0x14224447811,0x16224447811,0x1a224447811,0x12223444811,0x14224446811,0x1a224446811,0x14224444811,0x16224444811,0x1a224444811,0x16228448811,0x1a228448811,0x1a22c448811,0x340580a012223846088,0x13625449883,0x3544e895,0x3545a895,0x3544a815,0x1aa2d44a815,0x3505a09c12a24842014,0x3646a895,0x1ea3545a895,0x2dc4f897,0x35c4f897,0x35c5b897,0x2dc4b817,0x1ae2dc4f897,0x2e45b897,0x25c4a889,0x2e44b895,0x25c4a819,0x36450897,0x3644b889,0x3644b819,0x2e450895,0x25444819,0x2e44a819,0x36444819,0x6c0b814025044018,0x6c0b814025844018,0x6c0b812c25044018,0x6c0b81402584a018,0x6c0a012c25044018,0x5c0a012c25044018,0x6c0b81402584a088,0x1b62744d81b,0x17627c4d81b,0x1b62ec4d81b,0x3685d09e13826c4908a,0x17a2744d895,0x1ba2744d895,0x1ba2f44e89b,0x1be27c4d897,0x1be27c4d88f,0x1be2fc4f89b,0x3785f0a013e2584701e,0x2844f891,0x1822844f891,0x1c22844f891,0x2844e891,0x1822844e891,0x30450891,0x38450891,0x1c230450891,0x1c629451883,0x16a2b4548a5,0x15a2a452825,0x16a2a452825,0x16a2b452825,0x3905a0ac14a28842024,0x3905a0a814a28842024,0x16e2bc548a7,0x16e2a453827,0x16e2bc53827,0x398570a814e28843026,0x1d22a4538a5,0x15229c52829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a05c0b015229852028,0x2e0580a914c29044028,0x3a05c0b015229852088,0x1762bc568ab,0x15e2b45582b,0x1762b45582b,0x1762bc5582b,0x17a2b4558a5,0x1da2f4568ab,0x1da2b45582d,0x17a2b45288d,0x1da2f4568a5,0x3b05e0b015a2904602c,0x3b05e0b015a2a84602c,0x3b0580ad1542904602c,0x3b05e0b015a2a85208c,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x2f8580af1542984702e,0x3b85f0b015e2a85308e,0x1622bc54891,0x1822c457891,0x1e22c457891,0x1622b454891,0x1822c456891,0x1e22c456891,0x1822c454891,0x1e22c454891,0x1e230458891,0x1762dc5a8b3,0x1762dc59833,0x3c85d0b416628849032,0x17a2ec5a8b3,0x17a2d4598a5,0x1ea2f45a8b3,0x1ea2d4598a5,0x1ea2f45a8a5,0x3d05e0b816a2904a034,0x3d05c0b51642904a034,0x3d05e0b816a2c84a034,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x17e2dc598a7,0x17e2dc59897,0x16e2cc53897,0x1ee2dc598a7,0x1ee2dc59897,0x17e2dc53897,0x1ee2fc5b8a7,0x1ee2fc5b897,0x1ee2dc53897,0x7b0be1702dc53096,0x7b0be1702dc59096,0x7b0be1702dc590a6,0x5f0b816e2c853096,0x1822e45b8b5,0x1722dc5a8a9,0x2e45b8b5,0x1822e45b8a9,0x3045c8b7,0x1f23045c8b7,0x1822e45b839,0x2e45b8a9,0x1f22e45b8a9,0x1722dc54839,0x3e45c8b7,0x2e45b839,0x1822e45a8a9,0x3045c8b5,0x1f23045c8b5,0x2e45a8a9,0x3045c8a9,0x3e4608b9,0x17e2f45d89b,0x17a2ec5989b,0x17a2ec5589b,0x1f62f45d89b,0x1762cc5589b,0x1f62ec5989b,0x1f62ec5589b,0x1822f45d8b5,0x1822f45d8ad,0x1fa3045e8bb,0x17a2ec5a8ad,0x1fa2f45d8b5,0x17a2ec5a83d,0x1fa2f45d8ad,0x1822f45a8ad,0x1822f45a89d,0x1fa3045e8b5,0x1822f45a83d,0x1fa3045e8ad,0x1822f45683d,0x1fa3045e89d,0x1fa3045e83d,0x17a2d45689d,0x1fa2f45a8ad,0x1fa2f45a83d,0x3f05e8ba1682b04e03c,0x3f0600bd1742b04e03c,0x3f0600bd1742d04e03c,0x1822fc5d8b7,0x1822fc5d8af,0x1fe3045f8bb,0x1822fc5b8af,0x1822fc5b89f,0x1fe3045f8b7,0x1822fc5b83f,0x1822fc5789f,0x1fe3045f8af,0x1fe3045f89f,0x17e2ec5b8af,0x1fe2fc5d8b7,0x1fe2fc5b8af,0x1fe2fc5b89f,0x1fe2fc5b83f,0x2023fc608bf,0x1822fc5e841,0x20230458841,0x400608bc1702c050040,0x400608be1702c050040,0x400608be1782c050040,0x400608be1782e050040,0x3045f0bc1702c050040,0x400608be1782e0580a0,0x38c62883,0x38c63883,0x38c65883,0x38c69883,0x38c41843,0x3a06c0c918c31044048,0x3a0680c918c31044048,0x360680c918c31044048,0x3a06c0d019231862048,0x3a06c0d019231862088,0x1da3746688d,0x3b06e0cd1943104604c,0x3b0680cd1943104604c,0x370680cd1943104604c,0x3b06e0d019a3286204c,0x1de37c6784f,0x3b86f0cf1943184704e,0x3b8680cf1943184704e,0x378680cf1943184704e,0x3b86f0d019e3286304e,0x3b86f0d019e3286308e,0x1fe3bc6f8cf,0x1a233c66891,0x1a233c64891,0x1c234467891,0x1e234467891,0x1a233464891,0x1c234466891,0x1e234466891,0x1c234464891,0x1e234464891,0x1e238468891,0x1ea3746c8d5,0x1ba3646a895,0x1ea3646a895,0x1ea3746a895,0x7a0dc1aa34862094,0x7a0d81aa34862094,0x6e0d81aa34862094,0x7a0dc1b0354690c4,0x1c23746c8d5,0x1fa3d46e8d5,0x3d86c0d71a43184b056,0x3786c0d71a43184b056,0x3d86f0d81ae34863056,0x1fe3dc6f8d7,0x1c23646b8d5,0x1b235c6a8c9,0x3646b8d5,0x1c23646a8c9,0x1f23846c8d5,0x3846c8d5,0x1c23646a859,0x1f23646a8c9,0x3646a8c9,0x3e46c8d5,0x1f23646a859,0x3646a859,0x3e4708d9,0x1be3746d89b,0x1f63746d89b,0x1f637c6d89b,0x3e86f0dc1b63486505a,0x1c23746d8d5,0x1ba36c6a8cd,0x1fa3746d8d5,0x1c23746a8cd,0x1fa3846e8d5,0x1c23746a89d,0x1c23746a85d,0x1fa3746a8cd,0x1ba3546689d,0x1ba3546685d,0x1fa3746a89d,0x1fa3746a85d,0x1fa3746685d,0x3f0700dd1b43304e05c,0x1c237c6d8d7,0x1c237c6d8cf,0x1fe3846f8db,0x1c237c6b8cf,0x1fe3846f8d7,0x1c237c6b89f,0x1fe3846f8cf,0x1c237c6789f,0x1fe3846f89f,0x1fe3846f85f,0x1c237c4f85f,0x1be36c6b8cf,0x1fe37c6d8cf,0x1fe37c6b85f,0x1fe37c6789f,0x1fe37c6785f,0x3f86f8da1ac3384f05e,0x3f8700df1ac3384f05e,0x3f8700df1b43584f05e,0x3806f8da1ac3384f05e,0x3f8700df1b43586705e,0x2023846f8dd,0x1c237c6e861,0x2023846f8d1,0x1c237c68861,0x2023846e861,0x1c237450861,0x400708dc1b034050060,0x400708de1b034050060,0x400708de1b836050060,0x3846f0dc1b034050060,0x400708de1b836068060,0x400708de1b8360680a0,0x39471863,0x39c71863,0x3ac71863,0x3cc71863,0x1f23c4748c9,0x1f23c4748a9,0x1f23c474869,0x1e23a4648a9,0x1e23a464869,0x1e23a454869,0x1f23a4648a9,0x1f23a464869,0x1f23a454869,0x3e0748e61c832054068,0x3c0748e61c832054068,0x3e0780e91cc39054068,0x3e0780e91cc39064068,0x2023e4788e9,0x1fa3c4768cd,0x1fa3c4768ad,0x1fa3c47686d,0x1e23b4668ad,0x1e23b46686d,0x1fa3b46686d,0x1fa3b45686d,0x3f0768ea1c83305606c,0x3f0780ed1d43905606c,0x2023f4788ed,0x1fe3c4778cf,0x1fe3c4778af,0x1fe3c47786f,0x1e23bc678af,0x1e23bc6786f,0x1e23bc5786f,0x1fe3bc678af,0x1fe3bc6786f,0x1de33c5786f,0x3f8778ea1cc3385706e,0x3f8780ef1d43985706e,0x2023fc788ef,0x1e23bc768e9,0x2023c4778ed,0x1e23bc74871,0x1e23bc68871,0x2023c4768e9,0x1e23b474871,0x2023c4748d1,0x2023c474871,0x1e23a468871,0x1e23a458871,0x400788ec1d034058070,0x400788ee1d034058070,0x400788ee1d834058070,0x3c4770ec1d034058070,0x400788ee1d83a058070,0x400788ee1d83a0680b0,0x1fa3e47a8d5,0x1f23d46a8b5,0x1f23d46a875,0x1fa3d46a8b5,0x1fa3d46a875,0x1ea3545a875,0x3f07c0f51e43905a074,0x1fe3e47b8d7,0x1fe3e47b8b7,0x1f23dc6b8b7,0x1f23dc5b877,0x1fe3dc5b877,0x1ee35c5b877,0x3f87c0f71e43986b076,0x1f23dc7a8e9,0x1f23dc7a879,0x1f23dc74879,0x2023e47a8e9,0x1f23d474879,0x4007c8f41d03605c078,0x4007c8f61d03605c078,0x3e47b0f41d03605c078,0x4007c8f61e83605c078,0x4007c8f61e83a05c078,0x4007c8f61e83a06c0b8,0x1fe3f47d8db,0x1fe3f47d8bb,0x1fa3ec5d87b,0x1fe3ec6d87b,0x1fe3ec5d87b,0x3f07d8f21d43685d07a,0x3f87e0fb1e43a85d07a,0x2023fc7e8fb,0x1fa3ec7a8bd,0x1fa3ec6e8bd,0x2023f46e8bd,0x2023f46e87d,0x1fa3d4768bd,0x1fa3d47687d,0x1fa3d46e87d,0x1fa3d45e87d,0x1fa3b46e8bd,0x1fa3745e87d,0x4007e8f41d83705e07c,0x4007e8fa1d83705e07c,0x4007e8fa1e83b05e07c,0x1fe3dc778df,0x1fe3dc6f87f,0x4007f8f61dc3785f07e,0x4007f8fa1dc3785f07e,0x4007f8fa1ec3785f07e,0x4007f8fa1ec3b85f07e,0x2023fc7e8f9,0x2023fc7e8f1,0x2023fc7e8e1,0x2023fc7e8c1,0x2023fc7c8f1,0x2023fc7c8e1,0x2023fc7c8c1,0x2023fc788e1,0x2023fc788c1,0x2023fc708c1,0x2023f47c8f1,0x2023f47c8c1,0x2023f4788e1,0x2023f4788c1,0x2023f4708c1,0x2023e4788e1,0x2023e4788c1,0x2023e478881,0x2023e4708c1,0x2023e460881,0x2023c4708c1,0x2023c470881,0x4047f0fc1e038060080,0x4047f0fc1f038060080,0x4047f0fc1f03c070080,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a834c690cc194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0xca814,0xca894,0xcb816,0xcb896,0xcc818,0xd2824,0xd28a4,0xd3826,0xd38a6,0xd4828,0xd48a8,0xd582a,0xd58aa,0xd682c,0xd68ac,0xd782e,0xd78ae,0xd9832,0xd98b2,0xda834,0xda8b4,0x1b7,0xdc838,0xdc8b8,0xde83c,0xde8bc,0xdf8be,0xe08c0,0xe28c4,0xe38c6,0xe48c8,0xe58ca,0xe68cc,0xe784e,0xe78ce,0xe98d2,0x1d5,0xeb8d6,0xec858,0xec8d8,0xee85c,0xef85e,0xf0860,0xf08e0,0xf4868,0xf48e8,0xf686c,0xf68ec,0xf786e,0xf78ee,0xf8870,0xf88f0,0xfa8f4,0xfb876,0xfb8f6,0xfc878,0xfc8f8,0xfd87a,0xfd8fa,0xfe87c,0xfe8fc,0xff87e,0xff8fe,0x100880,0xc114a10412819,0xc114e10413819,0xc115210414819,0xc116610419819,0xc918212420819,0xd718215c20819,0xe118218420819,0xe91821a420819,0xed1821b420819,0xef1821bc20819,0xf11821c420819,0xf51821d420819,0xf91821e420819,0xfb1821ec20819,0xe119218424819,0xf11921c424819,0xf91921e424819,0xf11c21c430819,0xf91c21e430819,0xf91e21e438819,0x7c8c114a1e420825,0x788c114e1c420827,0x7c8c114e1e420827,0x7a8df14e1d42f827,0x708c115218420829,0x788c11521c420829,0x7c8c11521e420829,0x788c11661c420833,0x7c8c11661e420833,0x788c116a1c420835,0x788e117a1c43083d,0x7c8f117a1e43883d,0x7c8f117e1e43883f,0x788c91821c424841,0x788dd1821c42e841,0x778e11821bc30841,0x788e11821c430841,0x7c8e11821e430841,0x7f8e11821fc30841,0x7c8ef1821e437841,0x7b8f11821dc38841,0x7c8f11821e438841,0x7d8f11821ec38841,0x7d8f91821ec3c841,0x788e11921c430849,0x7e8e11921f430849,0x7c8f11921e438849,0x788e11be1c43085f,0x788ef1c21c437861,0x7a8f11c21d438861,0x7c8f11c21e438861,0x7d8f11c21ec38861,0x7e8f11c21f438861,0x7d8f91e21ec3c871,0x7f8f91e21fc3c871,0xb,0x8b,0x13,0x93,0x23,0xa3,0x54028,0x1902a024028,0x1f02a03c028,0x5602c,0x1982b02602c,0x1e02b03802c,0x5702e,0x5a034,0xb6,0x60040,0x64048,0x6604c,0x6704e,0xd4,0x6b056,0x70060,0x78070,0x7c078,0x7e07c,0x7f07e,0x1f03203c048,0x3506604c,0x1e03303804c,0x1f83303e04c,0x81042004,0x295205,0x81843006,0x150295a07,0x8284500a,0x155aa0a0b,0x2b5557,0x84849012,0x1602b5a13,0x2ca581,0x2d4595,0x2de5a9,0x88851022,0x174adea23,0x2f35d3,0x2fd5e7,0x3075fb,0x31160f,0x31b623,0x8e85d03a,0x19331ba3b,0x33064d,0x33a661,0x344675,0x34e689,0x35869d,0x3626b1,0x36c6c5,0x9686d05a,0x1bbb6ca5b,0x3816ef,0x99072064,0x1c6381a65,0x396719,0x9a87506a,0x1d0b96a6b,0x3ab743,0x9c879072,0x1db3aba73,0x3c076d,0x3ca781,0x3d4795,0x7a9]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0xa1e202840308a50a1623b8885111a026c2434283850a22041418882850b0a1414388a688cf119c237845692cf035c13d80a492cb05740ce496387d21a32326c64d0c7608a24b0c42508a5257e02180c092bb029c1a6833c82e7083c0ae8229031a091c1248172927f00dc49f495b8376083c161822906060b9a4acc53f0aaa115a4abc39706f518a626687590b150a9e31482a692370f8404880d5020a0522397c1fd0366089a103c119053a081c397831b06f522ae15688a9823a0dea444c15d02dd08b611680510461221e38a84568d4306cc48d45258a4a1b8c386469f88e214ac2c5422f8b16133c2c4417382e606240cf418d845e08dc123824900a605cc0c6819e8c570a04053461180ee18422f7c0b9016115962b2856d08ad03de07680f701490ac62f485ef0bd50a9634f86a105490a9e31581ff11510a9615882a7054a221a158c889056222aa4aac5470e7115de2c4858b0a7e15da4a9c2170455254620284b2929f08ac18182e2929b0964127494b801e245a4a4c131027d1cde39d87370a66173422b494786b608a24a2c54d1287164c2b4c5690aef15dc22b49418cf21d74383493f858603022c1c5890b061642496c071125924f61fe845292771a5c36a49158eca245249cc249033924de0ce83b7074924d6261847f093924ce186824e88470be4171441588a610542114931899a1d8c2c4492f89961a0c24c492d80fa08ec113492b8ade162a494c4cb0cf61262304c4730c122432211c453089610942114927885e223a492c87f091b12344474523883a148c2244083810a020a491c42d0a1a113236dc6db0d7e1b52353c6d70d4e1b6a00ec095003a0292490c511123f10b4225491d812602c248dc02f00a524662f084270bc5114622884330891245e3b089158c361992489c42d1219244620e85270891243e216890a921b0f9c28b844a9217143420e844e862b0c5437649098c5e241e31c845692032404127467587ce19d20d7c2bd035e0b92482c4730cc9240e11683b9074923ee1e68131057e04fc17c82e68017002c47d490184a2004247fc35f06c2093a47ec211064e0e9233bc10106260cf233ac529093d19ce1f485a28ce3015c06680d701b2222c43f88910ad6122c28784bb07fa162a307c89f0a7214d417282e704ea0a7414f82a11126183644a88850b82182e1f785ac801723f447f89031201002600586770011174e00586750011174600586730011173e00586710011001e30780068b9b183400345cb8c16001a007c5d3001d17262e8800e8b8f173c00745c58b9a003a2e1c5cb001d17062e4800e8b3b171c007459b8b8a003a2ccc5c3001d165e2e0800e8007002c2ce80028b2b002c2cd80028a73002c2cc80028a6f002c2cb80028a6b002c2ca80028a6714e400345318a6e001a297c535000d14b6299800689a714c400344d18a5e001a267c52d000d1336269800e8997134400744c9899e003a263c4cd001d1316265800e89871324007447d898e003a23dc4c5001d11e6261800e88ef000c23e800a88eb11ec007447388f2003a238c477001d11be23a800e88db11cc007446988e2003a233c46f001d1196236800e88c711a4003446188ce001a22fc465000d1176231800688b71184003445988be001a22bc45d000d0016003845b0009106600384590009105e00384570009105600384190005104e20b800e801b003c20a800c8823003c209800c881f003c208800c881b003c207800c8817003c206800c8813003c205800c880f003c204800c880b003c203800c8807003c202800c8803003c201800c87ff003c200800c87fb003c1ff800c87f7003c1fe800c87ef003c1fd800c87eb0fdc00743f387ea003a1f8c3f3001d0fbe1f8800e87db0fbc00743eb87da003a1f4c3eb001d0f9e1f4800e8003000c1f3800087cb000c1f2800086130c240044307860e0022149c29300110a461488008851f0a3c004428d851a0022145c28b0011098e131800884c30984004425f84be002212ec25d0011096e12d8008849f093c004424d8012093400541f783ee00120fac1f5000907ce0f9800483e307c400241bb837600320dcc1b9001906de0db800c836b06d400641b3836600320d8c1b1001906be0d7800c835b06b400641ab83560032088c1110009043e0878004821b043400240d981b2003206bc0d70019035606a800c81a7034c00640d181a20032067c0cf00190336066800c8197032c00640c981920032063c0c700190246048800c811f023c006408d811a0032045c08b00190226044800c810f021c0064085810a0032040c081000901fe03f800480ef001403b800680eb001403a800680e70014039800680e30014038800680df01bc0024059801a01640074057801a015c0074055801a0154007405380a60032028c00d00a2003a027c00d009e003a026c00d009a003a025c00d0096003a024c00d0092003a023c00d008e003a022c00d008a003a021c00d0086003a020c00d0082003a01fc00d007e003a01dc00d0076003a01bc037001900d601a800c806700cc0064031801a00c4007402f805e0032016c02d001900ae015800c805300a40064027801a009c0074025804a0032011c02300190086010800c803f007c006401d803a003200dc01b0019006600c8000802f005c000401380260002008c0110001) (ReplayFast.packedGroup 6 0x15a44ac858c9403227c29c8537035e0afc16088971116166c4d349ff9112225a34ac5370a6a01640dc86738ce6224a059c6d50dae1a5434b86ab112a2214059888a819f033c05249fd8d52225a4d9c6191129168e10a89b283b7076c04785a313fa06dc44949fd83fe196c11989b38a7214dc108820f136527ee450828313f309d42cf49978066265a4e9c6a913a527de43c88750c2e189c2b449f58a6e14d41f586850b8e169a4eec61712b126e610789dc8b6b227c451889b13d626e444f8303048e0e5c451889b0a7214dc4f5888901b2225c1fa899b05d60dec35c81250b6a160c2c882150b96118c32949f3806e06a60d4819c93ab22642ca85350dc2186c2f1427f841e275213dc27b04fe167a444c889112527c6181823d10fe14e429a889f01ae27ac05282e301260a74150860c93df17042d649ed8a7214dc29a822704521cbc0ff820f042a225444b85970b5e0fdc2dc49eb9126227c123830302de0b8c0ae88219336225a326c22909d6083c32688a48b4714dc29a882107d2171c2d149e9903a036408c813c93cf023c44c85950a6a177c2f1805d03fe01b411c82268c9b14e429b889707ea1ad432685b493cb1bac44549e38d5222924d9c9b311491bae375889693c3226437185950a6a180c4efc41d0bbd273e266889f099221fc4e7827f08de224a2ffc1b7130a17fc44949dd842a276a4c5c0cf036e227c1ea898a8b7f225c4ca85bf0b6d276e29c8537112e16ec35b86a90d6a227c445899b07aa033417349d98d56222a4ebc4a108ad27560ae81cc816f18ec3558897016e057433c867d02dd051e0a38129027d274e35686ab112e222c4e8c15d006e06724e7c4c9099a21fc13d889e8b7b14e429b86af07ea16f24e6c63b1149265629c85371329126e245849a930f228444c898707a60d044e2c683062617c24c3c4cb113a21e443a88910ee21894294822f130e162a293c87f07ce228c4508899011a0f4c036805d0d021a0c2938341092e0e6c23f89c49397225c2cd861b114614e429b889f0ae60f4417182eb019a222c35c89a6939318f422b46eb8d5e1baa4e3c02f016127164558884938718c444b49a18b1226842c549c18a6a14dc44e88930b8e22642fb85a30812167c2ca85e30e0619924dfc8930a6e14d433f85c90b4126f644986850bfe167a4ddc6b70b75256643c887512b126e6066888a927f033449f49b784aa093a14cc8950b8a14e429a82990d3a182c44249ad9146227c44289b50eb226b24dac8a3113e174c2e786dd0dae268c2e286a293531d2c4d445bb8b7610042da49b3912e26c6354859d0b751bae29c8537112e16744d3405f90f6000c439887700bd0c5e375831711191a0e44c85950a6a177c37586808507228413c8283113d1a0644688a11132173c00485950a6a17842ef85e7062e1bb2141c6810d060a0a290c5210a92164a4d7c8990b2a14d42f186e9062926b644889ab823a034409e49a98d2e1b722cfc5370a6a167c44946498cb6192411549a787ea16da4d2c87f045e14f406a8885059f024c0524165881a1b520afc89f13460d8c1b2887b000621cc43b806f00f200440af867d0cf2224c0b7816d02ca097c4b5415f913e1b5436e859d0b92225c10b8033059e06740af889293471a741578894934321e443a84cf130d267e4cc8992933b0afc445499b8a7214d414e829f0542225444285970c15266626484c510fe22140498966932f06fc00849958b72225a2d2c49910fd167e2cf840d0b49264e44985370a6a003420585a28c93086432488a4932308a411981fd131f14e429a88950b8616ba4c6c5af1129262e13d829f05c5262624b887e840711c443c8875102218bc101498788c6115a4c2c5370a6a01640db89850b4a224a4c2c1bb036e227c33c8892930707fc30d8621044e06cc44a49819146224437186e5111a04644bfc13d12130e3c1bd45738c3618644518061853a225202fc05f00c200422b3c87910ea159c2b984568be3107444643159146228444c85cf0012165429a85e312320c52210c8910ee2162a02ec42100ba223222cc899113a17c443c88750b2a14d42f0866d08b224224bec3b3074919b633684110cd1241e44f83d701b2186444a829d040e0e6417148ad835e227a31bc47510f221d42b4875b0b15189623a8771001e199a153c5950a6e1bbc31b85ec840708bc48341ff840607fc1538625115925ee19381dd067d25e613d802502020f444b382f105c525de00d815f02dd13ae10883cb0451109e275842709d925d633d87670da912de25b84d30965176638785d90e1125ce15f83c105cd25c62cd863b0cd90f3615f83cd05c90a2e171828b05c90ba606c83cd02910b5617182d505d107de0288047032e06540fb815700de25be03c8010918f21ec43e88c6916f21cc43a88b6917b21dc43c88bc92db013c021828f0526030a4b5c35f06c20d8c1b2824f04aa01ba350c00f0ee21b5a05bc00f0eae1b5a059c037018e1a82024c0b3009202da03ec11901220dec1cb822680e301c4044807c8287050c027814492d317ec30c86648a9714ec2a58456914f13143b285510b25220e1898119068e0d4c0a24881864e223c2b788a483df07a40f781ed113a224c44c85c708ea2452237c00d081611ba04dc48101362212243c113022e01ba23bc407080611be29a85370b41))) ((.seq (ReplayFast.packedGroup 6 0x244c486889b085e072c0a08047010a065c0378a21030e0cbc0c0821b00e1072e45283a1073a01c20e0c899113e22742b98a0d13aa11cc06c89e1111a223c28e8695148a1bc437988a5113605a40e0808d01f60ba443f89f50572072c4e7847911f6222a174c0fb011a228c08c8899113e15cc50680d90d2a287c13d82f90396203409e42b993c2223407d808d111e226444f86950a3a27545068a450de6226c37888a5114604642b9861f08e603641f389f5039609f413d82790ad21694383837b09f626041cc8a1b0b25072e0ef802301f6023445181191132186444a889f0ae6187c06c85950a6a241c17185df05f20e6417782fb00ba0ba40b7802d0266058451041c1911e226444f86950a3a278444689d5141a291437888a50de61bd445181190c3222542b9861f08e603642e785d10b2a14d4344890705c6177c1cc83bb05de0c0420f837f06f600b41b2835f06c20d8c18c856900e2249c3048963089505a644e821d0436199c2cd889680e3226c452887b000621cc43b8595129a05a40e581bd04b20704127806f057204cc1d2402d805a01c2524c88d0b9e0f9443c887507ce243421484fd09fe115c2c9853d110a0a14017891d0939291644f8a45148f09f413c8708948b228c08c889f0ae6187c06c890705c61c341cc831306f5290e00786330cdd241644e800f12090f4e1e983e113fb252c4514637912213342c4845d0c2618dc4d088a507861892059c0b313fa1a9a158c5950a6e0ac2359c88913c9033e04980ce8b871bac36086b30b8606240d0494b913a11cc4a5889c8bdb165429b85ed1135281e4d1889d001e281c36c4a41913610b42f54a3f855a0dea158c2b1113528f644985c90ce528ee14185cf0ba20fa41f3868a8e3f02642594563896612dc2b1436786ce1c7a168c6b305a2222a51bc1d70b4608c2295c471111a14ac3b488a30246024426680cb01a20354445888510fe0f9c33d8497013603b41218a37147307f434dc8950d3616aa51bc87f0cf61bac4518769099a17fc50e822b00c2085c35588a480c3268c36f86dd0b8a0182368c9a30a7214d414f829d0da222143058894943b11c4446852b0ed2228c09184cd0c06287251ac5d3001214b42e688590e3928ce33d887e943b21fc1f3867b089215a424b841f01362872518c3e710fd159e29584cd0ece11cc0078566941f15cc5074a2f91460dec45589a3110a131c36a45698dca0c4c38344a790f221d431f856908ae14f42c9437386d60dcc12742cf88fa22542e985cf0942129c44286a3005e1b7c05a867b017221fc01282ce945b0af415f89e48acf032c06880d51116221443f856707ce19ec4ba85930962125a515c8951146003c2e985cf110a0ab401780b10d46024c4ba887e9453227c0dd85390a6e0b9445682c114020afc44b821911160fd42db85991126079411482310096063c0b64645913e06ec17182eb009e14a415e8a01112e0864322822903b2226a4a1c89f12860b8c02b80d901a6160c513c5511109250e3a7889f10f221d415285b10b560a8c44285510e721c4c26289428b5714e429a85aa8a53015c06b80d901a6033443f8891110a222c29484710aa2159c2c849f793ee1d3c2c945778e9e15da512c5491119288e06985830aa622123fbc7f906ce1fda50eca1d06f50f7e44f82eb05c60f7c5004a21914621ec001887310ee0dec1bf831912d5287e44f80d704f60b5250ec38d01d9253643d800310ee16540e681d102c225340de4a1b913e173c1f282d505ce25cc13d827d057a0b04445887f112e0fd41f38497097a12a41424a19804a21fa4cfc2bf1402222c2e58566914f075c10882308b6314e429a829d054216ae44a85ab080e16c222fc8930b8219ca215c42b0c96117c44b844b02ba1bbe01383e902dd10ae2ca8537113610ac15846498c4222543a48603113e06ec238852b0aea27dc344864905c60a8c4428551098a164a324c6270c2e1d240dd887910ea0c0c17881d5009602444cf857683ab07fc2ca8537130608ac0ea889b0dde19242f646898c0609ec13c887f07ce1a2422485db0e0d15d63aa80d9122910de3a68473113e21e443a857505c60a942e182a3110a154439c87130e2a15a422b88a700e618fc21b8a178cde100423545c38a7214d444a85c30b6115d623980d701a6033443f8885111614a42ba88a6942b11cc44f8731141e0b8c02b80d701b221fc44885290b11284e04d84969423159c4454a018a7214dc500491580ae2452110c89f1146283c0dd85d30b9e14e429a839906060dec111822103fa264444a840707de1a942d84a0f853e0a74442889507de263a506c8930b8e19ca505c70707ce176c22446738a6e14d43394997912e21ec001887310ee16540e5819d03ea265c0de4a0587320dea091c119024a048c2c484c51109271645089c5113119b6448889d08e622642fd85950a6a1784336866508362812503ca071139282644e840d08162684333458d8b1a227a503c573053a1994203898e940b18cc00689a09407227c29c85370ae619641738a01857a0b044fcc5bb112d2456066869f0aea222a2c6ca0105c90f7e02b80d913410a9e153889a84f309e44fc43dd913e15cc4e582bd05d50f1e44e8473113217ec43c88750b2a14d41ee83d1078e0f7c44888a3114a245430d800d0bc219b420d86330c7e) (ReplayFast.packedGroup 6 0x178420d82a7006a1db438187530b62107c43988770b1a0be41cc82ff05ee0bec1bd838303e60d941af82b90096010c04280ef011201bc105820881df2274239888d0232227c2e988730ba221dc43c88750a7214dc102806f01ba086c44b859b0cd618c431e845707c603c407780f910fe0f9c04d849707fe11e42db82c10d790f8e447887b10ee135c06d421b8d2a14dc29a82bd02ba086c0ce81a30b3606240b883d787d2169a15cc141027a04c407c888b10fe11e41f38586806b227444f88a30b6221ec001887310ee19940b484070b8e166c4c78897057a0574173839905fe0bec1bd8383033a081415c803504de09a44b542ef8b2a14dc44d86f305ab10b42f442a7913a227c45185b110f221d445287530de20a9c4b886690cca225c320863f0c66101c2e3815d08ae263c2bd8a4705c60e6417f82fb06f60e0c38d8747058a0ae60ce81a1008206240b840ab87ae0f8c45189d5113901c644f80d913c2223434a888f1132165429a8071012207fc05586610572229421186e10c42185c3af85df112a107c16a88a50122227c06c851d0d2a0bbc1228239046e091c181803904fa09ec43f83e70c9203cc0a08131111611e42c3464990fe04f409f81150262221444584c30b0f122c24c4039914a227c06c86950a7214dc01c4423914a024444f80d90d2a228c3ba85871026024444f80d9111e147434a82ef04820c0c174827d04f621fc1f38499091a122c445813112e624fc41042b9815601c4048889f01b22784446869511321d543a488a302320ae444989bd0b3e117c343887f112a03e414e842302790ae64f0888d01561d244518119111e0ac4378875500e2198444c81ff0122227c06c851d0d2a14e429a81d7044e09141cb8303027a050407e80fb01f2160443f83e7039609f438585db0dca081c224837b112a101420882b88397227c29c853505c60b94150829d053e266c44a8885112e0fbc26182c5058616b444584010383122c25d40ab913201c40ff8091113e036434a81c113aa02ac0e582d59126167c33986870b32225c40781ae839702ac44c85950a6a070437085df083e188444a861713aa01c40ff8091113e03644f0888d111e147434a85390a6e0bbc0e58239046e091c181803d007322b41728039112e0b041fe84110b6d00f613e82790e0d00e6048889f01b21a5443d800310e621dc29c853705aa0f3445682e51116225c1608a0107ea16dc10c840d0b32075422580fb0046079c036816f02da00640ab81910022014c01e807f0071075621684290ca502ae44c81c10c4222544ea86e100e2024444f80d913c22234447851d0d2a22940ea86f1047a0c0c386827901fa0b8c17282a5054622140e58893137a264c339887f0802101c2cc8897058a0b0c445857d09761d1c24787250e3e02aa0e5c8990382188444a889f0d2a01c44ea809103aa0c0c06c888f0a3a1b84378870d04f20b8c151888505360a74152828b056207644f0888d01fa091c1ad8239048a165429a85df083e189c43c88750bda19240e5813d080a103c232811b10371cdc25a45ed90f6000c439887700462094036816f02da01940b081c902ae00441a382511265072e44c81c10c42225444f869500e2275404881d506060364447851d0dc21bc4386827905c60a7415282b103b2278444680fd048e0914313861710f221d4324813d027e046c2c0873b0e2a115c03984290856112c1fd846a8383226403881ff0122227c06c8695114607040e585ed1027224c2cf86730d0e16641748897101f0c0c4a945ed839607044f0888d1146046444c807103fe024444f80d9111e147434a85390a6a0bbc122839706060ba413e82790ad21c1c1bd8207053e225444285ed05420fbc20885ac8bdb09ec43f83e71132223c28e82790e0e176c38480d913c2223434480fb027a132422a85b589fe1692177c22b114e086444d86f30bd90ba644f82d5115a20820e5c1c11146226403881ff0122227c06c8695111e229415881cb1126167c339845f0d0e166444a8897053a083c4a741cb911e229415886f10382278444688a30232226403881ff0122227c06c851d0d2a14e429a81d713da09141cb81cb080a1044238813d01fa1c34372820706f6225415cc2a10b59072e44c80710122228c44788a50562075c44f8695038227b411e82450de22784446811903fe036428e81cb01f6008c4f4813d0e1a1c24407880d1332206c40985b48397223c45282b10382228c038809113c2223428e889f0d2a226434481cb10fe03e415c42b1913610b415842b990fe00940eb89f113d9072e44788a50de207044f0888d1146046444c807103fe024444f80d90a3a1a541f389130892226c2ed81d713da1c3412283970606183c07e8313029204f41c0813710a6216c3a341c1913201c40ff8091113e03644f0888d111e147434a8a0d0cb615cc52286f10de6229444d8a0103ae08441738303046501c644f80d913c2223434a88990b2a14d444e847313aa283430f86190ae6228c44a811903821db43a988a514060be41cc83bb05fa0bc41778301040e177c20f802d030e01c404680fb0279061e451811906fe0d9444a80d910f6000c439887710fe03e4012827b027a029c04281f701422882038c8a302320dec18c88a506fe0d8c1b0835f06ca225406c8695111e000c43988770a72))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x224444c8017062a1874309826f0c3e227c4518a0f138a144423989fb11421a54134858b08160824115426f90f221d42b24269913e223c44c82e305d6272c16286708457228c44888a107320d741bd833d02462234291854f02161624108c4c910fd059e44f801713f6228434a888f1132165429b853501b2059c30d89190bc617844d7888d083603f4108874d114a16341ae834312f6088619482d51135084645080fd113e036423989fb0d2a21e443a82110122079419e835306ba0b8c2c68a15054a22940e2813d027e046c2c087390e261c5422b8073085218fc50b421188e6227c4fd88a10d2a165429b86690cca1004203840d001a166c4c7889704220d741a1833d03ba082444d843304371be42f44211913e21e443a82e305ca163415182c505862294442888b0c7e18cc2be89d7097908260ee81ed123e226a0e2c89f0d2a10dc2c688a482cf227c06c8473002e27ec4508695111e22644518315138a283c30f82e307320d741bd8119111a1074038833d03ba07b407fc90f113501c6082810710fe0f9c228403590f221d426285650b25005e44f888f0a3a01c444880170ede02a444e8035141902a6447889907b60f541e588a3114a1b84378870c806b22443b7847113c22234447851d1132275445183d107aa0f041598123114a19b448a86f1007a1864386840b0992131444a85db10fe22142248025012600bc07f80b10172266200bc071112211c444782ef13c2223428e889f0d2a22642ca8535002e224c4de89930b3e19cc506845f0d0e21fc2cc889501ae225c01e88a5115a0e641dd82ff060600d4370875f0bc6162c2c486170ada256201ac89d112e083c451829d03fa08ac1188043010e022c01a403d8eaa24aa01ac8a3112e224445282bd033a059c0e28a21074a04942b88590802f01c4448888f05de147444f86951132165429a80170dc227543af85e3113a00f40ff86210c2e189c44a8529006a2294453830305c60b94151899f110a131434f4035913e1474448875f007a11c42e785d110f221d4378856f0aee1c44386858f081613244ac868d08522094225401780e22244238888f05de14744f0889f0d2a22642e783e5114600d40eb801704fa09ec13c89cf10fe0f9c24b8499050a122c44580190eda1d544528211015227b4453808f03fe07f448685ab09f212c42c840a9913e0afc0668249060625cc4cd89d1112d006610d8708802f223c177803503ae228c038889108e22784446851d113e1a5444c85950a6a005c07780190bc616c437282e307320c0c17d89ed009607dc0fe80a906f622943aa812283ef227c45185b10ba6173c29c8535112a16ac35283ef0b5e17042cb89fe8033227c34a888f05de01c4451803503ae005c07789e1113207fc00c40ef912211c4447851d11320134027805701ae034c06689ed10fe2214445824707ce122c2b585a5093a164434284a9111212fc1fa88968033228c448888f05de227c34a80a9114a1d5400c40a985d20c0c4534019912211c4446888f0a3a228c09182ef03ae227c34a88a50de215bc34f858f0992131422e887f110a157c012898b01260a7c268852d07320c0c1788979015214143a2837b045a20cc3864017911e0bbc01a81d7114601c4448847113c2223428e889f0d2a22642ca8535141e1db409180170bc61b9410482210aea19c417582c11149005e038889108e22784446888f0a3a228c3b681231132227c507803505de1a5430f861d0c32184c32d801705c60f7c2ba88a4802f22540eb88a3111e226443d800310e6174443b839905fa0c0c180830506f60dfc3728313061e0c6438686f50de21bcc452821114020d941b0836304662534043808b03ee25ac00b801904c900d6038889108e2223c28e889f113222743b680350c3a184c0778a0904fa09ec13c89cf0e12169410dc4fb0b1500d6038889108e22784446888f0a3a228c44e876d02460bbc44f86951132165429a85e30cda199437288a5001a00d42c5820b819a15ac44540ef80e2224444e876d08e2223c28e889f1132187430980ef00ae0334508858a81df226444e8619112a184c30e861f00e2224423889e1111a223c28e88a30eda048c44f8a0f05de1a54171839907760bfc179837b0dca0c4c38686f50de222940b480ef0b36199c4d084c9098a21fc442802f123903be4528891112e057415e83a5033a15c401b869f08f6222a038c9e1111a227c34a88990b2a14d406c80ab00e2178c37086e5114604642d880ef112627042cf845f0d0e225417181fd140903be44f80ab00e222642ca85350bc61b8445185b113c2223408c86e501b2223c177851d0d2a174c2e7853901de02440eb820913da01f418181fd05c622542d5827d04f61a9443f84c307de0f9c2d285af0916165c445895b112d082644f88a30b6214e429b822105c60b9c13e8279040a22944b982bd0582280444588970cbe269a102c75303e71bc438440ef913e02ac03888990b2a14d42f186e1114616c44f0888d0232178420d86e501b2223c177851d0d2a14e429b889d08e60a9c01a87030eda03bc137826903e60b9c4b982bd0582280444588970cba269a0f9c8a3023221ec001887310ee0be41cc82b907060214044896a81df227444f8695111e0bbc06c80ab00e222642ca85350bc61b8437289e1111a228c08c84730a3a) (ReplayFast.packedGroup 6 0x24415388a103d606ec0ff82270606070444781130c1e266c44982d9112e0ba416188a5111617d42be889b039628644f541c1854e228400b889d03d6227c0dd888f113214dc29a82e705c60a0c13a8277112611bc43f85f307d6226c2d084010b32225c4ad82bd058a0702153c0170c062262150c2a3144d0a2e4458303048e227c44482eb112e0fd435c84ba84c711fc446425d823a0484442847f09c90766245888a824f11fc2a484e4815711fc2ad84e481532214451887910ea144c3af84c50aa2071439d840508ce14cc25a400d911e226405588910ede144c054889d13aa11d445183d107822294378803d0ade149400684c9098a11ec2c78665110a027c22e81270a0a13442af41679122142402b80d701a6033443f88851116122c2b58166835f223445085cf0012228c18986ec82cf152449a84090b21049637182071119044e29c8535053a0a8414f860c813f222c43f80010ba221f404f84908073228c43d800310e621dc016896b06fd005e44f8017114200e41ed83c68073227c00b89fb11421a5444788990b9e17442ca85350072224c2cf8673141a1a3c2088599113a145c44b8167024a24642f08315135e223420d8113112209541ad835d1286229410b81af009e08a2092c88f002e22842e8889f13f6173c01c859f0d1e19cc2088a0d113a059c4498599112e145c20089930d2a226443c887503fe076444881250606097430b86270a5215dc45688a484bb223c44f8695007228342e8801713f6173c2cf868f0ce610444498599112e228444e8167024a0c0c1cb899308020764448851708be225445189c5053a0a9c171837b14461de2092c89d044e08c4047820f0249076644e889f01b20244113830305ca22b416282c303832294445857d0381059e0ec81e9024b244c44d4039913e005c4fd88a10d2a223c44c85950a6a059c44e81e5024a00e448c85e1135e223420d8113112211c4288825506aa0d6c1ae8943114a191415285ab1452013c11484eb022d0956448851108e2228419e83450202040c43f84c91226226c1938881114a1d3c2c54113913a227c4fd88a10d2a14e429b80d9012203f419e835506b60d7411482e305ca0a942d58a29114a0ac410782151376225a01cc12502ce227c00b89fb0d2a223c44c86210c2e189c44a852900722244238851104de044c171821b8546221426285510b21044e44788990c2e189c448826f0b2a14d42f385df083a223444e81ff1142079434a83030462260c02581130e9e22944538117843209a2089c2f11122144423888a1113a07944fd86950436162c07a8998807322642ca8535024a179c2ef841d111a107c3f68627113e185c2948621112a1f140b3889d03fe1f5400b88a103ca1f6c40189fb0fba1fd434a87d3111e21ec001809101fa089c3d8824504720d6c11b823d048e0c0c19e833f05c60a2c17289c5061a097415282a304c61fec127888504aa0b5401c82b107461bdc3ff82b30e421d3c39387f90f7604f409f8113022e039407085810f4e084c3eb827d05e6130c160c2c110fd0bce4478581110a227c29c853705e6101c1fb85bf058a0b0c44584a109790bce3dc878f0f6e1fc4442879f0fc6226420e87ad083e1e1444f87eb111e1ebc3e685390f8616543e585370f7e14d43de85cf07ca21f425a84b3094214bc25284890f4a222c28185050f360b0c05f82c7085e10e421684950f8e1e4c3f387890f1a1f3c3cb877e84fb223c004887910ea21f413e421390e621dc106821300dd0ace447889d111a00e444f86950a520b8c152809110f221d4159847108ca04f422b811b0e2a1cea16ac5110a2e04f443f80e5058300944b342b3913e1a5429482e305462214152889d01222234447800910f221d443e80390dee071409e813f023603842c0873b0e2a09f622b84d90852140a0e2c5510069049600b88a102ce22740f2889f13f61a5444788990b9e174429c853511460c544e281ff038a22442388511054e1de4158856f024a09f44dc8591045a0e5c1ad82b301ae034c066887f110a222c1f3855309160dec2d2849d05420a7434884af13de2252159c8a1113e0b8c0e5829f10fe221433b8a24824b224423888a3114222740f289fb0d2a14e429b839906ba0c0c17d83450462089c1078215038e012c04788970dde05bc291899b0b3216e4446837b07fe04942c842a791221444238889f13f61a5410d827d0b1615bc2b588a511160334174427d913e015c26282e3053e221210dc8910a2211c444e88a10b2a14dc1ae8303068a08c4115889b085a086a115c8910a7214dc440820f042a162c44b800d07fe16e20e2c89d03fe227c4fd88a10d2a21e443a80d90122089c1ad8303067a0b8c07e8105020e0a8414e829f111a21fc44a888507ce11fc26189110c4618541f784b708ca115a0b3c89f002e27ec34a888f1132165429a847302ce2244288822b0c361d942f185e1083608241ae8a15038a015c0698a270b11082629a88990b2a246444689af111e22442888473114208240f2833d068a0404081887f0992244c13e858a841326bc44788910a2211cc4508665081a00341048589045e162c1a2845904fb220444d422b82ce224444f801713f6228434a888f1132228c18a89c504561d6c32c88a507ba0d7413481dd064e0d12134c5950a6e2902115c88f02ce))) ((.seq (ReplayFast.packedGroup 6 0x283c3b3888f08e62414413820d05da28b445282050cf61b2c43f85ab01f207f44c0420d911e0bbc00b89050b46071c0eb88910a6a22642ca8919111a046417c8303027a264407c840310fe112c494867b041713fc38441cb8396278444641cb9132186444a861f0382224406c80170bf2071c0dc89d51146283c3b3888f03960bb451688a50de20814386867b130207de07c887e8397224408c80d9002e226417c8399027a049407c8a330e0d070600b88990bf2071c3b3800f111e133428984750382215c4348421030219920e3c8930cf2167a0e0c475111e144c00b84cd113217e44ea88a3141e1d9c00785950a6a06e405784210b1208bc01e856b114a222c06682bf05da0e640c085e30bc219944338197911e144c451801711322784446812308360dec51c855e8303223c44c861d0c2609ba089c39905d902be23a888f0a26005c2668767113217e44f08819111a02bc07c887f07ce19ec3048451093213fc2ec40af93c2223400b8819111e144c26684750ece22642fc800f109a199430e861304de164c0958619112a212431280d9037227544518a0f143a009441b80af05da043444280cf012600bc2f7410d88ea21e443a84a70a7a229422b82bd0c7a225a057c017106e009444684cd111e09bc2c9812b01b2228c004887910ea21f41cc82f106f626944b380a701c6115c41784d90852141a00bc899002e02bc2fd889c81af153444640af815e005c44f889907b6180c45040af802e226405785f51135030e1898103067902be44c889f002e0b140898891054e2284159888f0b2a14d430085fb084a11c4288889304ea035c025804f015e1774086830301850436448889f05ca0b8c2d888a3054a16ac1518885098a15442c18591114a15ac4ce40c391420c5c44f889304ea2274448835d05f60cf41a2816f064e22040e388a50462030c45186e70e9e22342c581010421030e0fe85ab0e5a07da057c0d7009e012c44f82a71142005c44c8601112609d416281131122223c2888471056602bc18189eb04160b8a057c899002e17ec44e81ff0baa035c045804f0086012c023889f054e2284300889304ea0b140898891111e144423882b310f6000c439887710f221d429c8537045a229c1078215114a225c2dd856f0d6e1ad4172839906ba0bf417a82fb02da05bc0b18161038e0d1419f80f504c22234061889502ae0044057829d0546228c44286170c4e1d3c2628944815f0c7c0c28895041e083444c81ff1122000c4398539032e0604126831d015e1cd4394858e8187225c448887910ea18542cb899507fe0fcc2a58582815f222c43d800304a201e41278213015e0da4061810d06fd035e00b88990c02224c0e080d70046072a0e0c89f054e228400b88990c02224c13a82c502262244447851108e210942fd82b30b2a14d42ee831704360d6c1818345064e2204452822b114606bc2d88167038108ae44889430e9e15542c7421b913a2244450889f13da193427582290576228c44588a5019a1d3c172822b06ba0d120e5c5d10b9e0a9c00b88990c02227c450889304ea1a442fd889d058a044c448888f0a2211c421282b303fe089c18180d7004e0134012845310fe132424c84f9039616442c587271145035e44c8017054e228415985fb113a227c16281ff044e091c300889304ea044c448888f0a2211c4444889701ae266c105c8a30c2e189c310826f0436225206bc303002e22642fd889f058a044c448888f0382082c181889f054e228400b88990c02224c13a85fb05660b1444781c100ae035c066887f1116122c14542c5837606e444e85f71125044e44c8017022617d444d42bb913a14e429b864d058a08a2089c89f02260aec2d888a301b2226400b82a711420acc29c85950a6e14d430085fb084a224c44e85dd04ea024418b86e7111a03f419e835b06ba193411482e5058b222c1078215058e27e215dc113113e036444c8017054e228415985950a6a18042fd8425112622742ee827501220c5c171835d06060cf44f680fd11461b9c44642b38bfa07ac44e4113802e226408985f51135044e44f80d91132005c2f2889d01220a9c45081eb037607fc11383030382044c4518621112a0a6c14a824706b618044498275058a21fc153889f1132005c2f2889d037622840f5809103fe089c1ad82470226228c310889501b20c0c0e08295053618044498275058a17442e7869105ca0a8c442888f10f6000c439887707ce145c26185a5092e0acc245847f0f1a222c446810700460aec19e816d02de0c340ab816312010b1644988a110f6000c4398877004a04140b6816f067e055c0b1816106462402159c88f0a2e1ecc44f80d91132005c2f2889d01220a9c45081eb037607fc11383030382044c4518621112a0a8c44284c307ce17442e78601112609d434882e50fba1f042fa87cf0f3e0a6c14a82a50fc61f1431386170ff60d6c12287d50fa2175c3c387db0baa1fb43fa88030fd61ebc3e685390f8616543e585370f7e14d43de887b000621e443a87970b4a125c246848b08fe12043c987a511161eb4446878f079a0b0c16382bb01fa1ffc45287c7112e1f9c19e833f0b760c3437b82150c96093c3f887d708ae095c03a87150af6151c1f187f90e8e1ee43db87a70e9e1eec09f877b01761e6a089c89f01b2226400b85e5113a) ((.seq (ReplayFast.packedGroup 6 0xcf41818247047e08f412285d70baa036400b888f10f221d409280e9038204f409f858103f2228c30b86270e96157427484d508ae11942148501040e114c0118889112e1aa43258740840f009c1f388890dd6027a0fcc0d9027a26ac090888509ca11fc24282c083830cb445280d9099a11c444087590b2615242a68a35110a228c3a3829f0d5a0bb2074c0d9107e03a409e412581b2005c44c888d0626228c30b86270c421d2c44a8125027a04fc08a811b01c222140c786970e7503ce44c8089113a07fc04880d90376005c4478a3d01e622840f28227048a0d6c11e81c10212143419e81f385aa22320e0c899011222740ff80910376005c51e80f3114207941138397111e165429a81c101fa041c082888d10fe10741f389110bbe1a0c22684050822179c45181cb06f60474090888508fe24d42798426839714e429a82b5053a16b444a41c19132022444e81ff012206ec00b8a3d01e622840f28227047e0d6c12280d9111e0cfc19e8683062e271420e841b1146223430b8621112a049409e813f022a046c07088850d2e06d4452874b0373063c39d41b58b2a14dc1938220831f223c2c086f70e2a09f2092c88d01b2005c44784cd0ec611c442a81c504de22142c98115054600bc29f80b101c609f2079c017147a2264044889d03fe024406c81bb111e278428e82ef111a28dc122812501f603f407c80f310fe0f9c33d8187057222943a881f2830f14743b484710e0e176c2284125802e022444e81bb113207fc51e888f05de28dc123824503ae2784446851d0122036443c8875024a1014207847108da119409e80af0232210c08a88a3110a1b843ae86971035049600b8089113a06ec44c81ff147a223c1778a37048e0ee412285a303ae2784446851d012203640928857105604f409f81191086045442288a3110a1b843ae86270d2e1cec4378187114a0c9c51683aa830f005c3ae88990dc2223c3788871030e1c443628740824b005c044889d037622640ff8a370606091c12281d70122036444780af099a1da405482ed05ae28b445286f10ade1c343a385930bce28d2057c017111e226409e813f0232228c370875d12821c3438386f10cf6229443f8131004a1aca054c017056a14e429a84cd0ed202a414e829f0da2018444a88850d8e182a054c017056a223c44c88a30dc2185c313862101520a8c44a4089911e02bc0448511112103fe2d882b511460a842d54089913217ec04488a1015e042406c8017001e223c44c85cf0ba219cc23985170a1a1a5443f888d0d02009422280ff0c361d8448b89af0cde02440f2885d067a218c345834d06aa0d6c1ae80cf02da08cc44284c70d361a5c0c786df10ca0bb2057c0af1122223c23a8017099a10842b5888b019a15bc4528a2d03021dc42c48089001e22642ca85350bf619cc2f183150d2a0824395855106ba16ac44282a305d902be04488a1002e223c44c80af00aa014404680910bf6252c07f807101fa17c207fc8990bf6022418a861f114627145078017001e19cc06c88a1111e03fc1768a2d024a229415881dd02ba0cf41cd835506f61bbc08c85f108a103fe45189c51142223c44c839906ba0dec19e811903ba03fc44640af913217ec0574125912e14e429b82d7145a27342dd40af8112228429a8899024a165448c888d01fa005c18a8761135e178405780d9001e21ec001887310ee1a543398473120a106c337886d104e0794431833d06a60ef41aa835b06ba04f409f8233022a046c442869b0d2e07e439c886b030e2294516813305da0eac243829505360c8419289b6830f001c43c88750856221a092c8990c36187c2b980af01b2022445088a3041a223430c8895036a184c30e85e5002e003c44785390a6e27143398473083a01c40928823004607b419e835506ba0bb416b8a2d114a0ac444488970c7616ea092c88f1142223444c841d00e2271443c8875121611242168429004e0f9c44d845710fe077426a833d06a60d3409e89ab014a0484442810d890a13b2057c017001e22643b88475109a02bc2fd8664815f005c44c861b099a11d43b881810b2628d40958619112a06d4451884d001e179433385730c26187442480d90112223c2e985cf0ba221e443a89c50ce620641bd884707160e6417682d7145a043445286a30c7e1d1c36f854b14921a2a044c88f0a3a0704027804b00aa005c44c85f9038e06e44ea88a3141e1d9c007888f015e024404486650cce21844f082ef0c3e22340ee811906260dec1c8839911120bb444b8a2d139902be0e0804f00aa005c44c85f9038e06e44ea88a3141e1d9c007888f0b2a14d444884cd0842162401e8181114a178c3328a2d0dca21041118a0505d902260e0804f0096015400b88990bf2071c0dc89d51146283c3b3800f111e023404480910cca278405789690c3e18744468895023204941768a2d114a1bc4102870d0cf61b2c36985db040e21fc2248389080603e443f888d019e259c44280990ac5049644a8017038e228c447889905f20e6417e82f1024a1c3438386f10cf6061c45241c1911e070428e81ca8383005c3b388990bf2003c43481c108e619920e0c8990bf2070444880d913aa228c507861f041a2784446420d823203f4189897e839714d444c85f90b2a072c48c888d0bc6070444880d9002e071c0dc89d51146) (ReplayFast.packedGroup 6 0x22bc00e815703360652069c4cd134a14f405c8a2a809f19ec1f38186808b005c447804501a6228428e8017008a034c45088990c06005c02280d311420a24447827b10fe132c02788910ed20f9c23880191251013e00b804501a6228444c85950a6a013c2f186e111462464446811904f621fc26586e505120b7416f888f0b9e0f9417783e7092e0a1434d80ef0176168c04881fd12ae08ca077c89d0ece2412069c2890a6e14d413a8277112621fc2e483eb0b4102a608c81f28113224400b847503021082027c017008a0b8414482dd111e22644f0851d0c06223413d827910fe132c1f3892901522244044861f0c361d9c0278707011a03ec4c040899132223c00b80450512180c13c827b10fe132c1f3851d125202a4448848b1116278444682ef01120b7416d82df113a07fc04885a300fa072c38588a50dea04c4481407d913a07fc2f386e500fa228a027c88f0a3a005c02788988153180c28e876908e2061c40c80188113226404488a1056627ea044c88f1132181413d887f0a32005c0e380bb05de22740ef804f8ece11cc344404581de2284044889d01a607ac0548017008a224426681bb111e22642ca85350a2211c406684250bea22942ee889b145a0c5c1938345077a0d6c1ae88fd09d615c4027859101fe0bb2069c017008a224405480ef062a1d8c29a88990b2a246444689af099a022444e81bb111e144423880bb019a162412a88a501fe15441ae8a2d110a034c17640ef9132180c05488990b2a14d42f186e1114616c437285e1002e01144488769111e144c2668089113a06ec23880bb019a0bbc2c4822f114a03bc0cb8a2d022503d62e685cb0e8902a644c8089113a07fc00b8045112213340dd888f0a2211c405d80a9114203344528a2d01b6045c2fa86011136224c2d18a37064e0ee41ad830311fa0eac1a2857101ea162c446876302ce228c1ba82ec822f036c450889d0176005c4478899147a06d406c835b068a1a0c07a85f081b3036444e40db9142227400b889901b617d4300889b112628dc1ad897a81b7228444e80bb002e223c51e81b5067e0d6c06cc8a7022e08b2066c4710a2215bc31440a9808a2244238888f0a222264044889d03fe005c26681bb0c061da4054869f007a28f4177856b114a28dc4458a2d0606033417640bb802e223c44c8607147a07940eb82ef1141012644581310749011606d80490112227404880d90376005c44788990b2a14d428f820f0c06109430385f50c0222842ee889b020e041407e83170b4621fc446822907ce132c3738245072e0d6c11b823f048e0c0c45183450b620c8c19582ed05ae0844109804501760474090888508fe24d4276849709e61b2c14384b28177228c00b887f09960244447837b147202ea109c2d7112621ec001887310ee14e429b8535111205bc0b688970dd6058c2ce85b7111600ec1fb82b700a6004c0088251049e05544c64211864e229419688a3027222043ac838310b21d1a107c88f0a3e22740dd80171132173c1f285950a6a24642f18a3d111a03f407c88a110fe0bbc37086e507ce132c33d81d71146125c2d88285147201f206dc0490112227404881bb1132165429a82091232036c4464209913a005c44c85950a6a180c21286070bea22842ee889b062e168c4a3833c81b70124044889d012206ec00b888f147a036c45089af03ca0cf41ad82290b4607ee15882690432229206dc8990b2a012429a85e1083e005c51e85e31232022444e809101b206ec447887b10ee0bbc37086e503ae228c4f685b1023209141cb824306060bb403e8383027a05240788a2d03f62164087828f10760c2406d837106d5072e3a886f10e1d07061f589be81e7029443f4021804e008c01089bf10fd03a630b887910ea1c9438a846713ed012644c80f30bae1754044889d03fe024406c81bb002e223c43c88750c06181c4508227048a08fc18180e90a3e041c08280fd10fe22341f384cb0382012430b86270c4202ac44a8885054600bc17680bb0aba049627484d508ae119421484528177221443f8141016202d424180bb03b21272024c1c1002e03cc44c8603114203a4082887f09960f9c07e888d020e223c28f8089113a17d444d85a303fe02440dd8607044e0c0c125823f072e091430088930bae175406c88a303e60504092828708a60ff4208846d08ca072c17682d7145a22942c082090d9e126424b848b08fe120c445888501760122104c8a5111a21fc447887910ea082410784e909aa115c2e685cb0e85083e452888f0a7214dc2b0800509aa14b428387430916195444582c30b6d0826452888d10fe21e443a847f126a139c27284db09ea115c2e68746824b21fc1f3888d111e147c2178125110a07e623f893509e6139a0f9c25d1119070600b80f31132180c45080e9020a21fc26583e701fa2234083888f0a3e022444e81ff012206ec30382270606092c1cb8601112617d42eb85d501b211c409c812708a6221421781250c2e189c2a6876304de164a092c089113a005c44d85a30376228c14f82ed06f60dfc19a830b06220a3c0e881f5129903a644c8089113a07fc04881bb01e6181c113823d06b6091430088930c06228406c888f067a03a428681f281d303cc44c85f51136180c4508607011222740ff80910376089c1ad833f065a1804449897b114a))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x2ec4f0888d111e0bbc00b81c7008a22642e783e5099619ec1f38913121a112421785db0e221bd427f834704fe127c2b48897050a228c2ce893a8147002c048889903fe02ec2ff888f05de005c2d18233048e08f412289e1111a071c041887f01aa03e401280cf015e221423880a3017f052408c88a30c2e189c0e240a388e2005c266888f05de226443c8875026e164c22e853d0142176c228844f081a0fec1f484291112115c2e589948143005c44787070e1a19e43788889114a1bac05f4083817622642ff89e1111a011400b84cb0cf6013c38384110cc6179c36a807d1346228a005c9e1111a223c1778017038e011444c889d1296003c30f861d0c32184c23988a3112a199c08c81b100f2002c0ee80fd010621fc04c80d5004a028415782ad110a131c50386d50cf21c0405185630806112c2168429016e229432781b50d5e220c05fc131111502de31d86ad0d56225c445815d13e62222051c87f01aa278444680fd1146046423988990c261874447887910ea0604019845704fa10a441e85028143005c0e3887f004a03544f0888d11460c4c07e888f05de0774000889503620464239800f008a21e443a837b071e0e241c8839b019e029c1a38885036a131c45284a70c7618fc05b8143112e115c4458581017a05741fc80a0810727844468899002e252c451800b062603f40e3888f05de077408c889d0c322254239861f001e011433d83e7145e11241cd85db068e0cc4388400b911e0bbc44e8473002e003c333807913c2223444c894b11460464309861d0c3e071c022887b000621cc43b887910ea013c43f80d501f20094005815d02c6058444b86eb0c7618f444588a508ae04c4019814302a20e3c1d980cf014a007444280970022131c128807b074e0dfc1688a0680f721ec00188fe8067226430c8017099a060406985928017278444c8017113a11cc02780990f221e643f9888f05de003c33380790fae22344a588a302321ed430c88950f8a187c3ea87fd0c2618743ec878d0f5a1f743e987b3008a1fa440187af0f9a14e43e185950f9614dc3df85350f7a00cc3dd800b055e0ab43f1879f110a131c50386d50ac619e420187c10892112c2ed841f085e10b421487ed0e1a1e143c487cf0dea1bc427b84fd09fe1fbc40088a50c9e1ea43dc87950fee0b4435785b30fca1e943e3877c801700cc00b81c711322274239804f10fe00944f0888d01f2252c451811901462294005847d098e222c4428131019e05440a1400b8146229401989e1111a226400b889d08e6013c43f80f901aa1fcc44782ef001e199c03c894b1146046430986190c3a187c3ec81c710f221d4005870d0bb61b94227837b085a10a41c78457028a04c409a807a8017228c45287f710021f843dd89e101321e44446887f01f203543cc87d702321ed444a87c50faa1ff42398017001e1e343d681c70fa61ecc022888f1132174c2e7887910ea165429a86f50de61fbc3e7800b05a21b6436b86a30cf21bf43e087ed0bbe107c3c280bf08ae193c041888b0af201ea041c8a3023214e429b82cd02620b2c2db814307f600ec0a6814f071e112c016842f0106288205fc01705a21f9c02287e91006223c3d787cd0a721f0c2ca87cb0a6e1efc29a87bd085218f423184610f161f2444b87b9059a1e8c44584bd0976128c25684f5091e1e6c3cf87a90f261e0a005c88f0de61bd445289e1111a21fc07c80d5114604642398017001e0bbc0e3889910f221d405f8131026a01ec22b800b0852107c227407b9116106432783f50d5e01ea05fc97d0285002e43c887508ae118c43f80d5111e21e443a845700e610a431e800a814700cc4f0888d1132005c44e8473009e21fc07c80d5111e0bbc007866700f2184c30c861d0c3e252c0e3887910ea1bc431d863f0e1a115c2ed86e5130215ec228804307f6102c050409990fe22342e783e510fa026424440a1912e21fc01280f901aa22540d888a302320dec1c7838907260514053819d017e1ab4445807b859e12f203cc89d02d21904452404f8cf6282a019c9e1111a226400b894b1146046444e800f08e6199c30c88950c26187430f888f05de071c022887910ea13340c085670b26013c43f80f9004a034c2af8457094e01cc214863d0c72190c23088a5089e112c44b85db083e1c3437a80a300160fa4154889710fe009444680f903620464071802d00660ed41db807a8067225c452887f111a21ec00188730ba221dc1d583a5021e0dd41b1896b01ee01bc04a8079002200cc050819d04ce0992071c1b1034a05e403dc1a1031605c2005c8a510fe009444a888d00f6002a051c2d1059a1b6444584ab097901ee446887f01f2228c08c888f001221e443e83bf075a0ebc1bd802d014a029c0718a2101461364283400b912e229443f80f9112a06c445181190ba621cc43b800907560e94087835f06c20d8c46a88f911e6239c00588f711ea23c4077838707120e4c1ca802d003a06740378997006601ec03340ef912e21fc01280f9112a06c44518119118e22dc45e887b0b9e000c439887706f60c6447688ef11d623a447288e311c2237c46e88db11b2235c46988d1119e233446588c9118a230c46088bf117622e4077819d034a069c0168039014e007403780ff814225ba077c87f07ca000444a81b1007e00cc45988b51162) (ReplayFast.packedGroup 6 0x224c51b83970b46011445181f306f6268c030805b0daa1aac35485c51116225c44a80cb02ba00dc0c6405b802e21fc26588a5111e174c2e889a300c21b54168840d0b3a169424586ba8073000c43b8595060e07d40de400b913200e400b8891099a022444e81ff0bfe1da4005867d038e223c43c887505de0334238869f0b4628dc4528589045e15ac2b8856d0772117444584570b96007447e83a50dea1c22024c96b075500e600b800b0cfa071c447889913c20bbc051888d009217fc0ff80910176168c1198245010601cc07d8039103a0a0409e887f02320f9c45186490dc22294378871080732784446807301f6005c005867d0092024444c81ff017617fc44782ef0b4608cc122808300b6092c1cb80a3038e1c2438386f50de21bcc2f385db0dca01f445288a304b604641c0813d06c20d7c1b1847100722534206842f08a901ce00b800b0cfa0124048889903fe02ec2ff888f05de168c11982450106092c1cb89e1111a071c02285cf07ca01cc19c828110fe132c1f38497050a043c36a84110b3a244c4868897085e09fa041c9e1111a028c00b888f0ea21da43ae88a505720464451407380b60124048889903fe02ec2ff888f05de005c2d18233048a278444680a3001619f402280830e0e21fc2f3807d01f2228c4d18119027a13340b2818680b70124048889903fe02ec2ff888f05de005c2d18233072e2784446800b0cfa011400786190c361d9c44a88a30ad20464517404993c22234051888f05de005c005867d038e011444c887b000621cc43b887910ea22744a5800f0c3e187430c86130ece11cc45188950cce15a408c8079145e0e3c1c3838b077e012404680fb027a13340c086a10b26207451588170a7a034c384820508ae21fc37a88a500e609b413983ab12d6016c0164049913a11cc00b8767001619f40e3888f11320124140887f07ce1824497844909fe176c3884049802e226444e8619112a002c33e804513c222343b3894b114615a4007861f023228bc1df888f05de11cc33380790c261c2438382050dea1bcc2ed88a508a2113c20584290dae193c16886af009102be2e4859d13fd02861d480c5075500a64b58251125a00a4008404f85a20182019c87310ee0d941b1806e80172264005801711221334044889d03fe17fc3b481c7111e21ec001887310ee21e443a89e105de0334238869f017622342d18a37114a1624117856b0ae215b41cb83b9048e117444584570c2a185c2e588951146048c00e88fd074e0e9437a832f0e1a1c242ed86e50cf20dec154803300f60084128816f02da058c0ab80108067223c1778017038e2264027887f004a1144444840d07f6265200ec5390a6e0b4416689f88017005c0e3888f1132278444680a300161d9c3a887690d261d7444e88a5114617fc0ff80bb0122036408c82450571002e05189e1111a223c1778017038e011444c800b004202340ef80fb006617fc0ff85a3046609141cb8247003a2074412813f01de222444288970dd6131c087859d11161b6409889e2803b002c0468033113207fc44782ef002e071c0ef85ff0b4608cc123823d048a278444680fb0042028c0578471101a204444488970b3a00e433d887f019e221405f8535002e002c44c80330bfe02340ff888f05de071c0ef85a3046609144f0888d048e03ec05180af102200844068889112e167401c867b10fe08f4079809702da0074001887b10ee21cc0b781630022056c0ac80a70dd6222c11b80a1017a01f40c880528073005c266888f05de071c0ef89e1111a011444c86d50e0e205403e403393c2223400580fb111e0bbc00b81c703be023405180451132165429a889d1296003c30f86191146225408c81b100662074189820d027a0aa414b814b02fa0d4c1c785ed145e017438285de8067005c0e38899113a186444a81b1111e0bbc239800f0cce01e44f0888d1296228c08c861f001603ec0ef808d0042028c022887b000621cc43b80d310fe00cc09e815102fa0ecc07980cf003a025c44284c70072268c50386d50cf205bc44480b702c6058444b86eb114a0044358888b04a204c403d83a68073028c4f0888d1146046407d808d027a0e3c0be814d0296005c0e381b1111e0bbc0ef8021113226041bd87070e1a03ac33c86f100da05bc452806302c200e2019c87f1132186444a81b113c22234451811908e6184c30e80fb03be005c01080a3111e002443c887510fa20340c0803308ae10a431e8897111205ec05388070a0e202c26c40d39132005c4a588a3113a11cc30f800f13c2223407d808d0146011444784cb0cf60f9c4ba87070e12268c2ed898108aa202427f89288147005c44780cb01aa222c43f848b07ce24a2005c9e1111a223c1778045002e226400585ff03fe02ec2d18091046609141cb80a301fa034c202840f082211c40778885021e1b5433d887f01320354259811b0279043e34b80e281df034408a813c81c7228c08c831301bf268c1bd40d393c2223405180fd0016024444c81ff017617fc44782ef002e168c119824b047a0d6c12281c701a621fc06a8025019e02940538885098e038c45186e10c2e189c34b81c5027a04fc08d80e501be1cec1a3818f036a2292071c0d5111a03f4048888f001221e443e81190626246c09e8347026e164c41883310a7a141441e84d881a7))) ((.seq (ReplayFast.packedGroup 6 0xcfc44b88a5065a220435485930a061d1c26885cd103e03a438e40b588e2005c2668899006a179400588a1056602f444e85a3045a08fc2eb85d5111e21e443a80b501a6223407a8105027204ec43f83e7024e114c24b8885085205a4241854d0a9605e6451861502e7225415689c681eb11c401a88990c02179400588a1056602f444e80170b4608b4123835b0bae223c19f80f5065a2204214817081a711c400b84cd006a226430085e50016228415980bd113a168c116824706b6175c44780fd01a60cfc214856d065a05c622982070a0102d62388017099a00d444c8601112617d42f2800b11420acc05e889d0b4608b4125823f06b60e5c2eb85d5111e173c2e8887910ea28ec3458453085e10a4069888d024e221406880f5027205a42a6854b114601dc30a889511560ab4017833506160c441bf80b5052625320b4c59309e213a207ac471002e133444c80350bca002c45082b3017a22742d1822d06b621e443a80db067e229419688810b2603d42a540d3914203f419e833f0626220445189dd0b2500d600588a1113202f400b80d303c200d444884cd0112227404782270772038208dc3eb0289038600b8891099a022444e800b1142223c0668471114a16242c5845d0ad615c4070826e806b034c046800b1142078400b8021113202f4022888f0b2a14d451e811b05020a0c43f84cb07ce24bc24b848b1116032c01a889d146e0e5c11f814d0daa059c446841d08fe177c34188850bce228c4d188a882cf002c4508899017a005c04d80e3021e188434c8885112a04544e3414d913a17242e2859d112a225c01b8172806b005c265800b1142226405e8045111e174c2e7800f0c3a1864309861b08e61b5445189a30d4611fc258888d006a083208dc017147a002c45080d3020e02340f08021113202f429b85350236227451b824506b608f4123833d067e1a0c18b841d0886279c44681c902de172440685a7028a043407980e50279046e00b8a3d001622840698107011a07840108899017a0114447887b000621cc43b800f0c3a1864309861b08e6225445189c5067a0d4c1cd83bd06aa0d6c45581db110a199c2638079023605340a786d50dae28bc4d1811f070a0594444816d02de02dc44b86eb02aa058445286b1111625ac193812f0749059629b853507ad053e44c888d083a22844e2833d06aa0d341a98017111e21e443a8a3b021a115409e84290242115c26a84ed090a11fc079414d9146041c04681e10042038c08c86d5021a04f208dc47310f221d44068035111214f44e4889681a7002c4508899017a005c4478a3d03ba034c44880cd099a11c445280890b12162c06c889d08ba15ac2b8826f0772038644588fd0b960072069c00b1142005c51e81dd113202f444785950a6a034c44e8a370122168c122835b04960384446841d0bbe1a0c2f388a302360414038887f07fa10242088923089a10bc0a2814b066e09fc4ca81370b9607520a5c46d1146005c44e8899017a28f451b824b048e0d6c1cb85a3001622840ee887b000621cc43b85950a6a045c1a288a5064604dc0ae81d312ee05d4444801f002206fc0ad8039037a0e1403b825f0c5a064c0ac41458a6e14d433f85a6826f10441fe85390a6e225c35485b68237226420e8683002e28f4450833d05020a0c43f84cb07ce125c488847f08e2044e4d5888481c3005c069889d113202f451e8a3704860d6c1cb82450122002c45081dd01fa046c19e833f022e044c3418317138a2294013804d083a116c20f88a30c2e038208dc00b114203f400b8a3d113202f4022888f0b9e0f9443c88750b2a14d4140828310fe132c1f3892f092e122c44580cb026e179c30b86270bbe107420f828501d6043c077813d0daa046408d8411080e12d422584290e6d04de4478017147a002c450828110fe0f9c497848b1116032c2658283092e026c07e8899017a011445180e3138a046436a813d0822148c224841f01d9044e00588a101fa005c069889d113202f451e8a37048e08dc1ad8397048a02440ee8045067a0cfc08b8683138a229420e845b083e228c30b8113026e03bc442810f098e26a436a86a90b9227fa02bc057019627644d44137802e1334075840d0165044e44c88a30c2e002c450831701fa02f400b8a3b021a038607580ef027a04fc442811b01c2043c0dc40eb802e223c26680ea821b032c06a888b10fe1bac33f888881d70f94238826f0b261054214895881a7002c4508017147a077444c80bd008a223c2e985cf10f221d4007861d0c32184c30d8473112a228c4e280d30d0201c4228844f004e102c1f38a3b08521b5443f84571346035414084d50d460cf42a0839b069a038c08680f281a7228c00588a103ba226405e8045002e223c43d800307ca21e443a841d083e223407e811901a60cf41cd835106b20e04517837b01e20a3451d82a90612044420a842f085a10a422b83e304ae070c1278039065605840e740d39146223408c88a101fa0a04141887f145e132c1f3838d092e026c07640c5912e228c08c88a101fa0cf41cd835506ae22ac071837b02ee22140c584c703421ab436c40bf8a3a223a05ec61f03fe2272005c88f0a3a2264301800a80c3229400b8891099a2274022888f1346018436a82d10822240c2b8858a80fb032c098814080e7005c43f84cb113a) (ReplayFast.packedGroup 6 0x5441a6813d0cee02444fe409790fe035445080bd0bca180444e88930122089c0128096810b223c000851710fe035401a800b1142042400b80b3113202f451e8025010a22740488227012f09141ad823d027a0cf407280f2810b226444780010a1a002c340841f0a2e21fc00b8a3d004a035401a88a1021202cc05e804510f6000c4398877001e186430d88951146271408c867712ba03dc1a9839b0696025c04a813d01c60e04016808501221b643338079018a229401980ff12d5031645080b30d52225c0ae80c4816707740f18a3c806b144444740018016228444c80bd002e00d42f282b3113a168c11683b900020382055c88d015611fc45180a9027a032c06a849b1115029e00b84cd0016228444c80bd111e038c31387330b2601f630b826e80e7122c24780a710fd000644c80350bca2274048800b11420acc05e80170b4608b411f8237072e09142eb85d5008a223c43c88750c02224c039807d05060a0443f84cb07ce126424b848b1116034c446847f110a00140598001082211b423286d508ae135427481130a86151419d80df114502ce065889d01220084083814d135604fc451813101662292000c899006a17542eb85e50016228415980bd113a005c2d1822d047e01cc300889300fa0a0443f80d309960a0c1f38497111a11fc00287970fbe223c3c68453085e10a400040d3911e00d444c86011126002c450807d050221fc00b84cb05060f9c24c848b1116032c24b80730bca227404882b3017a168c116823f04920e5c122804501fa059c32486d50dba229405ac59d029a1ab444b804102d6067203ec073006a226430088930bca2274048800b11420acc05e80170b4608b4123823f048a175c2ea888f01ce03a41fe8409082202d42e686170b96228c4ca8889009a009443f80a9027a03f44468005126a11fc24584e7111613bc27a807d01a502d644c80350bca17542eb800b11420acc300807301ce03a4232846d0876103c44985f5113a024405e80170b4608b411e824906b60e5c1228045111e1744004887910ea115c05a888d0256135408284e709d221fc2a18541099e140c283832d0df6122c2498137111626d40ae82d3006e1aa40ce40b5913a024400588a1113202f400b80fd01de036c19e8885114a0c4c08780b51145039e449889d0122226405e80170b4608b4123823d06b608e4122800b114214e429b8021020e22240b780db067a0cfc44b86eb039222942ce888b00da1aa406585b70b7604f41f985cb01ce04aa074c7dd00e6226401a85e50016228415980bd113a005c2d1822d047e175c2ea888f0f1a03d444680e9020a1e5c43f83e708a610bc21481f9000a132c0004005910a03444468005082e185430b8895114602a42b082ad005e139424180b08003223444c80350bae1754447887910ea0004451862708ae150c26a84e88003226401a85e50016228415980bd113a005c2d1822d047e175c2ea887910ea00fc22e8457099e1cd4000403f81522234447889910f221d427484e509aa11fc2418457110a188c068817280031ff444c80350bae175405487b507ce22343d580730f76180444987c10bea179444e80910016228415980bd002e168c116823f048a0114447800110f221d422e84570c5a13542a0852d09a6171427387a1110a1fe43ce848301a21e3c09d848b0926222c36a89b500fa268c2d488a50162104c354803f07f104ee3d487b90f121f3c44c80350bca002c45082b3017a227400b85a3045a0c0c12587d70fa2175c3c385d50fda1f6c3d987f50faa01143f48803111e1ebc3e685390f8616543e585370f7e14d43de85d100121e54282832d0df61fbc13f87c7112e1bac4ed86a90f4a1cfc3f386d90ffe268c3f0878081d303d403980351132180444985e5113a024400588a1056602f400b85a3045a0c0c123823d06b609142eb85d5111e036c19f88a5065a03a409585cd0c2e172c451874513b61604444804d028d03a600b80e9111d04ae446888f113221e443a811309d2139426a84570c4e228c4d5888508fe121443f80d5004a0292089c87910ea117422b85430a82044c45140f580e600d444c86010bca2274048800b11420acc05e80170b4608b4123835b072e09142eb85d5111e21e443a80fd01de036c19e833f110a2294189832d021e228c30b8627016a115c074c4290afe05c205ac7150a8e1cea039c0351132180444985e5113a024400588a1056602f400b85a3045a08fc1cb82450bae1754022888f099a11c405a8283050221fc1f3892f092e122c44580cb01d2114c010814d0daa059c44680730b0a13bc2744073913200d42eb85d50c02224c00588a1016a0a0443f8017099a0a0c1f38497111e24bc245888b0196179415980bd113a168c1168397047e01140488471048a03a42298021029a1b540b3888d024e221436b8817102a20142fa830304921744004859302561ccc26e80b1114601cc281803f06661bec39e86a912ca276a074c88f0916222c0658471002e133400588a1113221e443a842909fe13e42c9812b01d215242a684830a9605e444240e98256117406585cf07ca21e443a888d050a03f429e814908ae04c42e685cb01a71d1445240b588e2005c2668035113218042f2800b11420acc05e889d0b4608b4123835b111e174c00480b50042041c21f888901b6))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0xc2c44580c901420d841b1807b129a09441298011005e004c043807f00a500160268017113202f400588a10166017c2f280d3047e0e5c44e85a30bae17540008045111e132c28d807100560a0c140833b066e00fc448809101fa22342fa83e7125e125c245847f111622140028067114a1ddc0988903003a0b4432b859d0d4d019e265874b114622ac0f9889506f617144d186da807f013400588a1002e01c4015833704e20a0444c888f0a3602f4059805f0bca034c12583b9113a175c00087590ec6228c01c803b914a005c2d188990bea01ac13f86eb111602841b0836306be253201cc8a5002e01c42d1888f01520f9c1af892f01420762015c04d111e146c44c805f0bae17542f280010016228443c8875012e224408380fd111a0f9c01587770c2e189c39381248057002c450804d012e224408383e700be22642fa860101fa223408285e5113a024401a888f0a36005c05e80b301a6092c123823f046e0e5c12285a30bae1754000887b000621cc43b874b0d7e228c0f9803b065a0cd4191832b06f60e04146803f01960504097802b0036007c0088251037e01a41278039005e0aac0e9888502ba07e409b8452805705b412f802a807f223444880170996223c44c888b0afa122c49a849d0976141400283f109ba00fa01dc89900be175404b8891009a223c28d800b114203f42eb8001002e1d2c45181f30d7e041c2fa8601020a179444e8091006a02f405980d30496091c11b835b072e09142d1887b000621cc43b834506160c4405580cb028204bc015801b003e004412881bf00d200bc0e881cd007205841bf824f052e0a62017c42f00cd00ae1f3888d002e223c43d800310e621dc29c85370a6a22240b6816f029a225c09b81630b6e114c01d81f900a62214017802b02b2056c00840ab87ce005c265888f11161bac2be848b04fe12ec217893c812f226401a804d111e146c00b80bd00162284059805f0bca034c125824706b60ee444e85a30bae00043ac8763114a228c193834506160c4405480170042229444c86010bea01ac44480968153229400b85a3111e22642fa83e708e2114c217827f012f1bac44580a106c20d8c4a640718382224a026c017113202f400588a10166017c2f280d3048e08f41ad8245113a175c2ea8001111e14e429b8601018a00d403888910122013443f8025050222244bd8097112e2294446859d0d5216dc2dd850d07e6172c095404d9122024406288a1008a005c44784cb07ce145c0268283050224bc24b848b01c6222a026c0170996224445080b3111e25ec19e88a50e96228c4d580a90626221409e80ab009a0432038c899018a00d402f85f5002e02f400588a101661794069824b047e0d6c1dc889d0b46175c2ea8001111e21ec001887310ee133428884710eb21d8c45288a3064e036c1a08283050209c41358313061621fc44683e7024e24bc24b88850916120c44580a1018e0ddc1ba836106c601ec058894d04a200ac217801100ca114a02fc01700be002c45082830b3e0a0443f84cb04d609c400080b3113202f4447808507ce126424b848b111601c444e80d30b4609141dc835b0496038419b80e7112203342388763114a228c050836106c60d7c03d8259007203a4081806b111a10740e8842d08a903a6238888f1242112c217894c81cf017c00588a100020a0c2cf828110fe005c265808507ce125c44784990916222c038889d113202f405980d3048a0d6c07083370496165429a810701fa223420e89110bbe113449184710bce10bc3bb827f026d0386022801701c2038e44884cb0196024409e813f026222943a586bf114626b408c826281c3005c45080b30eb21d8c45288a3064e27141a04071911e017c00588a10506167c140887f002e132c1f380850932122c445848d000202cc44c861d0c26186c3b884730cc21d5c32c80891146229400e8131064e01c408380fd12222232038c88b0196005c4c38353069e257c09f405f802e226402f8035147900a61b0889d10f6000c43988770052093a02fc0010016226405e8017111e017c44880cd0ee2045c452405f802e002c45080b3113202f444785950a6a0384446850d083a177c34185e700be034c1ad833d020e0414038887f081210440a2844d124610bc0a5405f9132165429a80e1111a10742ef85e71146002c341888f0a1a03140008017114202cc05e800f0c3a1864309877108e61d5c32c889500e2229419e832706a60e6c1a483551156221426380e308921154010808d085e053c03681650a4e05b40b780d502ae058c09e811f00bd038e01383fb07d222244ca40e18002005c00588a10166226405e80fd01c2036c06988a506b61d2c19e89c51145038600588a101fa031400080170166226405e800f0c32186c3b887570cb2225445188a5138a04644bd835307360d541ab814306f60e04098839f0742222c37585bd02ba06840ce818b008205da000c899000200d406240df86a604f2069c89d0b4608b2062c893002e22643008a3c806b06dc0d889b3113900064478001006a144444840358002223c01a850d111900d600588a1000200d41418085911e226428b887f0502224c300859e806b000401a800b1142042400b80b3111e226428b850d012e1a040628441110a131c04240c590fe005c51e802501aa228444c80cf022a) (ReplayFast.packedGroup 6 0x18fc52189590b2500ce062800108ea005c3b8800f113217ec33281b70cde087c05d85950a6a178420d8919111a223c28884cd11460c5409182ef0066162c2c4822f019a26842b5855f114a00d6318888b0d36225c01b82cd03fa057449c8232806711d429a8899000216542fd8919111a223c28880170ee2228c09185e306360c54062800f0cca06dc337821f0176178420f84cd008a21ec001887310ee028c427800b10a2004c43f8025005a03dc076867d04da09cc0a983b104861c24350814904661bd4425813304020122016c8a301260254442869b03fa08cc1228397049208ec123814907020dec016813302bd004e42788990bf6223c28880170ee2133433d860907ce20d42da8708801722642ca85350bf6178420d80170ee2003c23a866f111e1444266887910ea2294378856f0c7e290c102859308ae19ec268852d0a0a1d1c355809e8003223c01a80010a1a002a000c0351132000444d85e700bd002e01980970016228444c80011136004c43f8071007e224408280d50066228c0358075011a01344528035002e0084447887910ea179430e8613138a0cf41a9834d027a04fc4d58053014a048409a8133110a222c242842709aa115c23484310c720fc42354075811a046406f80c280d7002c450803303da031201ac03f112200cc04680170042004c43f80d50016228408288990002226c038888d006a228c30d889d03d2260c122835b047a04f419e80e5014900d6446803f112200cc046801310fe035400588a1020a2264000889b00e2223c02683130232229409e83530cee0d0c15981b48067002c450801310fe00fc44881051132000444d8071017a223c43c88750b2a14dc06285f504d210b415880350b9617a445286f901b6187430c861b08e618e444a88a31216115c4e2888d0d0201d41a18119083e0d4c1cd834b06a2050c1c080f1005a04cc019403f802e223c266806b007e0234047889d0a22022201fc88f0a22002c450801310fe01ac085803f114607bc44c8001113601c430d889d130608f400b86270c2e179c010805f00ff005c3b184cd10fe223c4468099019e22142a8869712a2071201fc88f0a2201ac000807f007e025e062800b1142004c43f810b1132000444d8071009a229405e803501b500fe00b84cd1132179401f407f80160004035807f1142004c43f8899113601c402688a5111a030c1cd835b018a2234005806b00fe005c2668899017a00d404b877108ea02240538899006a002c000806b00fe005c266889b002621fc03880bd008a223c2e785d10bea0364007877101121b54406868a80ff22840f680c480e322841418281112617cc2cf404d9132000444d85f5009901ae00b84cd002621fc000889b0016228444c80bd008a223c2e985cf10f221d406285f508e209a42168511006a0a0415889210b96113c452840d1476116c08b826f0c32186c3b886391146164c36a8457134614f435140138002226c00588a1002601ac446807f020e01c4448407f911e22642fa83e7083a248a038c00b1142000444d801300d62234447851b113217d41f38471085a0282035c0fd0206001444840138002226c44c806b0bce004c446805f9132165429a85f513bd014e065894880272264000889b0026224403f800b1142017c035861b113a260c1228053114a005c0388035099602f444785f507ce145c08b828305021694324848b0196222a035c0011136004c448807f00a6229400588a100be226400b8071006a02f4451806b113a089c1ad80a8805700ac2f440a98002226c00588a1111e22642fa89c5036a0d02035c88f0002226c009889100fe01ac44688990bca142c1f3842d08e6028620e845480ff223c44c8055011a17d4489406b913202f400588a10002226c02f80131122014c45288a300fe005c038803500d6025e113889c80d7223c28b806a80ff04641898245072e0d6c0a18381073a0d02035c017111e000444d88990bca019c0108619112a184c30e88a30026224408c800b11420c4c02988a500be02f443c887507ce09a42168473036a115431c8341083a017422b835307360d241a5835100da03c4016807502860e04040803386120f8c06e803280cf11cc489405f802e01c4447889903da0acc0f2891308e62272029c0011132226c2fa804d80020ac444740139132000444d85f5002500ae37c83408027005c038800b114200ac14082830002226c0028013111e143c44c8035099602f402285cf07ca0f9c23882b104d210b44978497114a172c22a848b036a107422d8285009a03641ad8341138a228c3b181c4809b005c2e985d101121a8431a88170d7500ae000889b113217d4015403f9136005c447889910f221d42ca85370c261dc423a81810b26152c21886390bd500ae00588a10002226c009888f0a1e226400b8071006a132c05e887910ea0f9c23882b104d210b445285cb08aa045c0da841d08b6186430d87710302022431c833f111a2254451859308ae0e6c18988ab0a7a2212002c88f113217d40024013802e01c4447889903da0acc002c4711225000600588a1113202f400b888f10f6000c43988770166000402f85e5113a034c2d183b906b608dc123824b009a001443f810b015a041444880cd0c0203142fa8763114a00d401288a3064e22240b6816f068a1bac130816302c2))) ((.seq (ReplayFast.packedGroup 6 0x11c4010888f0a2a005c2668105027221fc1f38453085201741938345050624bc24b84f909c6164a02ec87f1146005c2668001111e21e443a88a50ade164c290854b09c622144c4849d09fe006444a85ab0d3a1b041c187190e8d00660fe88aa8027002c44e8001000a008400b8029007e08a41cb84711146223c28a84cd008a22642ca85350ed2180c4f085e30bc2223437280130e0a03f408080cd0b1208bc02d8196802727844468595000214d444c86030bc2005c3b48471111e001428a84cd0026229402e887f006a19ec1f3892901f6006202ec4711146223c0028515002e1da44f0888d024622642ca80010a6a180c2f0841b0bc61b94177800b113a0084014803f0452091c1cb80c5099a011401280f90d3e1624117805d0ad6065c34d888b13460aa40fe80c907020534035867d0da900d644c8603002e223c43f867b121a0f9c10589288027005c3b4888f0a2a133444c86f1007a176407c8a328017000444c800b0bf60c52005c475002e1dc40078001111e22642ca85350bf21784332841b05de002c42780cd006a2292005c535113200042ca85f91232223423a80170ee2003c33285e1000a223c20d82ef001600d44088012806b11d4451888f000a145400b87710a6a226400085950bf224644468123001e1994337821f038e261401084cd0842268402e856b0069004e00981f680bb1624117855e8043008405d889c8043005c44c800f0ee211d42fe80bb0cc9001601080011132165429a80050093107437385dc800b001444e80bb002e0004014803f04520d6c01080331142223c2888471018a1d8c26688990b9e0f942ca853500b217d421282091136177414182810dd221fc1a083e71102012202cc00100662284447851108e2031400b8763099a173c1f289af06820cf40da82830502229443f856f07ce01262c989890aa20a1201fc017111e22642d1889b0bea07ea019c8990b2a14d430186e10bc500a629c85370a6a01640db81ad036600a4449402d913a14e429a872f0452225410c82170b8a01242d74029912e22542d585af07ee11dc36085b6804300cc4518005113a005c2668001111e22642ca8535018a144405d81b70042228418a85f5088e10fc104842511360a0c14085dd13da26240d7831706b613841a08881065a140a010c005113a03140db80bb002e00cc01088a30002223c44c85950a6a180c17785e113da017411c806d00c60194014881d005900a644c88a3113a02ec06281b7111e180c17789ed048e0e5c2ca80010a6a178420d85e313c2223418d84710a22005c3b48123099a01142c4822f019a157c0cb88a50d3606644d182a907020d7c03580290cfa09b402d402d911e144400b80330042028c01640339146001444e8017099a000444788990b2a14d406284710a2202ec0db803311420c542fa8209084a226c14182810bba27b443f81af062e0d6c1f383411312220419384e3114a1d642c94033800a227406281b70176223c28884711146005c26680011132165429a876913c2180c177888d0bc617844f685a302460c6c20d8397007e1c14019858b0b1208bc06688810abe065c34d819900c100ce44c85950a6a000430185e3007e1c1437f8017099a0314447851113c222344518005113a02ec0db82ef13da090c18d84710ed2048c2f0841f01da00cc078823d048a14ac416883d029215c42818505086a20c44c488390c5500fe00b84cd018a223c28889e1111a22644518005113a02ec0db860305de27b412185950a6a00042f1831b08e21da409185e1083e03b40198247072e106c2d18045007e162411780cd0abe065c452869b0332268c154838100d619f438486f500c101ae43d800310e621dc05786d50cf205b40b7815702c60584008825100f500fe00b84cd018a223c28889e1111a22644518005113a02ec0db860305de27b412185950a6a00042f1831b08e21da409185e1083e03b4019852b005900ce013802510fe19ec509402d802e1da4238888f0a22133445189e1111a048c44c8005113a02ec06281b70c060bbc4f68245029215c42c982430b2a14d400085e30636178420f80ed048e08f41cb85a3008a00cc452802d026221fc445867b0916026c33a403393c2223445188990b2a14d400086030bc60c6c2f0888f05de005c3b480c5036e02ec2888471099a011437885d90cf219ec33e89a51112065c44b89a30b3a1aa436c4005800a00cc02f88a108ea005c3b8800f099a000444788990b2a14d406285110bf6252c2f0866f007e204420d89a1114a162c10181b50ad615c444d804d1115017e44c85f913a900ce44c85fb00650136452821d0c62225c0ae81ab059a00dc49b404987ee2652019c8a3002e001423a8771001e1334000888f1132165429a89190bc219bc3328315111a087c2898985038e048c0f3841b10220bbc2c58589045e26842b5855f0c62222c34d8897006e07f40ae8233049220a400582cd0339001623a80170ee2003c000888f1132165429a80c50a2217ec48c85e30bc219bc332888d083e106c05d821f036e00cc37086e9114200fc45281b506820d341ac835b0466001443f8281004a033c03f8885000e1a6c2a8869703fa1ce2002c0bb113217ec4478511018a11d400b8771000a24341f3889b124e03ac13f89c2807f005c3b8800f08ea19bc266888f0ade) ((.seq (ReplayFast.packedGroup 6 0x21ec001887310ee21e443a80350072124c492848b09da222c26a84f30196114c2368465026e115c01b815d111225dc03b801f002206fc03481bd03a600bc04080c10d5a1d1c003874080731414270849c806b004c44c800100120c542fa889b05660014448800b114617ec44e8017005227b41ad85950a6a10942ee831705060d14191832d065600b4082887f07ce132c1cb8245111e06bc28685390242138c26f849d0a06122c214888b019605040968035110a006444a85ab0b8a16bc34e86c107da0e0c3a3871b0ac100d6451887b000621e443a869b0ab215040fe845707020dec03b871905520a5c1b9402d9132228c00083150bea226c2fd80130566227400b802913da091444785950a6a10942ee81af0a1a03140028891041226ac1418281110a21fc263847f07ce2622004c001000a224400580131146005c44788990b2a14d428e860313c20bbc05185e30bc2241444680b30b461b94382841f005203f408c8009027a21fc0a984cb07ce03b404d89888027228c4508013003b005c0008767113a00a4002889101221d4445280bf0d2602ec04182450059004e00080051122002c45088a3008a005c44788990b9e0f942ca8535018a147430189e105de028c2f185e1120a261444681d70b461b9420f8119001221fc265867b07ce1c244c486f1050a229434d82b900b607f448440099122223408c80f9027a054c12280ed0466024c0fe8012800b000400280090066228402a8017111e144400a809112620074047805c803b00744478017099a001402a80090ec6144400a80910b1624c42aa826f0ada15c406688a5007e02ec00080331142011444c85390b2a14d401a85f5084a226c2ee83270dd21cac39183410c220ef432883a50b3a0b4436c4035911e005c266800500aa00243b18511002a02442c589310aaa09bc03b856b111615344468571019a22942ab803f0176022c04380010066228444c887310ee165429a85e30bc226bc0da80590e621c8c20f83bd069e0d441d480f1061204444b6806f06de0db200ec88f002e1334002805500121d8c28880150122162c2b5888b126215541378571019a229406280010066228444c800f0bf619bc31781b5009a226a00ac017113222742fd894a801300140288055002e1334000888f1132165429a8015006a1da43b88759062a227445282b3011e14442fa8425007e226c2ee8327062e00242b585710ada222c00e8341068a0a0c056887f07ce126427c8452803b229444d8327113a228c1de835b11fa0ea4118801d06f207f4328803b00271a6c44240098012005c01a87590ba21da40008315113200143b8889d0bea0054452889b064e1bec2ca8535084a177418b81af007e223c28880c501220acc02a84cd10f221d429c859109be138c29d85490a9e140c0098885124e10a421e854b0c22194401c8341068a0a0c05689888073167444d88a30a7214dc29a839b06b200e413f88950b5616bc36183f70b6d00d64478511111e005c266800500aa0004005858b0ad6222c2b7822f002615b42b88589002a226443c88750a72165429a8035062a0acc2fd85f5084a227444d85dd007e22040d7831709c615242a7854b110a1844328803b06820d1414180ad1462262201dc59d114a228c29c85370a6a0e6c1de88fd00720b4416688950b6e0fdc2d74035818a223c00b84cd000a0154000800b0b1615ac445856f114a08bc00985710b1200544518051113214e42ca853500c2180c4f082ef0bc617840da888d0dca1c1420d812304de157c308869b009a07f451b83970772065c02788fc80172264048800b113a17ec18a401591460014028804b008e015400b84cd00020114447889907ca14e42ca85351142144c3b4800b0b1600f411785890ad615c44528013111601840478087011600d402180c50c06278417780bb007e178c2f0888d0dca107c20d8123013a09bc2af86110d3600ec0fe8a37072e092411a8247032e0e040af81570029018600b8899113a003c2fc86648087223c00b84cd000a015445087690a260004005858b0ad6222c01e822f002622942b88589114601440258045113214e42ca8535006a031430189e105de178c2f08905111a075c2d186e5083e106c043808b024609bc2af86110d3607f401d8a37072e09241218247032e0e04076809502bd00ee45288a100a2010c0258017111e226402686310dea225c2ec82cd02ba19e433e81a902dd002e00b88990122180c4824005800222642ca8535000a002c01d806102062234373841d0bb9018600b8763111e145426688990b2a14d4238805d0b1203f4024888c80bb11c400b84cd111e14543b1805d1132173c1f2854d0aa22234142810110fe0f9c24e84f912c2243202ec4710b16164c07e80d68077002c0008033114100e60fe8a3e804324d427784ec8027229445185d300120d9a005c0170002002c44e8029000a0084451888f0a2a22642ca8535018a00fc114839707720d6c125801311420c542fa84251136177418b805d0eb222941938345015a09c443f803b0071017645080010042223c28a8061020e0172030c899114216540008535062a10942ee8317035e17d444d8471002e1334022888f019a16242c588a50a9215c444088fd068a0b4414189b480bb22644508595000214d418a84250bba0c5c0d785f51136) (ReplayFast.packedGroup 6 0x2005c4478003113a00141e483e1000e2292002c003113a000400b888f1132228428e876b000a22941e783c31122228c2668471006624c42aa807d0b150016000801711421dac44c8603111e1474001889d0de21c3437088a307b2001a001c001002e223c44c87730bf6000c1e98891099a14440668089114a0f24482400388e622642fd8017111e228428e89e1111a00144528205000619ec43f80f9000d001602f88a30002005c3b98899078a0f0c31b8060800722844f0888d111e22642fd82ef0a3a11cc00080170ee60314378820500121c3433c867b0cfa06ac372887f004a000c444817b019e22142638005000f03344484005802e00240d588890722223c378805f114600043b9800f113221e443a83d9078a04a40308667017a187430980790c7e02dc22b8a070af60df438d87468007031400b867b10fe00944f0809911321b9433e888f0de2223402f88a30bf60bbc28e8001001a11cc3b9800f10f221d411281df00c2199c4b480bd0c3a184c31b85db0c7e115c05183c5025211441fd84030816000c4428a2b0172033a001c88f0af6005c001809f0a0a14c4268852f0e8e1b0425c4003911e15ec451801711321aac2508a070e8e130438d807307120df2000c00b1142001c00288910002005c44788990b2a14dc0628015012200a40f2803f000608a41ad8013111a03f4008889b0bea10b44d7802a8027001c00088990b2a14d40244011800e005401f80c5001622840f28017000200a400288910122000c114824906b60914022888f1132165429a8011084a08242ee828305021b9c374808510fe22341a084cb07ce03bc193892f110a229424586971352015c44580b50db500460038015007e031400588a103ca005c0008029000a22440488003045209241ad8245008a223c44c85950a6a24644d7888d067a0d040778283036a221445284c713a626a2001c007002a00fc062800b1142079400b8001005200144488091008a223c44c887910ea165429a800f0ec217ec23989190bc226bc337888d083603f4001889b056218bc31c88a508ae06d41a08353077a0d6c0778233110a131c34d86970a8e07f436c873905a21c5c1d54003800a224400588a10a6a226400085950bf6246444680fd002e001c3b0800f08e619bc4d78015007e03140f2802901220114447887b000621cc43b8013004e010401180250036007c43f80110a2e046c033890d030a249c00c88a5036a0d041a9835900a609fc4f2401990fe132c00785cf07ca002431d815d00320a0c36d89890d2e0a1200cc8a103ca000c4398539067a0d541ab835b02ea067c0ce823303e20624148818280270014448800b114214d444c80010b2a17ec48c888d01fa005c0038761001e11cc33789af002a00fc06281e500520244022888f002622940da834106a60d541ab835b01de014c11988851116131c34b86eb0daa1b640ae85b30506170c0bb40139132165400085350bf6178420d8919111a005c0038761001e11cc337800b135e005406288a1000a01142e783e510f221d452180090c7e115c38a801305060a0443f84cb07ce1b6c34b8285010a2622009c891114203f43b081e50052024419e835306aa03bc444888510be1a5c4aa400b800e00040194007800e004c45180051122000400b888f113221ec001887310ee165429a80c5003a0c5415985fb0bea1804212889d0eee226c2ee8091005200fc35f89ed035e0c5c016839706b6092411f824706061434082887f09960f9c0178989093a0a0c36686c909160d142d5888b06560c8c00c800b02ba222401b897702ea007c0aa801104a2093c164817f0345002e442887910ea14e429b889713b616dc325864707ee12cc25b855908ad002629c8537112e18ec4d8400780020014448800b0026228c00b888f1132165429a8009062a0acc2fd85f5084a227444d85dd005206bc18b89ed0a1a09141cb835b047e00b408280fd10fe132c1f3802f13120a0c1a28327114a00840838006805f228c29c853508fe120c442811d01a2006444a85ab0b8a16bc34e80310161008643f88910b0215f444580cb02820474090888508fe0082003c0131132000400483150bea226c15980051122002c45185fb113a005c01489ed06b6165429a84250bba0c5c141834506460cb4016810510fe0f9c26580fd0496091c120888f035e143401f8601018a))))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
theorem cert :
    (ReplayFast.runProg 6 (ReplayFast.evenMask 16) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by decide +kernel
end C6R7LiteralCase0

/- Direct consequences of the no-triangle fork hypotheses at five and
   six crossings. The final theorems specialize their fourth-port tests.
   No private replay modules or assumed exclusions. -/

namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega

def near (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.union (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (near s) ≤ 2*s.length := by
  induction s with
  | nil => simp [near]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (near (y::s)) ≤ l.countP (adjacent y) + l.countP (near s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show near (y::s) x = (adjacent y x || near s x) by simp [near]]
        cases adjacent y x <;> cases near s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + cap k := by
  have a := h.split (near s)
  have c := (h.capacity.2 (!b)).2
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega

end Wedge

namespace Wedge

set_option maxHeartbeats 1000000 in
theorem six (a : Nat) (ha : a < 64) : cube.countP (adjacent a) = 6 := by
  have uniform : ∀ x : Fin 64, cube.countP (adjacent x.val) = 6 := by decide
  exact uniform ⟨a,ha⟩

-- Translate by a. Only the nonzero displacement of the two centers matters.
theorem two (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    cube.countP (fun x => adjacent a x && adjacent b x) ≤ 2 := by
  let axes : List Nat := [1,2,4,8,16,32]
  have small : ∀ d : Fin 64, d.val ≠ 0 → (axes.filter (adjacent d.val)).length ≤ 2 := by
    decide
  have nz : b ^^^ a ≠ 0 := by
    intro h
    apply ab
    have t := congrArg (fun z => b ^^^ z) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using t
  have lt : b ^^^ a < 64 := Nat.xor_lt_two_pow (n := 6) hb ha
  rw [List.countP_eq_length_filter]
  let candidates := (axes.filter (adjacent (b ^^^ a))).map (fun i => a ^^^ i)
  have bound : candidates.length ≤ 2 := by
    unfold candidates
    rw [List.length_map]
    exact small ⟨_,lt⟩ nz
  refine Nat.le_trans ((List.nodup_range.sublist List.filter_sublist).length_le_of_subset ?_) bound
  intro x h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  refine List.mem_map.mpr ⟨a ^^^ x,List.mem_filter.mpr ⟨List.contains_iff_mem.mp h₁,?_⟩,?_⟩
  · rw [adjacent,Nat.xor_assoc,← Nat.xor_assoc a,Nat.xor_self,Nat.zero_xor]
    exact h₂
  · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem triple (d : List Nat) (nd : d.Nodup) (sz : 5 ≤ d.length) (c : Nat → Bool) :
    ∃ a b z, a ∈ d ∧ b ∈ d ∧ z ∈ d ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = c b ∧ c a = c z := by
  have split (xs : List Nat) :
      (xs.filter c).length + (xs.filter (fun x => !c x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : c x <;> simp [h] <;> omega
  have large : ∃ t : Bool, 3 ≤ (d.filter (fun x => c x == t)).length := by
    by_cases h : 3 ≤ (d.filter c).length
    · exact ⟨true, by simpa using h⟩
    · have h' : 3 ≤ (d.filter (fun x => !c x)).length := by
        have := split d
        omega
      exact ⟨false, by simpa using h'⟩
  obtain ⟨t,ht⟩ := large
  have hn : (d.filter (fun x => c x == t)).Nodup := nd.filter (fun x => c x == t)
  have hm (a : Nat) (h : a ∈ d.filter (fun x => c x == t)) : a ∈ d ∧ c a = t :=
    ⟨(List.mem_filter.mp h).1, eq_of_beq (List.mem_filter.mp h).2⟩
  generalize d.filter (fun x => c x == t) = xs at ht hn hm
  revert ht hn hm
  match xs with
  | a :: b :: z :: _ =>
    intro _ hn hm
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hz := hm z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨a, b, z, ha.1, hb.1, hz.1, hn.1.1, hn.1.2.1, hn.2.1.1,
      ha.2.trans hb.2.symm, ha.2.trans hz.2.symm⟩
  | [] | [_] | [_, _] => simp


def overlap (a b : Nat) := cube.countP (fun x => adjacent a x && adjacent b x)

-- The first two terms of inclusion-exclusion suffice, even if a column
-- neighbors all three ports.
theorem coverBound (a b c : Nat) :
    cube.countP (adjacent a) + cube.countP (adjacent b) + cube.countP (adjacent c) ≤
    cube.countP (near [a,b,c]) + overlap a b + overlap a c + overlap b c := by
  unfold overlap
  generalize cube = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    have eq : near [a,b,c] x = (adjacent a x || adjacent b x || adjacent c x) := by
      simp [near,Bool.or_assoc]
    simp only [List.countP_cons,eq]
    cases adjacent a x <;> cases adjacent b x <;> cases adjacent c x <;> simp <;> omega

theorem recover (x : Nat) (hx : x < 64) : ∃ u : Word 6, pack u = x := by
  have all : ∀ y : Fin 64, pack (fun i : Fin 6 => y.val.testBit i.val) = y.val := by decide
  exact ⟨_,all ⟨x,hx⟩⟩

def Port (p : Path) (u : Word 6) : Prop :=
  ∃ i j, (p i).1 ≠ (p j).1 ∧ (p i).2 = u ∧ (p j).2 = u
def Near (u v : Word 6) : Prop := u ≠ v ∧ ∃ x, wordAdj u x ∧ wordAdj v x
def Fork (p : Path) : Prop :=
  ∃ u v w, Port p u ∧ Port p v ∧ Port p w ∧ Near u v ∧ Near u w ∧ v ≠ w

theorem liftNear (u v : Word 6) (a b : Nat) (hu : pack u = a) (hv : pack v = b)
    (ab : a ≠ b) (pos : 0 < overlap a b) : Near u v := by
  refine ⟨fun e => ab (hu.symm.trans ((congrArg pack e).trans hv)), ?_⟩
  rw [overlap,List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,ex⟩ := List.mem_filter.mp hx
  obtain ⟨z,ez⟩ := recover x (List.mem_range.mp mem)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ex
  exact ⟨z,(adj_pack _ _).mp (by rw [hu,ez]; exact ha),
           (adj_pack _ _).mp (by rw [hv,ez]; exact hb)⟩

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.port (h : Sheet p k w d) (a : Nat) (ha : a ∈ d) :
    ∃ u, Port p u ∧ pack u = a := by
  obtain ⟨i,j,_,u,v,neq⟩ := (h.ports a).mp ha
  exact ⟨(p i).2,⟨i,j,neq,rfl,pack_injective (v.trans u.symm)⟩,u⟩

theorem Near.symm {u v} (h : Near u v) : Near v u := by
  obtain ⟨ne,x,hx,hy⟩ := h
  exact ⟨ne.symm,x,hy,hx⟩


end Wedge
namespace Wedge

def jumps : List Bool → Nat
  | [] => 0
  | x :: xs => changes x xs

theorem skipRun (b : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate n b ++ xs) = changes b xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,changes,ih]

theorem stepRun (b t : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate (n+1) t ++ xs) =
    (if b = t then 0 else 1) + changes t xs := by
  rw [List.replicate_succ,List.cons_append,changes,skipRun]

theorem lastRun (b t : Bool) (n : Nat) :
    changes b (List.replicate (n+1) t) = (if b = t then 0 else 1) := by
  simpa only [List.append_nil,changes,Nat.add_zero] using stepRun b t n []

theorem jumpsRun (b : Bool) (n : Nat) (xs : List Bool) :
    jumps (List.replicate (n+1) b ++ xs) = changes b xs := by
  rw [List.replicate_succ,List.cons_append,jumps,skipRun]


end Wedge
namespace Wedge

def Carries (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) :=
  ∃ i j, s i ≠ s j ∧ q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)

theorem Carries.port {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {k n : Nat}
    {w d : List Nat} (h : Carries s q n) (lt : n < 64)
    (sh : Sheet (fun i => (s i,q i)) k w d) : n ∈ d := by
  obtain ⟨i,j,ne,u,v⟩ := h
  have tab : ∀ x : Fin 64, pack (fun h : Fin 6 => x.val.testBit h.val) = x.val := by decide
  have eq := tab ⟨n,lt⟩
  have a : pack (q i) = n := (congrArg pack u).trans eq
  have b : pack (q j) = n := (congrArg pack v).trans eq
  apply (sh.ports n).mpr
  rcases (sh.good.2 i j).mp (Or.inr ⟨ne,u.trans v.symm⟩) with e|e
  · exact ⟨i,j,e,a,b,ne⟩
  · exact ⟨j,i,e,b,a,Ne.symm ne⟩

set_option maxHeartbeats 3000000 in
theorem narrowed (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : jumps (List.ofFn s) ≤ 6)
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (n : Nat) (hn : n ∈ [3,15,23,29,63]) (pn : Carries s q n) : False := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have facts : n < 64 ∧ odd6 n = false ∧ 18 ≤ cube.countP (near [0,12,48,n]) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl <;> decide
  have sub : [0,12,48,n] ⊆ d := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact p0.port (by decide) h
    · exact p12.port (by decide) h
    · exact p48.port (by decide) h
    · exact pn.port facts.1 h
  have u := h.cut [0,12,48,n] sub false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · exact facts.2.1)
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def Triangle (p : Path) : Prop :=
  ∃ u v z, Port p u ∧ Port p v ∧ Port p z ∧ Near u v ∧ Near u z ∧ Near v z

def square : List Nat := [0,12,48,60]

def outer : List Nat := [7,11,19,31,35,47,55,59,21,22,25,26,37,38,41,42]

theorem separate (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (x y : (Fin 6 → Bool))
    (px : ∃ i j, s i ≠ s j ∧ q i=x ∧ q j=x)
    (py : ∃ i j, s i ≠ s j ∧ q i=y ∧ q j=y) : ¬ (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) := by
  intro e
  have both (z : (Fin 6 → Bool)) (h : ∃ i j, s i ≠ s j ∧ q i=z ∧ q j=z) (b : Bool) :
      ∃ i, s i=b ∧ q i=z := by
    obtain ⟨i,j,ne,a,c⟩ := h
    by_cases eq : s i=b
    · exact ⟨i,eq,a⟩
    exact ⟨j,by cases g : s i <;> cases f : s j <;> cases b <;> simp_all,c⟩
  obtain ⟨i,si,ix⟩ := both x px false
  obtain ⟨j,sj,jx⟩ := both x px true
  obtain ⟨l,sl,ly⟩ := both y py false
  obtain ⟨m,sm,my⟩ := both y py true
  have ij := (rel i j).mp (.inr ⟨by simp [si,sj],ix.trans jx.symm⟩)
  have lm := (rel l m).mp (.inr ⟨by simp [sl,sm],ly.trans my.symm⟩)
  have il := (rel i l).mp (.inl ⟨si.trans sl.symm,by rwa [ix,ly]⟩)
  have jm := (rel j m).mp (.inl ⟨sj.trans sm.symm,by rwa [jx,my]⟩)
  have im : i ≠ m := by rintro rfl; simp [si] at sm
  have jl : j ≠ l := by rintro rfl; simp [sj] at sl
  omega

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.noThird (h : Sheet p k w d) (nt : ¬Triangle p)
    {a b x : Nat} (ha : a ∈ d) (hb : b ∈ d) (hx : x ∈ d)
    (ab : a ≠ b) (ax : x ≠ a) (bx : x ≠ b)
    (pos : 0 < overlap a b) : overlap a x = 0 ∨ overlap b x = 0 := by
  obtain ⟨u,pu,hu⟩ := h.port a ha
  obtain ⟨v,pv,hv⟩ := h.port b hb
  obtain ⟨z,pz,hz⟩ := h.port x hx
  apply Classical.byContradiction; intro no
  exact nt ⟨u,v,z,pu,pv,pz,liftNear _ _ _ _ hu hv ab pos,
    liftNear _ _ _ _ hu hz ax.symm (by omega),liftNear _ _ _ _ hv hz bx.symm (by omega)⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem squareData : ∀ t : Fin 64, t.val ∉ square → near square t.val = false →
    (overlap 0 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 0 t.val = 0 ∨ overlap 48 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 48 t.val = 0) →
    t.val ∈ outer ∨ (odd6 t.val = false ∧ 20 ≤ cube.countP (near [0,12,48,60,t.val])) := by decide

set_option maxHeartbeats 2000000 in
theorem Sheet.squareOuter (h : Sheet p k w d) (hi : k ≤ 6) (nt : ¬Triangle p)
    (sub : square ⊆ d) (x : Nat) (hx : x ∈ d) (nx : x ∉ square) : x ∈ outer := by
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have notAdj : near square x = false := by
    apply Classical.byContradiction; intro bad
    obtain ⟨a,ha,adj⟩ := List.any_eq_true.mp (show near square x = true from by cases t : near square x <;> simp [t] at bad ⊢)
    obtain ⟨u,pu,hu⟩ := h.port a (sub ha)
    exact separate (fun i => (p i).1) (fun i => (p i).2) h.good.2 u z pu pz
      ((adj_pack _ _).mp (by rw [hu,hz]; exact adj))
  have noThird (a b : Nat) (as : a ∈ square) (bs : b ∈ square)
      (ne : a ≠ b) (pos : 0 < overlap a b) :=
    h.noThird nt (sub as) (sub bs) hx ne (fun e => nx (e.symm ▸ as))
      (fun e => nx (e.symm ▸ bs)) pos
  rcases squareData ⟨x,lt⟩ nx notAdj
    (noThird 0 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 0 48 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 48 (by decide) (by decide) (by decide) (by decide)) with fine|⟨mono,large⟩
  · exact fine
  have subs : [0,12,48,60,x] ⊆ d := by
    intro y hy
    by_cases e : y = x
    · exact e.symm ▸ hx
    · exact sub (by simpa [square,e] using hy)
  have u := h.cut [0,12,48,60,x] subs false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · exact mono)
  change 20 ≤ cube.countP (near [0,12,48,60,x]) at large
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def fringe (x : Nat) : Bool := [1,2,13,14,49,50,61,62].contains x
def common (x : Nat) : Bool := [4,8,16,32,28,44,52,56].contains x
def farOdd (x : Nat) : Bool := outer.contains x
def wt (f : Nat → Bool) (x : Nat) := if f x then 1 else 0

set_option maxHeartbeats 5000000 in
theorem squareCounts (l : List Nat) (bd : ∀ x ∈ l, x < 64) :
    l.countP fringe + l.countP common + l.countP farOdd = l.countP odd6 ∧
    l.countP fringe + 2*l.countP common =
      l.countP (adjacent 0) + l.countP (adjacent 12) +
      l.countP (adjacent 48) + l.countP (adjacent 60) := by
  have tab : ∀ x : Fin 64,
      wt fringe x.val + wt common x.val + wt farOdd x.val = wt odd6 x.val ∧
      wt fringe x.val + 2*wt common x.val =
        wt (adjacent 0) x.val + wt (adjacent 12) x.val +
        wt (adjacent 48) x.val + wt (adjacent 60) x.val := by decide
  induction l with
  | nil => decide
  | cons x xs ih =>
    have a := ih (by intro y hy; exact bd y (by simp [hy]))
    -- Identify the bounded entry with the head of this list.
    have t := tab ⟨x,bd x (by simp)⟩
    dsimp only at t
    have row (f : Nat → Bool) : (x :: xs).countP f = xs.countP f + wt f x := by
      cases h : f x <;> simp [wt,h]
    simp only [row]
    omega

set_option maxHeartbeats 2000000 in
theorem Sheet.saturation (h : Sheet p k w d) (hi : k ≤ 6) (sub : square ⊆ d) :
    6 ≤ w.countP fringe ∧ w.countP common ≤ 1 ∧ 15 ≤ w.countP farOdd ∧
    (24 ≤ w.countP odd6 → w.countP fringe = 8 ∧ w.countP common = 0 ∧ w.countP farOdd = 16) := by
  have o := h.split odd6
  have c := (h.capacity.2 true).2
  rw [show shade true = odd6 by funext x; simp [shade]] at c
  rw [show cube.countP odd6 = 32 by decide] at o
  unfold cap at c
  have outerSize := h.split farOdd
  rw [show cube.countP farOdd = 16 by decide] at outerSize
  have sums := squareCounts w h.bound
  have a := h.degree 0 (sub (by decide))
  have b := h.degree 12 (sub (by decide))
  have c12 := h.degree 48 (sub (by decide))
  have d12 := h.degree 60 (sub (by decide))
  omega

theorem flipInj (a b c : Bool) : (a != b) = (a != c) ↔ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem isometry (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i) = i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    (∀ x y, f x = f y ↔ x=y) ∧ (∀ x y, edge (f x) (f y) ↔ edge x y) := by
  intro edge f
  have bit (x y : (Fin 6 → Bool)) (i : Fin 6) : f x i = f y i ↔ x (r i) = y (r i) := flipInj _ _ _
  constructor
  · intro x y
    refine ⟨fun e => ?_,congrArg f⟩
    funext j
    simpa only [forth] using (bit x y (t j)).mp (congrFun e _)
  intro x y
  constructor
  · rintro ⟨i,d,e⟩
    refine ⟨r i,fun same => d ((bit x y i).mpr same),fun j ji => ?_⟩
    have ne : t j ≠ i := fun eq => ji ((forth j).symm.trans (congrArg r eq))
    simpa only [forth] using (bit x y _).mp (e (t j) ne)
  · rintro ⟨i,d,e⟩
    refine ⟨t i,?_, fun j ji => (bit x y _).mpr (e _ ?_)⟩
    · intro same
      apply d
      simpa only [forth] using (bit x y _).mp same
    exact fun eq => ji ((back j).symm.trans (congrArg t eq))

theorem transport (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (inj : ∀ i j, s i=s j → q i=q j → i=j)
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i)=i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    let p := fun i => f (q i)
    let port := fun (z : Fin 52 → (Fin 6 → Bool)) (x : (Fin 6 → Bool)) => ∃ i j, s i ≠ s j ∧ z i=x ∧ z j=x
    let near := fun x y : (Fin 6 → Bool) => x ≠ y ∧ ∃ z, edge x z ∧ edge y z
    let triangle := fun z => ∃ x y w, port z x ∧ port z y ∧ port z w ∧
      near x y ∧ near x w ∧ near y w
    (∀ i j, s i=s j → p i=p j → i=j) ∧
    (∀ i j, ((s i=s j ∧ edge (p i) (p j)) ∨ (s i ≠ s j ∧ p i=p j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    (∀ x, port q x → port p (f x)) ∧ (¬triangle q → ¬triangle p) := by
  intro edge f p port near tri
  obtain ⟨iso,adj⟩ := isometry u r t back forth
  have eq (x y) : f x=f y ↔ x=y := iso _ _
  have ed (x y) : edge (f x) (f y) ↔ edge x y := adj _ _
  refine ⟨fun i j z e => inj i j z ((eq _ _).mp e),?_,?_,?_⟩
  · intro i j
    unfold p
    rw [eq,ed]
    exact rel i j
  · rintro x ⟨i,j,d,e,g⟩
    exact ⟨i,j,d,congrArg f e,congrArg f g⟩
  · intro nt h
    have surj (x : (Fin 6 → Bool)) : ∃ y, f y=x := by
      refine ⟨fun i => u i != x (t i),?_⟩
      funext j
      simp only [f,back]
      cases u (r j) <;> cases x j <;> rfl
    have lift (x) (hp : port p (f x)) : port q x := by
      obtain ⟨i,j,d,e,g⟩ := hp
      exact ⟨i,j,d,(eq _ _).mp e,(eq _ _).mp g⟩
    have liftEdge (x y) (h : near (f x) (f y)) : near x y := by
      obtain ⟨ne,z,a,b⟩ := h
      obtain ⟨z,rfl⟩ := surj z
      exact ⟨fun e => ne (congrArg f e),z,(ed _ _).mp a,(ed _ _).mp b⟩
    obtain ⟨a,b,c,x,y,z,h1,h2,h3⟩ := h
    obtain ⟨a,rfl⟩ := surj a
    obtain ⟨b,rfl⟩ := surj b
    obtain ⟨c,rfl⟩ := surj c
    exact nt ⟨a,b,c,lift _ x,lift _ y,lift _ z,liftEdge _ _ h1,liftEdge _ _ h2,liftEdge _ _ h3⟩

-- The stabilizer of the four even ports has two types of extra port.
-- A translation by a corner and a swap of coordinate pairs, or of the
-- first two coordinates, suffice to send these types to 31 and 21.
def bits (n : Nat) : Word 6 := fun i => n.testBit i.val
def pairSwap (x : Nat) := [7,11,55,59].contains x
def lowSwap (x : Nat) := [22,26,38,42].contains x
def destination (x : Nat) := if [7,11,19,31,35,47,55,59].contains x then 31 else 21
def trans (x : Nat) := x ^^^ (if pairSwap x then 55 else if lowSwap x then 22 else destination x)
def perm (x : Nat) (i : Fin 6) : Fin 6 :=
  if pairSwap x then ([0,1,4,5,2,3] : List (Fin 6))[i.val]'(by simp)
  else if lowSwap x then ([1,0,2,3,4,5] : List (Fin 6))[i.val]'(by simp)
  else i
def action (x : Nat) (z : Word 6) := fun i => bits (trans x) (perm x i) != z (perm x i)
def pre (x y : Nat) := trans x ^^^ (if pairSwap x then if y=12 then 48 else if y=48 then 12 else y else y)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem data : ∀ x : Fin 64, x.val ∈ outer →
    let n := x.val
    (∀ i, perm n (perm n i) = i) ∧
    (∀ y ∈ square, pre n y ∈ square ∧ ∀ i, action n (bits (pre n y)) i = bits y i) ∧
    destination n ∈ [21,31] ∧ (∀ i, action n (bits n) i = bits (destination n) i) := by decide

def Normal (s : Fin 52 → Bool) :=
  ∃ (q : Fin 52 → Word 6) (y : Nat),
      Good (fun i => (s i,q i)) ∧ ¬Triangle (fun i => (s i,q i)) ∧
      (∀ a ∈ square, Carries s q a) ∧ y ∈ [21,31] ∧ Carries s q y

set_option maxHeartbeats 4000000 in
theorem normalized (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : 5 ≤ jumps (List.ofFn s) ∧ jumps (List.ofFn s) ≤ 6)
    (nt : ¬Triangle (fun i => (s i,q i)))
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (p60 : Carries s q 60) : Normal s := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have all : ∀ a ∈ square, Carries s q a := by
    intro a ha
    simp only [square,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  have sub : square ⊆ d := by
    intro a ha
    exact (all a ha).port (by simp [square] at ha; omega) h
  obtain ⟨x,hx,out⟩ : ∃ x ∈ d, x ∉ square := by
    apply Classical.byContradiction
    intro no
    have small := h.distinct.length_le_of_subset (show d ⊆ square by
      intro a ha
      apply Classical.byContradiction; intro e; exact no ⟨a,ha,e⟩)
    rw [h.size,show square.length = 4 by rfl] at small
    omega
  have xx := h.squareOuter count.2 nt sub x hx out
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have ez : z = bits x := by
    funext i
    exact (pack_bit z i).symm.trans (congrArg (fun a : Nat => a.testBit i.val) hz)
  have px : Carries s q x := by rwa [ez] at pz
  obtain ⟨invol,kept,dest,toDest⟩ := data ⟨x,lt⟩ xx
  obtain ⟨inj',adj',lift,nt'⟩ := transport s q inj adj (bits (trans x)) (perm x) (perm x) invol invol
  let q' := fun i => action x (q i)
  have take (a b : Nat) (pa : Carries s q a) (toB : ∀ i, action x (bits a) i = bits b i) :
      Carries s q' b := by
    have pb := lift (bits a) pa
    change Port (fun i => (s i,q' i)) (action x (bits a)) at pb
    rw [funext toB] at pb
    exact pb
  refine ⟨q',destination x,⟨fun i j e => inj' i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj'⟩,
      nt' nt,?_,dest,take _ _ px toDest⟩
  intro y hy
  exact take _ _ (all _ (kept y hy).1) (kept y hy).2

end Wedge

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1
theorem exclude5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1
theorem exclude6 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square6 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃


namespace Higher
open Wedge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def crossings (p : Path) := changes (p 0).1 (tailSides p 0 51 rfl)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sheetOf {p : Path} (g : Good p) : ∃ w d, Sheet p (crossings p) w d := projection p g
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := Wedge.close g eq
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Banned (k : Nat) (s : List Nat) := ∀ p : Path, Good p → crossings p = k →
    (∀ x ∈ s, Double p x) → False
variable {k : Nat} {p : Path} {w d : List Nat}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem independent (g : Good p) {x y} (a : Double p x) (b : Double p y) :
    adjacent x y = false := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := a
  obtain ⟨u,v,uv,cu,cv,dif⟩ := b
  by_cases e : x=y
  · rw [e,adjacent,Nat.xor_self]; rfl
  have dis : j.val < u.val ∨ v.val < i.val := by
    have a : i ≠ u := fun q => e (ci.symm.trans (q.symm ▸ cu))
    have b : i ≠ v := fun q => e (ci.symm.trans (q.symm ▸ cv))
    have c : j ≠ u := fun q => e (cj.symm.trans (q.symm ▸ cu))
    omega
  apply Bool.eq_false_iff.mpr
  intro ad
  have edge (a b : Fin 52) (ca : col p a=x) (cb : col p b=y) (s : (p a).1=(p b).1) :
      a.val+1=b.val ∨ b.val+1=a.val := by
    rw [←ca,←cb] at ad
    exact (g.2 a b).mp (.inl ⟨s,(adj_pack _ _).mp ad⟩)
  rcases dis with h|h
  · by_cases s : (p i).1=(p u).1
    · have := edge i u ci cu s; omega
    have := edge i v ci cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega
  · by_cases s : (p j).1=(p u).1
    · have := edge j u cj cu s; omega
    have := edge j v cj cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Compatible (k : Nat) (d : List Nat) :=
  d.length = k ∧ d.Nodup ∧ (∀ x ∈ d, x < 64) ∧ (∀ x ∈ d, ∀ y ∈ d, adjacent x y = false) ∧
  ∀ s ⊆ d, ∀ b, (∀ y ∈ s, odd6 y = b) → cube.countP (near s) ≤ 2*s.length + cap k

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem compatible (h : Sheet p k w d) : Compatible k d := by
  refine ⟨h.size,h.distinct,?_,?_,h.cut⟩
  · intro x hx
    obtain ⟨i,j,_,rfl,_⟩ := (h.ports x).mp hx
    exact pack_lt _
  intro x hx y hy
  exact independent h.good ((h.ports x).mp hx) ((h.ports y).mp hy)


end Higher

-- Tight
namespace Higher
open Wedge
open Wedge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from Wedge.pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Higher

-- Slack
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Higher.Slack

-- RootBounds
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Higher.Slack

-- OneLoss
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Higher.Slack

-- Glued
namespace Higher.Glued
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Higher.Glued

-- Phase
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Higher.Glued

-- Residue
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {x y z m i j : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem chooseC (h : Labels f idx p m) (hm : Nat.lt 0 m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : Nat.lt i m) (hj : Nat.lt j m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : Nat.lt i m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Higher.Glued

-- Extend
namespace Higher.Glued
open Wedge
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def ind (n x i : Nat) := n + 128*i + x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Higher.Glued

-- SixEnds
namespace Higher
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sideIff (p : Path) : crossings p % 2 = 1 ↔ (p 0).1 ≠ (p 51).1 := by
  have aux (n : Nat) (a : Nat) (h : a+n=51) :
      changes ((p ⟨a,by omega⟩).1) (List.ofFn fun j : Fin n => (p ⟨a+j.val+1,by omega⟩).1) % 2 = 1 ↔
      (p ⟨a,by omega⟩).1 ≠ (p 51).1 := by
    induction n generalizing a with
    | zero =>
      have e : (⟨a,by omega⟩ : Fin 52) = 51 := Fin.ext (by simp; omega)
      simp [e,changes]
    | succ n ih =>
      have t := ih (a+1) (by omega)
      rw [List.ofFn_succ,changes]
      have eq : (List.ofFn fun j : Fin n => (p ⟨a+j.succ.val+1,by omega⟩).1) =
          (List.ofFn fun j : Fin n => (p ⟨a+1+j.val+1,by omega⟩).1) := by
        apply congrArg List.ofFn
        funext j
        exact congrArg (fun x => (p x).1) (Fin.ext (by simp; omega))
      rw [eq]
      simp only [Fin.val_zero,Nat.add_zero]
      have step (x y z : Bool) (l : List Bool) (r : changes y l % 2 = 1 ↔ y ≠ z) :
          ((if x=y then 0 else 1) + changes y l) % 2 = 1 ↔ x ≠ z := by
        cases x <;> cases y <;> cases z <;> simp at r ⊢ <;> omega
      exact step _ _ _ _ t
  exact aux 51 0 rfl

variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sixEnds (h : Sheet p 6 w d) (c : crossings p = 6) :
    Glued.layer p 51 = 0 ∧ bit (col p 0) + bit (col p 51) = 1 ∧
    ∀ b, (emptyCols w).countP (shade b) = 9 := by
  have e : (p 51).1 = (p 0).1 := by
    apply Eq.symm
    exact Classical.byContradiction (fun ne => by have := (sideIff p).mpr ne;omega)
  refine ⟨if_pos e,?_,fun b => Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1⟩
  have b := h.balance
  have a := h.area
  have f (x) : bit x ≤ 1 := by unfold bit;split <;>decide
  have := f (col p 0)
  have := f (col p 51)
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def isSixEnd (p : Path) (x : Nat) := x = col p 0 ∨ x = col p 51
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem singleByColor (h : Sheet p 6 w d) (c : crossings p = 6)
    {x y : Nat} (a : isSixEnd p x) (b : isSixEnd p y) (same : odd6 x = odd6 y) : x = y := by
  have z := (sixEnds h c).2.1
  have ne : odd6 (col p 0) ≠ odd6 (col p 51) := by
    intro e
    unfold bit at z
    rw [e] at z
    split at z <;> omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | rfl | exact False.elim (ne same) | exact False.elim (ne same.symm)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem twoHoles (h : Sheet p 6 w d) (sub : [0,12,48] ⊆ d) :
    ∀ x ∈ Slack.side true, ∀ y ∈ Slack.side true, x ≠ y →
    Slack.regular [0,12,48] w x ∨ Slack.regular [0,12,48] w y := by
  intro x hx y hy ne
  exact Slack.pairCut h (.inr rfl) sub x y hx hy ne

end Higher

-- SixPorts
namespace Higher
open Wedge
open Wedge
variable {p : Path} {w d r : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def sixChoices (r : List Nat) := cube.filter fun x =>
  !r.contains x && r.all fun y => !adjacent x y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem exactExtras (h : Sheet p 6 w d) (sub : r ⊆ d) (nd : r.Nodup) (size : r.length=4) :
    ∃ x ∈ sixChoices r, ∃ y ∈ sixChoices r, x ≠ y ∧ d.Perm (x::y::r) := by
  have c := compatible h
  have extra (s : List Nat) (l : s.length < 6) : ∃ x ∈ d, x ∉ s := by
    apply Classical.byContradiction;intro no
    have sub' : d ⊆ s := fun x hx => Classical.byContradiction fun n => no ⟨x,hx,n⟩
    have := List.Nodup.length_le_of_subset h.distinct sub'
    have := h.size; omega
  have ok (x : Nat) (a : x ∈ d) (b : x ∉ r) : x ∈ sixChoices r := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (c.2.2.1 _ a),?_⟩
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
    refine ⟨by simp [b],fun y hy => ?_⟩
    simp [c.2.2.2.1 x a y (sub hy)]
  obtain ⟨y,hy,ny⟩ := extra r (by omega)
  obtain ⟨x,hx,nx⟩ := extra (y::r) (by simp [size])
  rw [List.mem_cons,not_or] at nx
  refine ⟨x,ok x hx nx.2,y,ok y hy ny,nx.1,?_⟩
  have distinct : (x::y::r).Nodup := by simp [nx.1,nx.2,ny,nd]
  have s : x::y::r ⊆ d := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|m
    · exact hx
    rcases List.mem_cons.mp m with rfl|k
    · exact hy
    exact sub k
  have back : d ⊆ x::y::r := by
    intro z hz
    apply Classical.byContradiction;intro bad
    have n : (z::x::y::r).Nodup := List.nodup_cons.mpr ⟨bad,distinct⟩
    have s' : z::x::y::r ⊆ d := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|m
      · exact hz
      exact s m
    have := List.Nodup.length_le_of_subset n s'
    simp [size,h.size] at this
  exact (List.perm_ext_iff_of_nodup h.distinct distinct).mpr (fun _ => ⟨fun a => back a,fun a => s a⟩)

end Higher

-- SixCap
namespace Higher.Six
open Wedge
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def track (b : Bool) := Slack.side b
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def missing (w : List Nat) (b : Bool) (n : Nat) :=
  (((track b).take n).filter fun x => !w.contains x).length
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def H (x : Nat) := 257+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def T (b : Bool) (x j : Nat) := 320+330*b.toNat+10*x+j
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem trackLen (b : Bool) : (track b).length=32 := by cases b <;> decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem finished (h : Sheet p 6 w d) (b : Bool) : missing w b 32 = 9 := by
  have e : ((track b).filter fun x => !w.contains x).length = (emptyCols w).countP (shade b) := by
    simp only [track,Slack.side,emptyCols,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm]
  unfold missing
  rw [List.take_of_length_le (by rw [trackLen] <;> exact Nat.le_refl _),e]
  exact Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def next (b : Bool) (i x : Nat) := i<32 ∧ (track b)[i]? = some x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (b i x) : Decidable (next b i x) := by unfold next;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem step (w : List Nat) {b i x} (a : next b i x) :
    missing w b (i+1) = missing w b i + if x ∈ w then 0 else 1 := by
  have l : i < (track b).length := by rw [trackLen]; exact a.1
  have e : (track b)[i]=x := by simpa [List.getElem?_eq_getElem l] using a.2
  unfold missing
  rw [List.take_succ_eq_append_getElem l,e,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (H x) = true ↔ x ∉ w)
  count : ∀ b x j, x≤32 → 1≤j → j≤10 → (f (T b x j) = true ↔ j ≤ missing w b x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def aux (w : List Nat) (f : Assignment) (n : Nat) :=
  if n ≤ 256 then f n else if n ≤ 320 then !(w.contains (n-257))
  else decide ((n-321)%10+1 ≤ missing w (decide (650 < n)) ((n-321)%330/10))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem auxCounts (w : List Nat) (f : Assignment) : Counts (aux w f) w := by
  constructor
  · intro x hx
    rw [aux,if_neg (by unfold H;omega),if_pos (by unfold H;omega)]
    simp [H]
  intro b x j hx l u
  unfold aux T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true]
  · rw [decide_eq_false (by omega),show (320+330*0+10*x+j-321)%330/10=x by omega,
        show (320+330*0+10*x+j-321)%10+1=j by omega]
  · rw [decide_eq_true (by omega),show (320+330*1+10*x+j-321)%330/10=x by omega,
        show (320+330*1+10*x+j-321)%10+1=j by omega]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem capC (h : Sheet p 6 w d) (c : Counts f w) (b : Bool) :
    Glued.Valid f (neg (T b 32 10)) := by
  apply negOk
  rw [ne_eq,c.count _ _ _ (by decide) (by decide) (by decide),finished h b]
  decide

end Higher.Six

-- SixClauses
namespace Higher.Six
open Wedge
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment} {b : Bool} {x i j : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem nextBound (a : next b i x) : x<64 := by
  have mem := List.mem_of_getElem? a.2
  exact List.mem_range.mp (List.mem_filter.mp mem).1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem stay (h : Counts f w) (ok : i<32 ∧ 1≤j ∧ j≤10) :
    Glued.Valid f (neg (T b i j) ||| pos (T b (i+1) j)) := by
  by_cases a : f (T b i j)
  · obtain ⟨l,u,v⟩ := ok
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) u v] at a
    rw [h.count _ _ _ (by omega) u v]
    have l' : i < (track b).length := by rw [trackLen];exact l
    have t : next b i ((track b)[i]) := ⟨l,List.getElem?_eq_getElem l'⟩
    rw [step _ t]; omega
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem first (h : Counts f w) (a : next b i x) :
    Glued.Valid f (neg (H x) ||| pos (T b (i+1) 1)) := by
  by_cases e : f (H x)
  · have := a.1
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) (by decide) (by decide),step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
    omega
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inc (h : Counts f w) (a : next b i x) (l : 2≤j) (u : j≤10) :
    Glued.Valid f (neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))) := by
  by_cases e : f (H x)
  · apply right
    have := a.1
    by_cases q : f (T b i (j-1))
    · apply right;apply posOk
      rw [h.count _ _ _ (by omega) (by omega) (by omega)] at q
      rw [h.count _ _ _ (by omega) (by omega) u,step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
      omega
    exact left (negOk q)
  exact left (negOk e)

end Higher.Six

-- SixAssignment
namespace Higher.Six
open Wedge
open Wedge Glued
open scoped Classical
variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def E (x : Nat) := 129+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def D (x : Nat) := 193+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def early (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n≤128 then assign p n else if n≤192 then decide (isSixEnd p (n-129)) else decide (n-193 ∈ d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def mid (p : Path) (d w : List Nat) (n : Nat) : Bool :=
  if n ≤ 980 then aux w (early p d) n else phase p (n-980)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def model (p : Path) (d w : List Nat) := extend p (mid p d w) 1108
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem small {u} (b : u≤980) :
    model p d w u = aux w (early p d) u := by
  unfold model extend
  rw [if_pos (by omega),mid,if_pos b]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem counters : Counts (model p d w) w := by
  constructor
  · intro x hx
    rw [small (by unfold H;omega)]
    exact (auxCounts _ _).empty _ hx
  intro b i j hi hj l
  have ub : T b i j ≤ 980 := by
    unfold T; cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  rw [small ub]
  exact (auxCounts _ _).count _ _ _ hi hj l
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem occ (x : Nat) (b : inside x) : model p d w x = assign p x := by
  unfold inside at b
  rw [small (by omega),aux,if_pos (by omega),early,if_pos b.2]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem labels : Labels (model p d w) (ind 1108) p 3 ∧ Labels (model p d w) (ind 1492) p 5 := by
  have a (x) (b : inside x) : mid p d w x = assign p x := by
    unfold inside at b
    rw [mid,if_pos (by omega),aux,if_pos (by omega),early,if_pos b.2]
  exact (extendLabels (n:=1108) (by decide) a).2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endE {x} (b : x<64) : model p d w (E x) = true ↔ isSixEnd p x := by
  unfold E
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_pos (by omega),decide_eq_true_eq]
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem portD {x} (b : x<64) : model p d w (D x) = true ↔ x ∈ d := by
  unfold D
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endC (h : Sheet p 6 w d) (c : crossings p = 6) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y) :
    Glued.Valid (model p d w) (neg (E x) ||| neg (E y)) := by
  by_cases a : model p d w (E x)
  · exact right (negOk (fun b => ok.2.2.2 (singleByColor h c ((endE ok.1).mp a)
      ((endE ok.2.1).mp b) ok.2.2.1)))
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem extraC (h : Sheet p 6 w d) {r} (s : r ⊆ d) (n : r.Nodup) (l : r.length=4)
    (a : Nat) (xs : List Nat) (ok : ∀ x ∈ sixChoices r, x≠a → x ∈ xs) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,hx,y,hy,ne,m⟩ := exactExtras h s n l
  have use (v : Nat) (z : v ∈ sixChoices r) (e : v ≠ a) (v0 : v ∈ x::y::r) :
      Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) :=
    anyOk (g:=fun x => pos (D x)) (ok v z e)
      (posOk ((portD (List.mem_range.mp (List.mem_filter.mp z).1)).mpr (m.mem_iff.mpr v0)))
  by_cases b : x = a
  · exact use y hy (by omega) (by simp)
  exact use x hx b (by simp)

end Higher.Six

-- SixGraph
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Good p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem lower (h : Sheet p 6 w d) (c : crossings p = 6) (x ns) (ok : six x ns) (a : assign p x) :
    (sheet x = 0 ∧ isSixEnd p (project x)) ∨ ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    exact .inl ⟨by simp [layer],Or.inl rfl⟩
  by_cases r : i=51
  · subst i
    exact .inl ⟨(sixEnds h c).1,Or.inr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h.good e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


open Higher.Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem upperC (h : Sheet p 6 w d) (x ns) (ok : triple x ns) :
    Valid (model p d w) (neg x ||| lits neg ns) := by
  by_cases a : model p d w x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [occ _ ok.1] at a
    apply upper h.good x ns ok a
    intro y hy
    rw [←occ (d:=d) (w:=w) _ (ok.2.2.2 y hy).1]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem lowerC (h : Sheet p 6 w d) (c : crossings p = 6) (x ns) (ok : six x ns) :
    Valid (model p d w) ((neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)) := by
  by_cases a : model p d w x
  · rw [occ _ ok.1] at a
    rcases lower h c x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [if_pos e]
      exact posOk ((endE (by unfold project;omega)).mpr z)
    · apply left;apply right;apply anyOk (g:=pos) hy;apply posOk
      rw [occ _ (ok.2.2.2 y hy).1]
      exact r
  exact left (left (negOk a))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem gluedC (h : Sheet p 6 w d) (xs) (ok : cycleOK xs) :
    Valid (model p d w) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest h.good xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←occ (d:=d) (w:=w) x ⟨b.1,b.2.1⟩]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Higher.Glued

-- SixLink
namespace Higher.Glued
open Wedge
open Wedge Higher.Six
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem occSlot (x s : Nat) (b : x<64) (u : s<2) :
    model p d w (slot x s) = true ↔ Seen p x s := by
  rw [occ _ (by unfold inside slot;omega),cell b u]
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pinC (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (model p d w) (pos (slot x s)) := by
  have b := (compatible h).2.2.1 x a
  apply posOk
  rw [occSlot _ _ b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (model p d w) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : model p d w (D x)
  · exact right (pinC h x s ((portD ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def notD (x : Nat) := neg (slot x 0) ||| neg (slot x 1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem absentC (x : Nat) (b : x<64) (no : x ∉ d) : Valid (model p d w) (notD x) := by
  unfold notD
  by_cases a : model p d w (slot x 0)
  · apply right;apply negOk;intro u
    rw [occSlot _ _ b (by decide)] at a
    rw [occSlot _ _ b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w'⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.ports x).mpr
    rcases Higher.close h.good (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem noThree {r} (sub : r ⊆ d) (nd : r.Nodup) (len : r.length=4)
    (x y z : Nat) (ok : x<64 ∧ y<64 ∧ z<64 ∧ x ∉ r ∧ y ∉ r ∧ z ∉ r ∧ x<y ∧ y<z) :
    Valid (model p d w) (notD x ||| (notD y ||| notD z)) := by
  obtain ⟨a,b,c,u,v,k,l,t⟩ := ok
  obtain ⟨i,_,j,_,ne,m⟩ := exactExtras h sub nd len
  by_cases hx : x ∈ d
  · apply right
    by_cases hy : y ∈ d
    · apply right; apply absentC h z c
      intro hz
      rw [m.mem_iff] at hx hy hz
      simp only [List.mem_cons,u,v,k,or_false] at hx hy hz
      rcases hx with ex|ex <;> rcases hy with ey|ey <;> rcases hz with ez|ez <;> omega
    exact left (absentC h _ b hy)
  exact left (absentC h _ a hx)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem presentC (x : Nat) (b : x<64) (a : x ∈ w) :
    Valid (model p d w) (pos (slot x 0) ||| pos (slot x 1)) := by
  obtain ⟨i,rfl⟩ := (h.seen x).mp a
  have := layer_lt p i
  by_cases e : layer p i = 0
  · exact left (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,e⟩))
  exact right (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,by omega⟩))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem holeC (x : Nat) (b : x<64) :
    Valid (model p d w) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)) := by
  by_cases a : x ∈ w
  · exact left (presentC h _ b a)
  exact right (posOk ((Six.counters.empty _ b).mpr a))

end Higher.Glued

-- SixPhase
namespace Higher.Glued
open Wedge
open Wedge
open Higher.Six
variable {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem phaseSix (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (model p d t0)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]) := by
  let f := model p d t0
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    exact occ v bv
  have ext (v : Nat) (bv : inside v) : f (980+v) = phase p v := by
    unfold inside at bv
    unfold f model extend
    rw [if_pos (by omega),mid,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=980+x) (by simp) (negOk h)
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+x) (by simp) (posOk h)
          · exact anyOk (x:=980+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Higher.Glued

-- SixPair
namespace Higher.Glued
open Wedge
open Wedge Higher.Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def trouble (x s : Nat) := x ∈ Slack.side true ∧ s<2 ∧ Slack.mult [0,12,48] x ≠ 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x s) : Decidable (trouble x s) := by unfold trouble;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def fixC (x s : Nat) :=
  if Slack.mult [0,12,48] x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem repair (x s : Nat) (e : trouble x s) (r : Slack.regular [0,12,48] w x) :
    Valid (model p d w) (fixC x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  unfold Slack.regular Slack.penalty at r
  unfold fixC
  split
  · rename_i z
    apply presentC h x b
    apply Classical.byContradiction;intro m
    simp [m,z] at r
  · rename_i z
    have v := e.2.2
    apply negOk;intro a
    obtain ⟨i,a,_⟩ := (occSlot _ _ b e.2.1).mp a
    have hx := (h.seen x).mpr ⟨i,a⟩
    simp [hx] at r
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pairC (sub : [0,12,48] ⊆ d) (x s y a : Nat)
    (ok : trouble x s ∧ trouble y a ∧ x ≠ y) :
    Valid (model p d w) (fixC x s ||| fixC y a) := by
  rcases twoHoles h sub x ok.1.1 y ok.2.1.1 ok.2.2 with r|r
  · exact left (repair h x s ok.1 r)
  exact right (repair h y a ok.2.1 r)

end Higher.Glued

-- Forty
namespace Higher.Forty
open Wedge
open Wedge Higher.Glued Higher.Six Higher.Slack
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def cost (s : List Nat) (x : Nat) := if mult s x = 0 then 1 else mult s x - 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def lit (s : List Nat) (x a : Nat) :=
  if mult s x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x a)
variable {p : Path} {w d : List Nat} (h : Sheet p 6 w d) {s : List Nat}
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pay (x a : Nat) (b : x ∈ side true) (u : a < 2)
    (fail : ¬ Glued.Valid (model p d w) (lit s x a)) :
    cost s x ≤ penalty s w x := by
  have xb : x<64 := List.mem_range.mp (List.mem_filter.mp b).1
  unfold cost penalty
  unfold lit at fail
  by_cases r : w.contains x = true
  · rw [if_pos r]
    split
    · rename_i m
      rw [if_pos m] at fail
      exact False.elim (fail (presentC h _ xb (List.contains_iff_mem.mp r)))
    · exact Nat.le_refl _
  · rw [if_neg r]
    split
    · exact Nat.le_refl _
    · rename_i m
      rw [if_neg m] at fail
      exfalso
      apply fail
      apply negOk
      intro t
      obtain ⟨i,e,_⟩ := (occSlot _ _ xb u).mp t
      exact r (List.contains_iff_mem.mpr ((h.seen x).mpr ⟨i,e⟩))
omit h in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tripleLoss (s w : List Nat) (x y z : Nat) (l : List Nat)
    (a : x ∈ l) (b : y ∈ l) (c : z ∈ l) (ab : x ≠ y) (ac : x ≠ z) (bc : y ≠ z) :
    penalty s w x + penalty s w y + penalty s w z ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at a
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp a with rfl|ax
    ·
      have := pair s w l y z ((List.mem_cons.mp b).resolve_left (Ne.symm ab))
        ((List.mem_cons.mp c).resolve_left (Ne.symm ac)) bc
      omega
    rcases List.mem_cons.mp b with rfl|byy
    · have := pair s w l x z ax ((List.mem_cons.mp c).resolve_left (Ne.symm bc)) ac
      omega
    rcases List.mem_cons.mp c with rfl|cz
    · have := pair s w l x y ax byy ab
      omega
    have := ih ax byy cz
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem budget (sub : s ⊆ d) {k : Nat} (e : pool s (side true) + k = 9 + 2*s.length) :
    ((side true).map (penalty s w)).sum ≤ k := by
  have t := cut h _ sub true
  unfold losses at t
  rw [sumLoss] at t
  change pool s (side true) + _ ≤ 9 + 2*s.length at t
  omega
variable {k : Nat} (lim : ((side true).map (penalty s w)).sum ≤ k)
include lim
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem one (x a : Nat) (ok : x ∈ side true ∧ a<2 ∧ k < cost s x) :
    Glued.Valid (model p d w) (lit s x a) := by
  apply Classical.byContradiction;intro n
  have := pay h x a ok.1 ok.2.1 n
  have := point s w _ x ok.1
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem two (x a y b : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ x≠y ∧ k < cost s x + cost s y) :
    Glued.Valid (model p d w) (lit s x a ||| lit s y b) := by
  rcases ok with ⟨X,A,Y,B,N,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right v))
  have := pair s w _ x y X Y N
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem three (x a y b z c : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ z ∈ side true ∧ c<2 ∧
      x≠y ∧ x≠z ∧ y≠z ∧ k < cost s x + cost s y + cost s z) :
    Glued.Valid (model p d w) (lit s x a ||| (lit s y b ||| lit s z c)) := by
  rcases ok with ⟨X,A,Y,B,Z,C,N,M,L,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right (left v)))
  have t := pay (s:=s) h z c Z C (fun v => n (right (right v)))
  have := tripleLoss s w x y z _ X Y Z N M L
  omega

end Higher.Forty

-- Family
namespace Higher.Family
open Wedge
open Wedge Glued Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
abbrev Pairs := List (Nat × Nat)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Done (r : List Nat) (ps : Pairs) := ∀ q ∈ ps, Banned 6 (r ++ [q.1,q.2])
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Fits (r : List Nat) (ps : Pairs) (d : List Nat) :=
  ∃ q ∈ ps, d.Perm (r ++ [q.1,q.2])
variable {r d w : List Nat} {ps : Pairs} {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pickC (fit : Fits r ps d) (xs : List Nat)
    (ok : ∀ q ∈ ps, ∃ x ∈ xs, x < 64 ∧ x ∈ [q.1,q.2]) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨q,hq,e⟩ := fit
  obtain ⟨x,m,b,v⟩ := ok q hq
  exact anyOk (g:=fun x => pos (D x)) m
    (posOk ((portD b).mpr (e.mem_iff.mpr (List.mem_append.mpr (.inr v)))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem edgeC (fit : Fits r ps d) (a : Nat) (xs : List Nat)
    (ok : a < 64 ∧ ∀ q ∈ ps, a ∈ r ++ [q.1,q.2] → ∃ x ∈ xs, x < 64 ∧ x ∈ [q.1,q.2]) :
    Glued.Valid (model p d w) (neg (D a) ||| lits (fun x => pos (D x)) xs) := by
  by_cases u : model p d w (D a)
  · obtain ⟨q,hq,e⟩ := fit
    obtain ⟨x,m,b,v⟩ := ok.2 q hq (e.mem_iff.mp ((portD ok.1).mp u))
    exact right (anyOk (g:=fun x => pos (D x)) m
      (posOk ((portD b).mpr (e.mem_iff.mpr (List.mem_append.mpr (.inr v))))))
  exact left (negOk u)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem gone (h : Sheet p 6 w d) (fit : Fits r ps d) (x : Nat)
    (ok : x<64 ∧ ∀ q ∈ ps, x ∉ r ++ [q.1,q.2]) :
    Glued.Valid (model p d w) (notD x) := by
  obtain ⟨q,hq,e⟩ := fit
  exact absentC h x ok.1 (fun m => ok.2 q hq (e.mem_iff.mp m))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem doneOf (nd : ∀ q ∈ ps, (r ++ [q.1,q.2]).Nodup) (len : r.length=4)
    (f : ∀ {p : Path} {d w}, Sheet p 6 w d → crossings p = 6 → r ⊆ d → Fits r ps d → False) :
    Done r ps := by
  intro q hq p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  have sub : r ++ [q.1,q.2] ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have z : d ⊆ r ++ [q.1,q.2] := by
    intro x hx
    apply Classical.byContradiction;intro bad
    have t := (List.nodup_cons.mpr ⟨bad,nd _ hq⟩).length_le_of_subset
      (show x :: (r ++ [q.1,q.2]) ⊆ d from fun y hy => by
        rcases List.mem_cons.mp hy with rfl | m
        · exact hx
        · exact sub m)
    simp [len,h.size] at t
  exact f h e (fun x hx => sub (List.mem_append.mpr (.inl hx)))
    ⟨q,hq,List.perm_ext_iff_of_nodup h.distinct (nd _ hq) |>.mpr (fun _ => ⟨fun m => z m,fun m => sub m⟩)⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem capacity {s t : List Nat} (sub : t ⊆ s) (b : Bool)
    (col : ∀ x ∈ t, odd6 x = b) (big : 2*t.length + 9 < cube.countP (Wedge.near t)) :
    Banned 6 s := by
  intro p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  exact Nat.not_lt.mpr (h.cut t (fun x hx => (h.ports x).mpr (dbl x (sub hx))) b col) big

end Higher.Family

namespace DonorSeed
open Wedge Higher Higher.Glued Higher.Six Higher.Forty Higher.Slack
inductive Rule where
  | pin (x s : Nat)
  | up (x : Nat) (ns : List Nat)
  | low (x : Nat) (ns : List Nat)
  | cycle (xs : List Nat)
  | endpt (x y : Nat)
  | dbl (x s : Nat)
  | absent (x : Nat)
  | extra (a : Nat) (xs : List Nat)
  | pair (x s y a : Nat)
  | nth (x y z : Nat)
  | hole (x : Nat)
  | stayc (b : Bool) (i j : Nat)
  | firstc (b : Bool) (i x : Nat)
  | incc (b : Bool) (i j x : Nat)
  | capc (b : Bool)
  | phasec (x y z : Nat) (sign : Bool)
  | choose3 (x : Nat)
  | choose5 (x : Nat)
  | adj3 (x y i j : Nat)
  | adj5 (x y i j : Nat)
  | diff3 (x y z i : Nat)
  | diff5 (x y z i : Nat)
def Rule.good (root : List Nat) : Rule → Prop
  | .pin x s => x ∈ root ∧ s < 2
  | .up x ns => triple x ns
  | .low x ns => six x ns
  | .cycle xs => cycleOK xs
  | .endpt x y => x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y
  | .dbl x s => x<64 ∧ s<2
  | .absent x => x<64 ∧ x ∉ root ∧ x ∉ sixChoices root
  | .extra a xs => ∀ x ∈ sixChoices root, x≠a → x ∈ xs
  | .pair x s y a => trouble x s ∧ trouble y a ∧ x≠y
  | .nth x y z => x<64 ∧ y<64 ∧ z<64 ∧ x ∉ root ∧ y ∉ root ∧ z ∉ root ∧ x<y ∧ y<z
  | .hole x => x<64
  | .stayc b i j => i<32 ∧ 1≤j ∧ j≤10
  | .firstc b i x => next b i x
  | .incc b i j x => next b i x ∧ 2≤j ∧ j≤10
  | .capc b => True
  | .phasec x y z sign => turn x y z
  | .choose3 x => inside x
  | .choose5 x => inside x
  | .adj3 x y i j => touches x y ∧ i<3 ∧ j<3 ∧ ¬consecutive 3 i j
  | .adj5 x y i j => touches x y ∧ i<5 ∧ j<5 ∧ ¬consecutive 5 i j
  | .diff3 x y z i => turn x y z ∧ i<3
  | .diff5 x y z i => turn x y z ∧ i<5
instance (x y : Nat) : Decidable (touches x y) := by unfold touches inside; infer_instance
instance (m i j : Nat) : Decidable (consecutive m i j) := by unfold consecutive; infer_instance
instance (x s : Nat) : Decidable (trouble x s) := by unfold trouble; infer_instance
instance (root : List Nat) (r : Rule) : Decidable (r.good root) := by
  cases r <;> unfold Rule.good <;> infer_instance
def Rule.val : Rule → Nat
  | .pin x s => pos (slot x s)
  | .up x ns => neg x ||| lits neg ns
  | .low x ns => (neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)
  | .cycle xs => lits neg xs
  | .endpt x y => neg (E x) ||| neg (E y)
  | .dbl x s => neg (D x) ||| pos (slot x s)
  | .absent x => notD x
  | .extra a xs => lits (fun x => pos (D x)) xs
  | .pair x s y a => fixC x s ||| fixC y a
  | .nth x y z => notD x ||| (notD y ||| notD z)
  | .hole x => (pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)
  | .stayc b i j => neg (T b i j) ||| pos (T b (i+1) j)
  | .firstc b i x => neg (H x) ||| pos (T b (i+1) 1)
  | .incc b i j x => neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))
  | .capc b => neg (T b 32 10)
  | .phasec x y z sign => lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]
  | .choose3 x => neg x ||| lits pos ((List.range 3).map (ind 1108 x))
  | .choose5 x => neg x ||| lits pos ((List.range 5).map (ind 1492 x))
  | .adj3 x y i j => neg (ind 1108 x i) ||| neg (ind 1108 y j)
  | .adj5 x y i j => neg (ind 1492 x i) ||| neg (ind 1492 y j)
  | .diff3 x y z i => neg (ind 1108 x i) ||| (neg y ||| neg (ind 1108 z i))
  | .diff5 x y z i => neg (ind 1492 x i) ||| (neg y ||| neg (ind 1492 z i))
theorem Rule.sound {p : Path} {d w root : List Nat}
    (h : Sheet p 6 w d) (c : crossings p=6) (sub : root ⊆ d) (base : [0,12,48] ⊆ root)
    (rootND : root.Nodup) (rootLen : root.length=4)
    (r : Rule) (ok : r.good root) : Replay.Sat (model p d w) r.val := by
  change Higher.Glued.Valid (model p d w) r.val
  cases r with
  | pin x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact pinC h x s (sub ok.1) ok.2
  | up x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact upperC h x ns ok
  | low x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact lowerC h c x ns ok
  | cycle xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact gluedC h xs ok
  | endpt x y =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact endC h c x y ok
  | dbl x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact dblC h x s ok
  | absent x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    apply absentC h x ok.1
    intro hx
    obtain ⟨u,hu,v,hv,ne,m⟩ := exactExtras h sub rootND rootLen
    rw [m.mem_iff] at hx
    rcases List.mem_cons.mp hx with rfl|q
    · exact ok.2.2 hu
    rcases List.mem_cons.mp q with rfl|q
    · exact ok.2.2 hv
    exact ok.2.1 q
  | extra a xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact extraC h sub rootND rootLen a xs ok
  | pair x s y a =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact pairC h (fun x hx => sub (base hx)) x s y a ok
  | nth x y z =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact noThree h sub rootND rootLen x y z ok
  | hole x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact holeC h x ok
  | stayc b i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact stay counters ok
  | firstc b i x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact first counters ok
  | incc b i j x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact inc counters ok.1 ok.2.1 ok.2.2
  | capc b =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact capC h counters b
  | phasec x y z sign =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact phaseSix h.good w d x y z ok sign
  | choose3 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.1 (Nat.zero_lt_succ 2) ok
  | choose5 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.2 (Nat.zero_lt_succ 4) ok
  | adj3 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.1 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | adj5 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.2 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | diff3 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.1 h.good ok.1 (by decide) ok.2
  | diff5 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.2 h.good ok.1 (by decide) ok.2
end DonorSeed
namespace C6Projection
open Wedge Higher Higher.Glued Higher.Six
def wordOf (x : Fin 64) : Wedge.Word 6 := fun j => x.val.testBit j.val
theorem packWord (x : Fin 64) : Wedge.pack (wordOf x) = x.val := by
  have h : ∀ x : Fin 64, Wedge.pack (wordOf x) = x.val := by decide +kernel
  exact h x
def ofZ (z : Fin 52 → Bool × Fin 64) : Wedge.Path := fun i => ((z i).1, wordOf (z i).2)
theorem colOfZ (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    Wedge.col (ofZ z) i = (z i).2.val := packWord _
theorem wordEq (z : Fin 52 → Bool × Fin 64) (i j : Fin 52) :
    ((ofZ z) i).2 = ((ofZ z) j).2 ↔ (z i).2 = (z j).2 := by
  constructor
  · intro h
    apply Fin.ext
    have e := congrArg Wedge.pack h
    exact (colOfZ z i).symm.trans (e.trans (colOfZ z j))
  · intro h
    change wordOf (z i).2 = wordOf (z j).2
    rw [h]
theorem goodOfZ (z : Fin 52 → Bool × Fin 64) (inj : Function.Injective z)
    (adj : ∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) :
    Wedge.Good (ofZ z) := by
  constructor
  · intro i j e
    apply inj
    have es : (ofZ z i).1 = (ofZ z j).1 := congrArg Prod.fst e
    change (z i).1 = (z j).1 at es
    exact Prod.ext es ((wordEq z i j).mp (congrArg Prod.snd e))
  intro i j
  rw [← Wedge.adj_pack, wordEq z i j]
  change (((z i).1=(z j).1 ∧ Wedge.adjacent (Wedge.col (ofZ z) i) (Wedge.col (ofZ z) j)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val
  rw [colOfZ z i,colOfZ z j]
  exact adj i j
def seenZ (z : Fin 52 → Bool × Fin 64) (n : Nat) : Prop :=
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
theorem modelSeenZ (z : Fin 52 → Bool × Fin 64) (d w : List Nat) (n : Nat) (hn : Higher.Glued.inside n) :
    Higher.Six.model (ofZ z) d w n = true ↔ seenZ z n := by
  classical
  rw [Higher.Six.occ n hn, Higher.Glued.assign, decide_eq_true_eq]
  unfold Higher.Glued.Seen seenZ
  simp only [colOfZ, Higher.Glued.layer, ofZ]
  rfl
theorem sheetZ (z : Fin 52 → Bool × Fin 64) (w d : List Nat)
    (h : Function.Injective z ∧
      (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
      (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
      (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
      (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
      (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
      (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
        (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
      ([0,12,48,7] : List Nat) ⊆ d) :
    ∃ w' d' : List Nat, Wedge.Sheet (ofZ z) 6 w' d' ∧
      Higher.crossings (ofZ z)=6 ∧ ([0,12,48,7] : List Nat) ⊆ d' := by
  rcases h with ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,sub⟩
  have g := goodOfZ z inj adj
  obtain ⟨w',d',hs⟩ := Higher.sheetOf g
  have ports : ∀ x, x ∈ d' ↔ x ∈ d := by
    intro x
    rw [hs.ports x, dm x]
    unfold Wedge.Double
    simp only [colOfZ,ofZ]
  have perm : d'.Perm d := (List.perm_ext_iff_of_nodup hs.distinct dn).mpr ports
  have c : Higher.crossings (ofZ z) = 6 := hs.size.symm.trans (perm.length_eq.trans dl)
  refine ⟨w',d',?_,c,fun x hx => (ports x).mpr (sub hx)⟩
  simpa only [c] using hs

-- Exact projection of a proven clause under occupancy facts that falsify all removed literals.
def prune (m cut : Nat) : Nat := m ^^^ (m &&& cut)
theorem pruneSound {f : Nat → Bool} {m cut : Nat}
    (h : Replay.Sat f m)
    (hf : ∀ k, cut.testBit k = true → f (k/2) ≠ (k%2 == 0)) :
    Replay.Sat f (prune m cut) := by
  obtain ⟨i,hi,e⟩ := h
  have a : cut.testBit i = false := by
    cases eq : cut.testBit i
    · rfl
    exact (hf i eq e).elim
  exact ⟨i,by simp [prune,Nat.testBit_xor,Nat.testBit_and,hi,a],e⟩

theorem evensSub : ∀ (xs : List Nat) a, a ∈ evens xs → a ∈ xs
  | [], a, h => by simp [evens] at h
  | [x], a, h => by simpa [evens] using h
  | x::y::t, a, h => by
    simp only [evens,List.mem_cons] at h ⊢
    rcases h with rfl|h
    · exact .inl rfl
    · exact .inr (.inr (evensSub t a h))
theorem mkClaims {f : Nat → Bool} (depth : Nat) (xs : List Nat) (nonempty : xs ≠ [])
    (h : ∀ a ∈ xs, Replay.Sat f (Replay.readBits 40 a)) :
    Replay.Claims f (mkStore depth xs) := by
  induction depth generalizing xs with
  | zero =>
    cases xs with
    | nil => exact (nonempty rfl).elim
    | cons a t => exact h a (by simp)
  | succ depth ih =>
    cases xs with
    | nil => exact (nonempty rfl).elim
    | cons a xs =>
      cases xs with
      | nil => exact h a (by simp)
      | cons b t =>
        change Replay.Claims f (mkStore depth (evens (a::b::t))) ∧ Replay.Claims f (mkStore depth (evens (b::t)))
        constructor
        · apply ih
          · simp [evens]
          · intro v hv; exact h v (evensSub _ v hv)
        · apply ih
          · cases t <;> simp [evens]
          · intro v hv; exact h v (List.mem_cons_of_mem a (evensSub _ v hv))
end C6Projection
namespace C6Projection
open Wedge Higher Higher.Glued Higher.Six
abbrev Row := DonorSeed.Rule × Nat
def root : List Nat := [0,12,48,7]
def checkRows (cut : Nat) (rows : List Row) : Bool :=
  rows.all fun t => decide (t.1.good root) && (prune t.1.val cut == Replay.readBits 40 t.2)
theorem checkAppend (cut : Nat) (a b : List Row) :
    checkRows cut (a++b) = (checkRows cut a && checkRows cut b) := by
  simp only [checkRows,List.all_append]
theorem checkJoin (cut : Nat) (a b : List Row) (ha : checkRows cut a = true) (hb : checkRows cut b = true) :
    checkRows cut (a ++ b) = true := by
  rw [checkAppend,ha,hb]; rfl
theorem rowsSound {p : Path} {w d : List Nat} (h : Sheet p 6 w d) (c : crossings p=6)
    (sub : root ⊆ d) (cut : Nat) (rows : List Row) (checked : checkRows cut rows = true)
    (hf : ∀ k, cut.testBit k = true → model p d w (k/2) ≠ (k%2 == 0)) :
    ∀ u ∈ rows.map Prod.snd, Replay.Sat (model p d w) (Replay.readBits 40 u) := by
  intro u hu
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp hu
  subst u
  have a := List.all_eq_true.mp checked t ht
  obtain ⟨good,eq⟩ := Bool.and_eq_true_iff.mp a
  rw [←beq_iff_eq.mp eq]
  exact pruneSound (DonorSeed.Rule.sound h c sub (by decide) (by decide) rfl t.1 (of_decide_eq_true good)) hf
end C6Projection

namespace C6R7Projected
namespace Case0
open C6R7LiteralCase0
def cut : Nat := 0x8000000000200000000000000001000000040000000000000
private def rows0 : List C6Projection.Row := [((.pin 0 0), 0x2),
((.pin 0 1), 0x82),
((.pin 12 0), 0x1a),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 0), 0x10),
((.pin 7 1), 0x90),
((.low 1 [2, 3, 5, 9, 17, 33]), 0x2041081101201401802003),
((.up 2 [1, 6, 34]), 0x8a03402803),
((.low 2 [4, 6, 10, 18, 34, 66]), 0x2082102202402803004005),
((.up 3 [1, 11, 19]), 0x4e05c03803),
((.up 3 [1, 11, 35]), 0x8e05c03803),
((.up 4 [3, 8, 36]), 0x9204404807),
((.up 4 [2, 8, 20]), 0x5204404805),
((.up 4 [2, 8, 36]), 0x9204404805),
((.up 4 [8, 12, 20]), 0x5206408809),
((.up 4 [8, 12, 36]), 0x9206408809),
((.up 4 [8, 20, 36]), 0x920a408809),
((.cycle [4, 8, 68, 72]), 0x12222408809),
((.up 6 [8, 2, 14]), 0x3a04406805),
((.up 6 [8, 2, 22]), 0x5a04406805),
((.up 6 [8, 14, 38]), 0x9a0740880d),
((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.cycle [6, 8, 70, 72]), 0x1222340880d),
((.up 7 [8, 3, 39]), 0x9e04407807),
((.up 7 [8, 15, 39]), 0x9e07c0880f),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.low 7 [5, 3, 15, 23, 39, 71]), 0x21c2382702e03c03c05006),
((.cycle [7, 8, 71, 72]), 0x12223c0880f),
((.endpt 6 0), 0x87903),
((.up 8 [7, 6, 72]), 0x1220440780d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.up 8 [7, 4, 72]), 0x12204407809),
((.up 8 [7, 16, 72]), 0x1220840880f),
((.up 8 [6, 4, 72]), 0x12204406809),
((.up 8 [6, 16, 72]), 0x1220840880d),
((.up 8 [6, 24, 72]), 0x1220c40880d),
((.up 8 [4, 16, 72]), 0x12208408809),
((.up 8 [4, 24, 72]), 0x1220c408809),
((.up 8 [16, 24, 72]), 0x1220c410811),
((.up 8 [16, 40, 72]), 0x12214410811),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x2201401802002203806008),
((.cycle [8, 16, 72, 80]), 0x14224410811),
((.cycle [8, 24, 72, 88]), 0x16224418811),
((.cycle [8, 40, 72, 104]), 0x1a224428811),
((.up 10 [12, 14, 26]), 0x6a0740c815),
((.up 10 [12, 26, 74]), 0x12a0d40c815),
((.low 10 [9, 14, 2, 26, 42, 74]), 0x4504a03403805409004),
((.endpt 9 0), 0x8a903),
((.up 11 [12, 15, 43]), 0xae07c0c817),
((.up 11 [12, 3, 43]), 0xae0640b807),
((.low 11 [12, 9, 15, 3, 27, 75]), 0x4584b01e03005c09006),
((.endpt 10 0), 0x8b903),
((.up 12 [11, 28, 76]), 0xe40c817),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x2301601c0200320580a008),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x2341681d01e03806c0900a),
((.cycle [13, 14, 77, 78]), 0x13a26c0e81b),
((.cycle [13, 15, 77, 79]), 0x13e26c0f81b),
((.cycle [13, 29, 77, 93]), 0x17626c1d81b),
((.cycle [13, 45, 77, 109]), 0x1b626c2d81b),
((.endpt 12 0), 0x8d903),
((.endpt 12 10), 0x8d917),
((.low 14 [16, 10, 6, 30, 46, 78]), 0x2382702e03c0400740a00c),
((.up 15 [13, 11, 7]), 0x3e06c0b80f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 15 [13, 11, 31]), 0x7e07c0d817),
((.low 15 [16, 11, 7, 31, 47, 79]), 0x23c2782f03e04007c0b00e),
((.up 16 [15, 8, 32]), 0x820840f811),
((.up 16 [15, 8, 48]), 0xc20840f811),
((.up 16 [14, 8, 32]), 0x820840e811),
((.up 16 [14, 8, 48]), 0xc20840e811),
((.up 16 [12, 8, 32]), 0x820840c811),
((.up 16 [12, 8, 48]), 0xc20840c811),
((.up 16 [8, 32, 48]), 0xc210410811),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 26, 2]), 0x6a0a412805),
((.up 18 [20, 26, 50]), 0xca0d414825),
((.up 18 [20, 26, 82]), 0x14a0d414825),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.cycle [18, 20, 26, 28]), 0x720d414825),
((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 3, 51]), 0xce0a413807),
((.up 19 [20, 51, 83]), 0x14e19c14827),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.low 20 [19, 18, 24, 4, 52, 84]), 0x2502a03403005209812008),
((.low 20 [19, 18, 24, 28, 52, 84]), 0x2502a0340380600a413024),
((.cycle [20, 28, 52, 60]), 0xf21a41c829),
((.up 21 [23, 29, 53]), 0xd60ec1782b),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 18, 30, 6, 54, 86]), 0x2582b03603c05a0a81200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.low 22 [21, 24, 18, 30, 54, 86]), 0x2582b03603c0600b415024),
((.endpt 21 19), 0x96929),
((.up 23 [21, 31, 55]), 0xde0fc1782b),
((.up 23 [19, 31, 7]), 0x7e0bc1380f),
((.up 23 [19, 31, 55]), 0xde0fc17827)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 31, 7, 55, 87]), 0x25c2b83703e0600bc1500e),
((.cycle [23, 31, 55, 63]), 0xfe1bc1f82f),
((.up 24 [23, 22, 8]), 0x620bc16811),
((.up 24 [23, 20, 8]), 0x620bc14811),
((.up 24 [23, 32, 8]), 0x820c417811),
((.up 24 [23, 8, 56]), 0xe20c417811),
((.up 24 [22, 20, 8]), 0x620b414811),
((.up 24 [22, 32, 8]), 0x820c416811),
((.up 24 [22, 8, 56]), 0xe20c416811),
((.up 24 [20, 32, 8]), 0x820c414811),
((.up 24 [20, 8, 56]), 0xe20c414811),
((.up 24 [32, 8, 56]), 0xe210418811),
((.low 25 [27, 29, 17, 9, 57, 89]), 0x4c8590720740cc11012),
((.endpt 24 12), 0x9991b),
((.up 26 [25, 30, 18]), 0x7a0d419825),
((.up 26 [25, 30, 58]), 0xea0f41a833),
((.up 26 [25, 18, 58]), 0xea0d419825),
((.up 26 [30, 18, 58]), 0xea0f41a825),
((.up 26 [30, 10, 58]), 0xea0f41a815),
((.up 26 [30, 58, 90]), 0x16a1d41e835),
((.up 26 [18, 10, 58]), 0xea0d412815),
((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014),
((.low 26 [25, 30, 18, 10, 58, 90]), 0x2682d03a03c06a0c812014),
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014),
((.cycle [26, 28, 30, 32]), 0x820f41c835),
((.cycle [26, 28, 58, 60]), 0xf21d41c835),
((.endpt 25 19), 0x9a929),
((.up 28 [26, 32, 20]), 0x820e41a829),
((.up 28 [26, 32, 12]), 0x820e41a819),
((.up 28 [26, 32, 60]), 0xf21041c835),
((.up 28 [26, 20, 12]), 0x720d414819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 28 [26, 20, 60]), 0xf20e41a829),
((.up 28 [26, 12, 60]), 0xf20e41a819),
((.up 28 [32, 20, 60]), 0xf21041c829),
((.up 28 [32, 12, 60]), 0xf21041c819),
((.up 28 [32, 60, 92]), 0x1721e420839),
((.up 28 [20, 12, 60]), 0xf20e414819),
((.up 29 [30, 31, 13]), 0x7e0f41d81b),
((.up 29 [31, 13, 61]), 0xf60fc1d81b),
((.up 29 [25, 13, 61]), 0xf60ec1981b),
((.up 30 [29, 32, 26]), 0x820f41d835),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 14]), 0x820f41a81d),
((.up 30 [32, 26, 62]), 0xfa1041e835),
((.up 30 [32, 26, 94]), 0x17a1041e835),
((.up 30 [32, 22, 62]), 0xfa1041e82d),
((.up 30 [32, 14, 62]), 0xfa1041e81d),
((.up 30 [32, 62, 94]), 0x17a1f42083d),
((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [26, 62, 94]), 0x17a1f41e835),
((.up 30 [22, 62, 94]), 0x17a1f41e82d),
((.cycle [30, 32, 62, 64]), 0x1021f42083d),
((.cycle [30, 32, 94, 96]), 0x1822f42083d),
((.up 31 [32, 29, 23]), 0x820fc1d82f),
((.up 31 [32, 23, 15]), 0x820fc1781f),
((.up 31 [32, 23, 63]), 0xfe1041f82f),
((.up 31 [32, 15, 63]), 0xfe1041f81f),
((.up 31 [32, 63, 95]), 0x17e1fc2083f),
((.cycle [31, 32, 95, 96]), 0x1822fc2083f),
((.up 32 [30, 28, 96]), 0x1821041e839),
((.up 32 [28, 24, 96]), 0x1821041c831),
((.low 32 [30, 28, 24, 16, 64, 96]), 0x280300400410780e018020),
((.low 32 [31, 28, 24, 16, 64, 96]), 0x2803004004107c0e018020)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.low 32 [31, 30, 24, 16, 64, 96]), 0x2803004004107c0f018020),
((.low 32 [31, 30, 28, 16, 64, 96]), 0x2803004004107c0f01c020),
((.low 32 [31, 30, 28, 24, 64, 96]), 0x2803004004107c0f01c030),
((.low 32 [31, 30, 28, 24, 16, 96]), 0x2803002083e0780e018020),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x2802002083e0780e018020),
((.endpt 31 11), 0xa0919),
((.endpt 31 13), 0xa091d),
((.endpt 31 14), 0xa091f),
((.endpt 31 19), 0xa0929),
((.endpt 31 25), 0xa0935),
((.up 34 [36, 38, 50]), 0xca13424845),
((.up 34 [36, 38, 2]), 0x9a12422805),
((.low 34 [33, 38, 42, 50, 2, 98]), 0x5106206409811421004),
((.endpt 33 0), 0xa2903),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [36, 43, 51]), 0xce15c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.up 35 [36, 51, 3]), 0xce12423807),
((.up 35 [39, 43, 51]), 0xce15c27847),
((.cycle [35, 36, 43, 44]), 0xb215c24847),
((.up 36 [35, 52, 4]), 0xd212423809),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x290320340580a012422008),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x290320340580a012423008),
((.low 36 [35, 34, 40, 52, 4, 100]), 0x2903203405009211822008),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x2903202c05009211822008),
((.low 36 [35, 34, 40, 44, 52, 100]), 0x290320340580a012423044),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x2901a02c05009211822008),
((.endpt 35 13), 0xa491d),
((.endpt 35 19), 0xa4929),
((.endpt 35 31), 0xa4941),
((.up 37 [38, 39, 53]), 0xd613c2684b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.low 37 [39, 33, 45, 53, 5, 101]), 0x2943283505a09c12c2100a),
((.low 37 [38, 33, 45, 53, 5, 101]), 0x2943283505a09812c2100a),
((.endpt 36 0), 0xa5903),
((.endpt 36 12), 0xa591b),
((.up 38 [37, 34, 46]), 0xba13425845),
((.up 38 [37, 34, 54]), 0xda13425845),
((.up 38 [37, 34, 6]), 0x9a12c2280d),
((.up 38 [34, 46, 54]), 0xda17426845),
((.up 38 [34, 54, 6]), 0xda1342280d),
((.up 38 [34, 54, 102]), 0x19a1b426845),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.low 38 [37, 40, 46, 54, 6, 102]), 0x2983303605c0a01342500c),
((.cycle [38, 46, 54, 62]), 0xfa1b42e84d),
((.endpt 37 19), 0xa6929),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 35, 47, 7, 103]), 0x29c3382f05009e1282300e),
((.low 39 [40, 37, 35, 47, 55, 103]), 0x29c3383705e0a013c25046),
((.low 39 [40, 37, 35, 47, 55, 7]), 0x29c1b82f05009e1282300e),
((.endpt 38 13), 0xa791d),
((.endpt 38 19), 0xa7929),
((.endpt 38 35), 0xa7949),
((.up 40 [39, 36, 8]), 0xa213c24811),
((.up 40 [39, 48, 8]), 0xc214427811),
((.up 40 [39, 56, 8]), 0xe214427811),
((.up 40 [38, 36, 8]), 0xa213424811),
((.up 40 [38, 48, 8]), 0xc214426811),
((.up 40 [38, 56, 8]), 0xe214426811),
((.up 40 [36, 48, 8]), 0xc214424811),
((.up 40 [36, 56, 8]), 0xe214424811),
((.up 40 [48, 56, 8]), 0xe218428811),
((.low 41 [42, 45, 33, 57, 9, 105]), 0x548690720b414c21012),
((.endpt 40 0), 0xa9903)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.endpt 40 12), 0xa991b),
((.endpt 40 24), 0xa9933),
((.up 43 [44, 35, 59]), 0xee1642b847),
((.up 43 [47, 35, 59]), 0xee17c2b847),
((.up 43 [35, 59, 11]), 0xee15c23817),
((.low 43 [41, 47, 35, 59, 11, 107]), 0x2ac3583b05e0ae14823016),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 35, 59, 11, 107]), 0x2ac3583b0580ae14823016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.low 43 [44, 41, 47, 35, 11, 107]), 0x2ac3582f0580ae14823016),
((.cycle [43, 44, 47, 48]), 0xc217c2c857),
((.up 44 [43, 48, 36]), 0xc21642b849),
((.up 44 [43, 48, 60]), 0xf21842c857),
((.up 44 [43, 48, 12]), 0xc21642b819),
((.up 44 [43, 36, 60]), 0xf21642b849),
((.up 44 [43, 36, 12]), 0xb215c24819),
((.up 44 [43, 60, 12]), 0xf21642b819),
((.up 44 [43, 60, 108]), 0x1b21e42c857),
((.up 44 [48, 36, 60]), 0xf21842c849),
((.up 44 [48, 36, 12]), 0xc216424819),
((.up 44 [48, 60, 12]), 0xf21842c819),
((.up 44 [48, 60, 108]), 0x1b21e430859),
((.up 44 [36, 60, 12]), 0xf216424819),
((.up 44 [60, 12, 108]), 0x1b21e42c819),
((.up 45 [46, 37, 13]), 0xba16c2581b),
((.up 45 [46, 61, 13]), 0xf61742d81b),
((.up 45 [41, 61, 13]), 0xf616c2981b),
((.up 45 [37, 61, 13]), 0xf616c2581b),
((.up 46 [45, 48, 38]), 0xc21742d84d),
((.up 46 [45, 48, 62]), 0xfa1842e85b),
((.up 46 [48, 38, 62]), 0xfa1842e84d),
((.up 46 [48, 38, 110]), 0x1ba1842e84d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.up 46 [48, 62, 14]), 0xfa1842e81d),
((.up 46 [48, 62, 110]), 0x1ba1f43085d),
((.up 46 [38, 62, 14]), 0xfa1742681d),
((.up 46 [38, 62, 110]), 0x1ba1f42e84d),
((.low 46 [45, 48, 42, 38, 14, 110]), 0x5706e0600ba1682601c),
((.endpt 45 12), 0xae91b),
((.up 47 [48, 45, 43]), 0xc217c2d857),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 63]), 0xfe1842f857),
((.up 47 [48, 43, 15]), 0xc217c2b81f),
((.up 47 [48, 43, 111]), 0x1be1842f857),
((.up 47 [48, 39, 63]), 0xfe1842f84f),
((.up 47 [48, 63, 111]), 0x1be1fc3085f),
((.up 47 [43, 39, 63]), 0xfe17c2b84f),
((.up 47 [43, 63, 111]), 0x1be1fc2f857),
((.cycle [47, 48, 111, 112]), 0x1c237c3085f),
((.up 48 [47, 46, 112]), 0x1c21842f85d),
((.up 48 [46, 16, 112]), 0x1c21842e821),
((.up 48 [44, 64, 112]), 0x1c220430859),
((.low 48 [46, 44, 40, 64, 16, 112]), 0x2c0380400610b816028020),
((.low 48 [47, 44, 40, 64, 16, 112]), 0x2c0380400610bc16028020),
((.low 48 [47, 46, 40, 64, 16, 112]), 0x2c0380400610bc17028020),
((.low 48 [47, 46, 44, 64, 16, 112]), 0x2c0380400610bc1702c020),
((.low 48 [47, 46, 44, 40, 16, 112]), 0x2c03803085e0b816028020),
((.low 48 [47, 46, 44, 40, 64, 112]), 0x2c0380400610bc1702c050),
((.low 48 [47, 46, 44, 40, 64, 16]), 0x2c02003085e0b816028020),
((.endpt 47 1), 0xb0905),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919),
((.endpt 47 13), 0xb091d),
((.endpt 47 19), 0xb0929),
((.endpt 47 21), 0xb092d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.endpt 47 22), 0xb092f),
((.endpt 47 25), 0xb0935),
((.endpt 47 31), 0xb0941),
((.endpt 47 35), 0xb0949),
((.endpt 47 38), 0xb094f),
((.endpt 47 42), 0xb0957),
((.up 49 [53, 57, 113]), 0x1c61cc35863),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c8350660c818c21022),
((.endpt 48 0), 0xb1903),
((.endpt 48 10), 0xb1917),
((.endpt 48 12), 0xb191b),
((.endpt 48 24), 0xb1933),
((.endpt 48 40), 0xb1953),
((.up 50 [49, 52, 54]), 0xda1a432863),
((.up 50 [49, 54, 58]), 0xea1b432863),
((.up 50 [49, 54, 34]), 0xda19431845),
((.up 50 [49, 58, 34]), 0xea19431845),
((.up 51 [49, 55, 59]), 0xee1bc33863),
((.low 51 [52, 55, 59, 35, 19, 115]), 0x2cc3983b06e0d019c23026),
((.endpt 50 38), 0xb394f),
((.up 52 [51, 56, 36]), 0xe21a433849),
((.up 52 [51, 60, 36]), 0xf21a433849),
((.up 52 [51, 36, 20]), 0xd219c24829),
((.up 52 [50, 56, 36]), 0xe21a432849),
((.up 52 [50, 60, 36]), 0xf21a432849),
((.up 52 [50, 36, 20]), 0xd219424829),
((.up 52 [56, 60, 36]), 0xf21c434849),
((.up 52 [56, 60, 20]), 0xf21c434829),
((.up 52 [56, 60, 116]), 0x1d21e438869),
((.up 52 [56, 36, 20]), 0xe21a424829),
((.up 52 [56, 36, 116]), 0x1d21c434849),
((.up 52 [56, 20, 116]), 0x1d21c434829)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.up 52 [60, 36, 20]), 0xf21a424829),
((.up 52 [60, 36, 116]), 0x1d21e434849),
((.up 52 [60, 20, 116]), 0x1d21e434829),
((.up 52 [36, 20, 116]), 0x1d21a424829),
((.cycle [52, 56, 116, 120]), 0x1e23a438869),
((.up 53 [54, 55, 49]), 0xde1b435863),
((.up 53 [54, 49, 61]), 0xf61b435863),
((.up 53 [55, 49, 61]), 0xf61bc35863),
((.up 53 [55, 49, 37]), 0xde1ac3184b),
((.up 53 [49, 61, 21]), 0xf61ac3182b),
((.up 54 [53, 56, 38]), 0xe21b43584d),
((.up 54 [53, 62, 38]), 0xfa1b43584d),
((.up 54 [53, 62, 22]), 0xfa1b43582d),
((.up 54 [56, 50, 38]), 0xe21b43284d),
((.up 54 [56, 62, 38]), 0xfa1c43684d),
((.up 54 [56, 62, 22]), 0xfa1c43682d),
((.up 54 [56, 62, 118]), 0x1da1f43886d),
((.up 54 [56, 38, 22]), 0xe21b42682d),
((.up 54 [56, 38, 118]), 0x1da1c43684d),
((.up 54 [56, 22, 118]), 0x1da1c43682d),
((.up 54 [50, 62, 38]), 0xfa1b43284d),
((.up 54 [50, 62, 22]), 0xfa1b43282d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.up 54 [38, 22, 118]), 0x1da1b42682d),
((.cycle [54, 56, 62, 64]), 0x1021f43886d),
((.cycle [54, 56, 118, 120]), 0x1e23b43886d),
((.up 55 [56, 53, 23]), 0xe21bc3582f),
((.up 55 [56, 51, 63]), 0xfe1c437867),
((.up 55 [56, 51, 23]), 0xe21bc3382f),
((.up 55 [56, 63, 39]), 0xfe1c43784f),
((.up 55 [56, 63, 23]), 0xfe1c43782f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.up 55 [56, 63, 119]), 0x1de1fc3886f),
((.up 55 [56, 39, 23]), 0xe21bc2782f),
((.up 55 [56, 39, 119]), 0x1de1c43784f),
((.up 55 [56, 23, 119]), 0x1de1c43782f),
((.up 55 [53, 39, 23]), 0xde1ac2782f),
((.up 55 [51, 63, 23]), 0xfe1bc3382f),
((.up 55 [63, 39, 23]), 0xfe1bc2782f),
((.up 55 [63, 39, 119]), 0x1de1fc3784f),
((.up 55 [63, 23, 119]), 0x1de1fc3782f),
((.up 55 [39, 23, 119]), 0x1de1bc2782f),
((.cycle [55, 56, 63, 64]), 0x1021fc3886f),
((.cycle [55, 56, 119, 120]), 0x1e23bc3886f),
((.up 56 [55, 54, 52]), 0xe21bc36869),
((.up 56 [55, 52, 120]), 0x1e21c437869),
((.up 56 [54, 52, 120]), 0x1e21c436869),
((.up 56 [52, 40, 120]), 0x1e21c434851),
((.up 56 [52, 24, 120]), 0x1e21c434831),
((.low 56 [54, 52, 64, 40, 24, 120]), 0x2e03c0400710d81a028030),
((.low 56 [55, 52, 64, 40, 24, 120]), 0x2e03c0400710dc1a028030),
((.low 56 [55, 54, 64, 40, 24, 120]), 0x2e03c0400710dc1b028030),
((.low 56 [55, 54, 52, 40, 24, 120]), 0x2e03c03886e0d81a028030),
((.low 56 [55, 54, 52, 64, 40, 120]), 0x2e03c0400710dc1b034050),
((.low 56 [55, 54, 52, 64, 40, 24]), 0x2e02003886e0d81a028030),
((.endpt 55 13), 0xb891d),
((.endpt 55 19), 0xb8929),
((.endpt 55 21), 0xb892d),
((.endpt 55 22), 0xb892f),
((.endpt 55 25), 0xb8935),
((.endpt 55 31), 0xb8941),
((.endpt 55 35), 0xb8949),
((.endpt 55 37), 0xb894d),
((.endpt 55 38), 0xb894f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.endpt 55 42), 0xb8957),
((.endpt 55 47), 0xb8961),
((.endpt 55 50), 0xb8967),
((.up 57 [61, 49, 41]), 0xf61cc31853),
((.up 57 [61, 49, 25]), 0xf61cc31833),
((.up 58 [57, 60, 62]), 0xfa1e43a873),
((.up 58 [57, 60, 26]), 0xf21d439835),
((.up 58 [57, 62, 26]), 0xfa1d439835),
((.up 58 [60, 62, 50]), 0xfa1e43a865),
((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 62, 122]), 0x1ea1f43c875),
((.up 58 [60, 26, 122]), 0x1ea1e43a835),
((.up 58 [62, 50, 26]), 0xfa1d432835),
((.up 58 [62, 26, 122]), 0x1ea1f43a835),
((.low 58 [57, 62, 50, 42, 26, 122]), 0x5d07a07c0ea1c832034),
((.endpt 57 0), 0xba903),
((.up 59 [60, 57, 63]), 0xfe1e43b873),
((.up 59 [60, 57, 43]), 0xf21dc39857),
((.up 59 [60, 63, 51]), 0xfe1e43b867),
((.up 59 [60, 63, 43]), 0xfe1e43b857),
((.up 59 [60, 63, 123]), 0x1ee1fc3c877),
((.up 59 [60, 51, 43]), 0xf21dc33857),
((.up 59 [60, 43, 123]), 0x1ee1e43b857),
((.up 59 [63, 51, 43]), 0xfe1dc33857),
((.cycle [59, 60, 123, 124]), 0x1f23dc3c877),
((.up 60 [59, 58, 52]), 0xf21dc3a869),
((.up 60 [59, 58, 28]), 0xf21dc3a839),
((.up 60 [59, 52, 28]), 0xf21dc34839),
((.up 60 [59, 52, 124]), 0x1f21e43b869),
((.up 60 [58, 52, 28]), 0xf21d434839),
((.low 60 [58, 64, 52, 44, 28, 124]), 0x2f03e0400790e81a02c038),
((.low 60 [59, 64, 52, 44, 28, 124]), 0x2f03e0400790ec1a02c038)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.low 60 [59, 58, 64, 44, 28, 124]), 0x2f03e0400790ec1d02c038),
((.low 60 [59, 58, 64, 52, 28, 124]), 0x2f03e0400790ec1d034038),
((.low 60 [59, 58, 64, 52, 44, 124]), 0x2f03e0400790ec1d034058),
((.low 60 [59, 58, 64, 52, 44, 28]), 0x2f02003c8760e81a02c038),
((.endpt 59 11), 0xbc919),
((.endpt 59 13), 0xbc91d),
((.endpt 59 19), 0xbc929),
((.endpt 59 22), 0xbc92f),
((.endpt 59 25), 0xbc935),
((.endpt 59 31), 0xbc941),
((.endpt 59 35), 0xbc949),
((.endpt 59 38), 0xbc94f),
((.endpt 59 42), 0xbc957),
((.endpt 59 47), 0xbc961),
((.endpt 59 55), 0xbc971),
((.up 61 [62, 63, 57]), 0xfe1f43d873),
((.up 61 [62, 63, 53]), 0xfe1f43d86b),
((.up 61 [62, 63, 45]), 0xfe1f43d85b),
((.up 61 [62, 63, 29]), 0xfe1f43d83b),
((.up 61 [62, 63, 125]), 0x1f61fc3e87b),
((.up 61 [62, 53, 29]), 0xfa1ec3583b),
((.low 61 [63, 57, 53, 45, 29, 125]), 0x2f43e83f07b0e41a82d03a),
((.low 61 [62, 57, 53, 45, 29, 125]), 0x2f43e83e07b0e41a82d03a),
((.endpt 60 12), 0xbd91b),
((.endpt 60 24), 0xbd933),
((.endpt 60 48), 0xbd963),
((.up 62 [61, 58, 54]), 0xfa1ec3a86d),
((.up 62 [61, 58, 30]), 0xfa1ec3a83d),
((.up 62 [61, 46, 30]), 0xfa1ec2e83d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x2f83f04007d0e81b02e03c),
((.low 62 [61, 58, 54, 46, 30, 126]), 0x2f83f03e87a0e81b02e03c),
((.low 62 [61, 64, 54, 46, 30, 126]), 0x2f83f04007d0f41b02e03c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.low 62 [61, 64, 58, 46, 30, 126]), 0x2f83f04007d0f41d02e03c),
((.low 62 [61, 64, 58, 54, 30, 126]), 0x2f83f04007d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x2f83f04007d0f41d03605c),
((.endpt 61 13), 0xbe91d),
((.endpt 61 19), 0xbe929),
((.endpt 61 21), 0xbe92d),
((.endpt 61 25), 0xbe935),
((.endpt 61 31), 0xbe941),
((.endpt 61 35), 0xbe949),
((.endpt 61 38), 0xbe94f),
((.endpt 61 42), 0xbe957),
((.endpt 61 47), 0xbe961),
((.endpt 61 55), 0xbe971),
((.endpt 61 59), 0xbe979),
((.up 63 [61, 59, 31]), 0xfe1ec3b83f),
((.up 63 [61, 55, 31]), 0xfe1ec3783f),
((.up 63 [61, 47, 31]), 0xfe1ec2f83f),
((.up 63 [59, 55, 127]), 0x1fe1fc3b86f),
((.low 63 [64, 59, 55, 47, 31, 127]), 0x2fc3f84007f0ec1b82f03e),
((.low 63 [64, 61, 55, 47, 31, 127]), 0x2fc3f84007f0f41b82f03e),
((.low 63 [64, 61, 59, 47, 31, 127]), 0x2fc3f84007f0f41d82f03e),
((.low 63 [64, 61, 59, 55, 47, 127]), 0x2fc3f84007f0f41d83705e),
((.endpt 62 13), 0xbf91d),
((.endpt 62 19), 0xbf929),
((.endpt 62 25), 0xbf935),
((.endpt 62 31), 0xbf941),
((.endpt 62 35), 0xbf949),
((.endpt 62 38), 0xbf94f),
((.endpt 62 47), 0xbf961),
((.endpt 62 55), 0xbf971),
((.endpt 62 59), 0xbf979),
((.endpt 62 61), 0xbf97d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.up 64 [63, 62, 56]), 0x1021fc3e871),
((.up 64 [63, 62, 48]), 0x1021fc3e861),
((.up 64 [63, 62, 32]), 0x1021fc3e841),
((.up 64 [63, 60, 56]), 0x1021fc3c871),
((.up 64 [63, 60, 48]), 0x1021fc3c861),
((.up 64 [63, 56, 48]), 0x1021fc38861),
((.up 64 [63, 56, 32]), 0x1021fc38841),
((.up 64 [63, 48, 32]), 0x1021fc30841),
((.up 64 [62, 60, 56]), 0x1021f43c871),
((.up 64 [62, 60, 32]), 0x1021f43c841),
((.up 64 [62, 56, 48]), 0x1021f438861),
((.up 64 [62, 56, 32]), 0x1021f438841),
((.up 64 [62, 48, 32]), 0x1021f430841),
((.up 64 [60, 56, 48]), 0x1021e438861),
((.up 64 [60, 56, 32]), 0x1021e438841),
((.up 64 [60, 56, 128]), 0x2022043c871),
((.up 64 [60, 48, 32]), 0x1021e430841),
((.up 64 [56, 48, 32]), 0x1021c430841),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803),
((.up 68 [72, 76, 84]), 0x2a448889),
((.up 68 [72, 76, 100]), 0x32448889),
((.up 68 [72, 84, 100]), 0x1922a448889),
((.up 70 [72, 78, 102]), 0x19a2744888d),
((.up 70 [72, 86, 102]), 0x19a2b44888d),
((.up 71 [72, 79, 87]), 0x15e27c4888f),
((.up 71 [72, 79, 103]), 0x19e27c4888f),
((.up 71 [72, 87, 103]), 0x19e2bc4888f),
((.low 71 [69, 67, 79, 87, 103, 7]), 0x3385709e11e2284300e),
((.up 72 [71, 70, 8]), 0x12223c46811),
((.up 72 [71, 68, 8]), 0x12223c44811),
((.up 72 [71, 80, 8]), 0x14224447811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.up 72 [71, 88, 8]), 0x16224447811),
((.up 72 [71, 104, 8]), 0x1a224447811),
((.up 72 [70, 68, 8]), 0x12223444811),
((.up 72 [70, 80, 8]), 0x14224446811),
((.up 72 [70, 104, 8]), 0x1a224446811),
((.up 72 [68, 80, 8]), 0x14224444811),
((.up 72 [68, 88, 8]), 0x16224444811),
((.up 72 [68, 104, 8]), 0x1a224444811),
((.up 72 [80, 88, 8]), 0x16228448811),
((.up 72 [80, 104, 8]), 0x1a228448811),
((.up 72 [88, 104, 8]), 0x1a22c448811),
((.low 72 [71, 70, 68, 80, 88, 104]), 0x340580a012223846088),
((.up 73 [74, 77, 65]), 0x13625449883),
((.up 74 [76, 78, 106]), 0x3544e895),
((.up 74 [76, 90, 106]), 0x3545a895),
((.up 74 [76, 106, 10]), 0x3544a815),
((.up 74 [90, 106, 10]), 0x1aa2d44a815),
((.low 74 [73, 78, 66, 90, 106, 10]), 0x3505a09c12a24842014),
((.cycle [74, 76, 106, 108]), 0x3646a895),
((.cycle [74, 90, 106, 122]), 0x1ea3545a895),
((.up 75 [76, 79, 91]), 0x2dc4f897),
((.up 75 [76, 79, 107]), 0x35c4f897),
((.up 75 [76, 91, 107]), 0x35c5b897),
((.up 75 [76, 91, 11]), 0x2dc4b817),
((.up 75 [79, 91, 107]), 0x1ae2dc4f897),
((.cycle [75, 76, 91, 92]), 0x2e45b897),
((.up 76 [75, 74, 68]), 0x25c4a889),
((.up 76 [75, 74, 92]), 0x2e44b895),
((.up 76 [75, 74, 12]), 0x25c4a819),
((.up 76 [75, 80, 108]), 0x36450897),
((.up 76 [75, 68, 108]), 0x3644b889),
((.up 76 [75, 108, 12]), 0x3644b819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.up 76 [74, 80, 92]), 0x2e450895),
((.up 76 [74, 68, 12]), 0x25444819),
((.up 76 [74, 92, 12]), 0x2e44a819),
((.up 76 [68, 108, 12]), 0x36444819),
((.low 76 [74, 80, 68, 92, 108, 12]), 0x6c0b814025044018),
((.low 76 [75, 80, 68, 92, 108, 12]), 0x6c0b814025844018),
((.low 76 [75, 74, 68, 92, 108, 12]), 0x6c0b812c25044018),
((.low 76 [75, 74, 80, 92, 108, 12]), 0x6c0b81402584a018),
((.low 76 [75, 74, 80, 68, 108, 12]), 0x6c0a012c25044018),
((.low 76 [75, 74, 80, 68, 92, 12]), 0x5c0a012c25044018),
((.low 76 [75, 74, 80, 68, 92, 108]), 0x6c0b81402584a088),
((.up 77 [78, 109, 13]), 0x1b62744d81b),
((.up 77 [79, 93, 13]), 0x17627c4d81b),
((.up 77 [93, 109, 13]), 0x1b62ec4d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x3685d09e13826c4908a),
((.up 78 [77, 74, 94]), 0x17a2744d895),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.up 79 [77, 75, 111]), 0x1be27c4d897),
((.up 79 [77, 71, 111]), 0x1be27c4d88f),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b),
((.low 79 [80, 75, 71, 95, 111, 15]), 0x3785f0a013e2584701e),
((.up 80 [79, 76, 72]), 0x2844f891),
((.up 80 [79, 72, 96]), 0x1822844f891),
((.up 80 [79, 72, 112]), 0x1c22844f891),
((.up 80 [78, 76, 72]), 0x2844e891),
((.up 80 [78, 72, 96]), 0x1822844e891),
((.up 80 [76, 72, 96]), 0x30450891),
((.up 80 [76, 72, 112]), 0x38450891),
((.up 80 [72, 96, 112]), 0x1c230450891),
((.up 81 [82, 65, 113]), 0x1c629451883),
((.up 82 [84, 86, 90]), 0x16a2b4548a5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.up 82 [84, 86, 18]), 0x15a2a452825),
((.up 82 [84, 90, 18]), 0x16a2a452825),
((.up 82 [86, 90, 18]), 0x16a2b452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x3905a0ac14a28842024),
((.low 82 [81, 84, 90, 66, 114, 18]), 0x3905a0a814a28842024),
((.up 83 [84, 87, 91]), 0x16e2bc548a7),
((.up 83 [84, 91, 19]), 0x16e2a453827),
((.up 83 [87, 91, 19]), 0x16e2bc53827),
((.low 83 [84, 81, 87, 67, 115, 19]), 0x398570a814e28843026),
((.up 84 [83, 82, 116]), 0x1d22a4538a5),
((.up 84 [83, 82, 20]), 0x15229c52829),
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 88, 92, 116, 20]), 0x3a05c0b015229852028),
((.low 84 [83, 82, 88, 92, 68, 20]), 0x2e0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 116]), 0x3a05c0b015229852088),
((.up 85 [86, 87, 93]), 0x1762bc568ab),
((.up 85 [86, 87, 21]), 0x15e2b45582b),
((.up 85 [86, 93, 21]), 0x1762b45582b),
((.up 85 [87, 93, 21]), 0x1762bc5582b),
((.up 86 [85, 82, 94]), 0x17a2b4558a5),
((.up 86 [85, 94, 118]), 0x1da2f4568ab),
((.up 86 [85, 118, 22]), 0x1da2b45582d),
((.up 86 [82, 94, 70]), 0x17a2b45288d),
((.up 86 [82, 94, 118]), 0x1da2f4568a5),
((.low 86 [88, 82, 94, 70, 118, 22]), 0x3b05e0b015a2904602c),
((.low 86 [85, 88, 94, 70, 118, 22]), 0x3b05e0b015a2a84602c),
((.low 86 [85, 88, 82, 70, 118, 22]), 0x3b0580ad1542904602c),
((.low 86 [85, 88, 82, 94, 70, 118]), 0x3b05e0b015a2a85208c),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x3b85f0b015e2984702e),
((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e),
((.low 87 [88, 85, 83, 95, 71, 23]), 0x2f8580af1542984702e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.low 87 [88, 85, 83, 95, 71, 119]), 0x3b85f0b015e2a85308e),
((.up 88 [87, 84, 72]), 0x1622bc54891),
((.up 88 [87, 96, 72]), 0x1822c457891),
((.up 88 [87, 72, 120]), 0x1e22c457891),
((.up 88 [86, 84, 72]), 0x1622b454891),
((.up 88 [86, 96, 72]), 0x1822c456891),
((.up 88 [86, 72, 120]), 0x1e22c456891),
((.up 88 [84, 96, 72]), 0x1822c454891),
((.up 88 [84, 72, 120]), 0x1e22c454891),
((.up 88 [96, 72, 120]), 0x1e230458891),
((.up 89 [90, 91, 93]), 0x1762dc5a8b3),
((.up 89 [91, 93, 25]), 0x1762dc59833),
((.low 89 [90, 93, 81, 73, 121, 25]), 0x3c85d0b416628849032),
((.cycle [89, 90, 93, 94]), 0x17a2ec5a8b3),
((.up 90 [89, 94, 82]), 0x17a2d4598a5),
((.up 90 [89, 94, 122]), 0x1ea2f45a8b3),
((.up 90 [89, 82, 122]), 0x1ea2d4598a5),
((.up 90 [94, 82, 122]), 0x1ea2f45a8a5),
((.low 90 [92, 94, 82, 74, 122, 26]), 0x3d05e0b816a2904a034),
((.low 90 [89, 92, 82, 74, 122, 26]), 0x3d05c0b51642904a034),
((.low 90 [89, 92, 94, 74, 122, 26]), 0x3d05e0b816a2c84a034),
((.low 90 [89, 92, 94, 82, 122, 26]), 0x3d05e0b816a2c852034),
((.low 90 [89, 92, 94, 82, 74, 26]), 0x2f05c0b51642904a034),
((.up 91 [89, 95, 83]), 0x17e2dc598a7),
((.up 91 [89, 95, 75]), 0x17e2dc59897),
((.up 91 [89, 83, 75]), 0x16e2cc53897),
((.up 91 [89, 83, 123]), 0x1ee2dc598a7),
((.up 91 [89, 75, 123]), 0x1ee2dc59897),
((.up 91 [95, 83, 75]), 0x17e2dc53897),
((.up 91 [95, 83, 123]), 0x1ee2fc5b8a7),
((.up 91 [95, 75, 123]), 0x1ee2fc5b897),
((.up 91 [83, 75, 123]), 0x1ee2dc53897)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.low 91 [92, 95, 83, 75, 123, 27]), 0x7b0be1702dc53096),
((.low 91 [92, 89, 95, 75, 123, 27]), 0x7b0be1702dc59096),
((.low 91 [92, 89, 95, 83, 123, 27]), 0x7b0be1702dc590a6),
((.low 91 [92, 89, 95, 83, 75, 27]), 0x5f0b816e2c853096),
((.up 92 [91, 90, 96]), 0x1822e45b8b5),
((.up 92 [91, 90, 84]), 0x1722dc5a8a9),
((.up 92 [91, 90, 76]), 0x2e45b8b5),
((.up 92 [91, 96, 84]), 0x1822e45b8a9),
((.up 92 [91, 96, 76]), 0x3045c8b7),
((.up 92 [91, 96, 124]), 0x1f23045c8b7),
((.up 92 [91, 96, 28]), 0x1822e45b839),
((.up 92 [91, 84, 76]), 0x2e45b8a9),
((.up 92 [91, 84, 124]), 0x1f22e45b8a9),
((.up 92 [91, 84, 28]), 0x1722dc54839),
((.up 92 [91, 76, 124]), 0x3e45c8b7),
((.up 92 [91, 76, 28]), 0x2e45b839),
((.up 92 [90, 96, 84]), 0x1822e45a8a9),
((.up 92 [90, 96, 76]), 0x3045c8b5),
((.up 92 [90, 96, 124]), 0x1f23045c8b5),
((.up 92 [90, 84, 76]), 0x2e45a8a9),
((.up 92 [96, 84, 76]), 0x3045c8a9),
((.up 92 [96, 76, 124]), 0x3e4608b9),
((.up 93 [94, 95, 77]), 0x17e2f45d89b),
((.up 93 [94, 89, 77]), 0x17a2ec5989b),
((.up 93 [94, 85, 77]), 0x17a2ec5589b),
((.up 93 [94, 77, 125]), 0x1f62f45d89b),
((.up 93 [89, 85, 77]), 0x1762cc5589b),
((.up 93 [89, 77, 125]), 0x1f62ec5989b),
((.up 93 [85, 77, 125]), 0x1f62ec5589b),
((.up 94 [93, 96, 90]), 0x1822f45d8b5),
((.up 94 [93, 96, 86]), 0x1822f45d8ad),
((.up 94 [93, 96, 126]), 0x1fa3045e8bb)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.up 94 [93, 90, 86]), 0x17a2ec5a8ad),
((.up 94 [93, 90, 126]), 0x1fa2f45d8b5),
((.up 94 [93, 90, 30]), 0x17a2ec5a83d),
((.up 94 [93, 86, 126]), 0x1fa2f45d8ad),
((.up 94 [96, 90, 86]), 0x1822f45a8ad),
((.up 94 [96, 90, 78]), 0x1822f45a89d),
((.up 94 [96, 90, 126]), 0x1fa3045e8b5),
((.up 94 [96, 90, 30]), 0x1822f45a83d),
((.up 94 [96, 86, 126]), 0x1fa3045e8ad),
((.up 94 [96, 86, 30]), 0x1822f45683d),
((.up 94 [96, 78, 126]), 0x1fa3045e89d),
((.up 94 [96, 126, 30]), 0x1fa3045e83d),
((.up 94 [90, 86, 78]), 0x17a2d45689d),
((.up 94 [90, 86, 126]), 0x1fa2f45a8ad),
((.up 94 [90, 126, 30]), 0x1fa2f45a83d),
((.low 94 [93, 90, 86, 78, 126, 30]), 0x3f05e8ba1682b04e03c),
((.low 94 [93, 96, 86, 78, 126, 30]), 0x3f0600bd1742b04e03c),
((.low 94 [93, 96, 90, 78, 126, 30]), 0x3f0600bd1742d04e03c),
((.up 95 [96, 93, 91]), 0x1822fc5d8b7),
((.up 95 [96, 93, 87]), 0x1822fc5d8af),
((.up 95 [96, 93, 127]), 0x1fe3045f8bb),
((.up 95 [96, 91, 87]), 0x1822fc5b8af),
((.up 95 [96, 91, 79]), 0x1822fc5b89f),
((.up 95 [96, 91, 127]), 0x1fe3045f8b7),
((.up 95 [96, 91, 31]), 0x1822fc5b83f),
((.up 95 [96, 87, 79]), 0x1822fc5789f),
((.up 95 [96, 87, 127]), 0x1fe3045f8af),
((.up 95 [96, 79, 127]), 0x1fe3045f89f),
((.up 95 [93, 91, 87]), 0x17e2ec5b8af),
((.up 95 [93, 91, 127]), 0x1fe2fc5d8b7),
((.up 95 [91, 87, 127]), 0x1fe2fc5b8af),
((.up 95 [91, 79, 127]), 0x1fe2fc5b89f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.up 95 [91, 127, 31]), 0x1fe2fc5b83f),
((.cycle [95, 96, 127, 128]), 0x2023fc608bf),
((.up 96 [95, 94, 32]), 0x1822fc5e841),
((.up 96 [88, 128, 32]), 0x20230458841),
((.low 96 [94, 92, 88, 80, 128, 32]), 0x400608bc1702c050040),
((.low 96 [95, 92, 88, 80, 128, 32]), 0x400608be1702c050040),
((.low 96 [95, 94, 88, 80, 128, 32]), 0x400608be1782c050040),
((.low 96 [95, 94, 92, 80, 128, 32]), 0x400608be1782e050040),
((.low 96 [95, 94, 92, 88, 80, 32]), 0x3045f0bc1702c050040),
((.low 96 [95, 94, 92, 88, 80, 128]), 0x400608be1782e0580a0),
((.up 97 [98, 113, 65]), 0x38c62883),
((.up 97 [99, 113, 65]), 0x38c63883),
((.up 97 [101, 113, 65]), 0x38c65883),
((.up 97 [105, 113, 65]), 0x38c69883),
((.up 97 [113, 65, 33]), 0x38c41843),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a0680c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x360680c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x3a06c0d019231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x3a06c0d019231862088),
((.up 102 [110, 118, 70]), 0x1da3746688d),
((.low 102 [101, 98, 110, 118, 70, 38]), 0x3b06e0cd1943104604c),
((.low 102 [101, 104, 98, 118, 70, 38]), 0x3b0680cd1943104604c),
((.low 102 [101, 104, 98, 110, 70, 38]), 0x370680cd1943104604c),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x3b06e0d019a3286204c),
((.up 103 [111, 119, 39]), 0x1de37c6784f),
((.low 103 [101, 99, 111, 119, 71, 39]), 0x3b86f0cf1943184704e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x378680cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x3b86f0d019e3286304e),
((.low 103 [104, 101, 99, 111, 119, 71]), 0x3b86f0d019e3286308e),
((.cycle [103, 111, 119, 127]), 0x1fe3bc6f8cf)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.up 104 [103, 102, 72]), 0x1a233c66891),
((.up 104 [103, 100, 72]), 0x1a233c64891),
((.up 104 [103, 112, 72]), 0x1c234467891),
((.up 104 [103, 120, 72]), 0x1e234467891),
((.up 104 [102, 100, 72]), 0x1a233464891),
((.up 104 [102, 112, 72]), 0x1c234466891),
((.up 104 [102, 120, 72]), 0x1e234466891),
((.up 104 [100, 112, 72]), 0x1c234464891),
((.up 104 [100, 120, 72]), 0x1e234464891),
((.up 104 [112, 120, 72]), 0x1e238468891),
((.up 106 [108, 110, 122]), 0x1ea3746c8d5),
((.up 106 [108, 110, 74]), 0x1ba3646a895),
((.up 106 [108, 122, 74]), 0x1ea3646a895),
((.up 106 [110, 122, 74]), 0x1ea3746a895),
((.low 106 [105, 110, 98, 122, 74, 42]), 0x7a0dc1aa34862094),
((.low 106 [105, 108, 98, 122, 74, 42]), 0x7a0d81aa34862094),
((.low 106 [105, 108, 110, 98, 74, 42]), 0x6e0d81aa34862094),
((.low 106 [105, 108, 110, 98, 122, 42]), 0x7a0dc1b0354690c4),
((.cycle [106, 108, 110, 112]), 0x1c23746c8d5),
((.cycle [106, 110, 122, 126]), 0x1fa3d46e8d5),
((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 112]), 0x1c23646b8d5),
((.up 108 [107, 106, 100]), 0x1b235c6a8c9),
((.up 108 [107, 106, 76]), 0x3646b8d5),
((.up 108 [106, 112, 100]), 0x1c23646a8c9),
((.up 108 [106, 112, 124]), 0x1f23846c8d5),
((.up 108 [106, 112, 76]), 0x3846c8d5),
((.up 108 [106, 112, 44]), 0x1c23646a859),
((.up 108 [106, 100, 124]), 0x1f23646a8c9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.up 108 [106, 100, 76]), 0x3646a8c9),
((.up 108 [106, 124, 76]), 0x3e46c8d5),
((.up 108 [106, 124, 44]), 0x1f23646a859),
((.up 108 [106, 76, 44]), 0x3646a859),
((.up 108 [112, 124, 76]), 0x3e4708d9),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 109 [110, 125, 77]), 0x1f63746d89b),
((.up 109 [111, 125, 77]), 0x1f637c6d89b),
((.low 109 [110, 111, 105, 101, 125, 45]), 0x3e86f0dc1b63486505a),
((.up 110 [109, 112, 106]), 0x1c23746d8d5),
((.up 110 [109, 106, 102]), 0x1ba36c6a8cd),
((.up 110 [109, 106, 126]), 0x1fa3746d8d5),
((.up 110 [112, 106, 102]), 0x1c23746a8cd),
((.up 110 [112, 106, 126]), 0x1fa3846e8d5),
((.up 110 [112, 106, 78]), 0x1c23746a89d),
((.up 110 [112, 106, 46]), 0x1c23746a85d),
((.up 110 [106, 102, 126]), 0x1fa3746a8cd),
((.up 110 [106, 102, 78]), 0x1ba3546689d),
((.up 110 [106, 102, 46]), 0x1ba3546685d),
((.up 110 [106, 126, 78]), 0x1fa3746a89d),
((.up 110 [106, 126, 46]), 0x1fa3746a85d),
((.up 110 [102, 126, 46]), 0x1fa3746685d),
((.low 110 [109, 112, 102, 126, 78, 46]), 0x3f0700dd1b43304e05c),
((.up 111 [112, 109, 107]), 0x1c237c6d8d7),
((.up 111 [112, 109, 103]), 0x1c237c6d8cf),
((.up 111 [112, 109, 127]), 0x1fe3846f8db),
((.up 111 [112, 107, 103]), 0x1c237c6b8cf),
((.up 111 [112, 107, 127]), 0x1fe3846f8d7),
((.up 111 [112, 107, 79]), 0x1c237c6b89f),
((.up 111 [112, 103, 127]), 0x1fe3846f8cf),
((.up 111 [112, 103, 79]), 0x1c237c6789f),
((.up 111 [112, 127, 79]), 0x1fe3846f89f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.up 111 [112, 127, 47]), 0x1fe3846f85f),
((.up 111 [112, 79, 47]), 0x1c237c4f85f),
((.up 111 [109, 107, 103]), 0x1be36c6b8cf),
((.up 111 [109, 103, 127]), 0x1fe37c6d8cf),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f),
((.up 111 [103, 127, 79]), 0x1fe37c6789f),
((.up 111 [103, 127, 47]), 0x1fe37c6785f),
((.low 111 [109, 107, 103, 127, 79, 47]), 0x3f86f8da1ac3384f05e),
((.low 111 [112, 107, 103, 127, 79, 47]), 0x3f8700df1ac3384f05e),
((.low 111 [112, 109, 107, 127, 79, 47]), 0x3f8700df1b43584f05e),
((.low 111 [112, 109, 107, 103, 79, 47]), 0x3806f8da1ac3384f05e),
((.low 111 [112, 109, 107, 103, 127, 47]), 0x3f8700df1b43586705e),
((.up 112 [111, 110, 128]), 0x2023846f8dd),
((.up 112 [111, 110, 48]), 0x1c237c6e861),
((.up 112 [111, 104, 128]), 0x2023846f8d1),
((.up 112 [111, 104, 48]), 0x1c237c68861),
((.up 112 [110, 128, 48]), 0x2023846e861),
((.up 112 [110, 80, 48]), 0x1c237450861),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x400708dc1b034050060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x400708de1b034050060),
((.low 112 [111, 110, 108, 128, 80, 48]), 0x400708de1b836050060),
((.low 112 [111, 110, 108, 104, 80, 48]), 0x3846f0dc1b034050060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x400708de1b836068060),
((.low 112 [111, 110, 108, 104, 128, 80]), 0x400708de1b8360680a0),
((.up 113 [114, 97, 49]), 0x39471863),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 116 [120, 124, 100]), 0x1f23c4748c9),
((.up 116 [120, 124, 84]), 0x1f23c4748a9),
((.up 116 [120, 124, 52]), 0x1f23c474869),
((.up 116 [120, 100, 84]), 0x1e23a4648a9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.up 116 [120, 100, 52]), 0x1e23a464869),
((.up 116 [120, 84, 52]), 0x1e23a454869),
((.up 116 [124, 100, 84]), 0x1f23a4648a9),
((.up 116 [124, 100, 52]), 0x1f23a464869),
((.up 116 [124, 84, 52]), 0x1f23a454869),
((.low 116 [115, 114, 124, 100, 84, 52]), 0x3e0748e61c832054068),
((.low 116 [115, 114, 120, 100, 84, 52]), 0x3c0748e61c832054068),
((.low 116 [115, 114, 120, 124, 84, 52]), 0x3e0780e91cc39054068),
((.low 116 [115, 114, 120, 124, 100, 52]), 0x3e0780e91cc39064068),
((.cycle [116, 120, 124, 128]), 0x2023e4788e9),
((.up 118 [120, 126, 102]), 0x1fa3c4768cd),
((.up 118 [120, 126, 86]), 0x1fa3c4768ad),
((.up 118 [120, 126, 54]), 0x1fa3c47686d),
((.up 118 [120, 102, 86]), 0x1e23b4668ad),
((.up 118 [120, 102, 54]), 0x1e23b46686d),
((.up 118 [126, 102, 54]), 0x1fa3b46686d),
((.up 118 [126, 86, 54]), 0x1fa3b45686d),
((.low 118 [117, 114, 126, 102, 86, 54]), 0x3f0768ea1c83305606c),
((.low 118 [117, 120, 114, 126, 86, 54]), 0x3f0780ed1d43905606c),
((.cycle [118, 120, 126, 128]), 0x2023f4788ed),
((.up 119 [120, 127, 103]), 0x1fe3c4778cf),
((.up 119 [120, 127, 87]), 0x1fe3c4778af),
((.up 119 [120, 127, 55]), 0x1fe3c47786f),
((.up 119 [120, 103, 87]), 0x1e23bc678af),
((.up 119 [120, 103, 55]), 0x1e23bc6786f),
((.up 119 [120, 87, 55]), 0x1e23bc5786f),
((.up 119 [127, 103, 87]), 0x1fe3bc678af),
((.up 119 [127, 103, 55]), 0x1fe3bc6786f),
((.up 119 [103, 87, 55]), 0x1de33c5786f),
((.low 119 [117, 115, 127, 103, 87, 55]), 0x3f8778ea1cc3385706e),
((.low 119 [120, 117, 115, 127, 87, 55]), 0x3f8780ef1d43985706e),
((.cycle [119, 120, 127, 128]), 0x2023fc788ef)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.up 120 [119, 118, 116]), 0x1e23bc768e9),
((.up 120 [119, 118, 128]), 0x2023c4778ed),
((.up 120 [119, 116, 56]), 0x1e23bc74871),
((.up 120 [119, 104, 56]), 0x1e23bc68871),
((.up 120 [118, 116, 128]), 0x2023c4768e9),
((.up 120 [118, 116, 56]), 0x1e23b474871),
((.up 120 [116, 128, 104]), 0x2023c4748d1),
((.up 120 [116, 128, 56]), 0x2023c474871),
((.up 120 [116, 104, 56]), 0x1e23a468871),
((.up 120 [116, 88, 56]), 0x1e23a458871),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x400788ec1d034058070),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x400788ee1d034058070),
((.low 120 [119, 118, 128, 104, 88, 56]), 0x400788ee1d834058070),
((.low 120 [119, 118, 116, 104, 88, 56]), 0x3c4770ec1d034058070),
((.low 120 [119, 118, 116, 128, 88, 56]), 0x400788ee1d83a058070),
((.low 120 [119, 118, 116, 128, 104, 88]), 0x400788ee1d83a0680b0),
((.up 122 [124, 126, 106]), 0x1fa3e47a8d5),
((.up 122 [124, 106, 90]), 0x1f23d46a8b5),
((.up 122 [124, 106, 58]), 0x1f23d46a875),
((.up 122 [126, 106, 90]), 0x1fa3d46a8b5),
((.up 122 [126, 106, 58]), 0x1fa3d46a875),
((.up 122 [106, 90, 58]), 0x1ea3545a875),
((.low 122 [121, 124, 126, 114, 90, 58]), 0x3f07c0f51e43905a074),
((.up 123 [124, 127, 107]), 0x1fe3e47b8d7),
((.up 123 [124, 127, 91]), 0x1fe3e47b8b7),
((.up 123 [124, 107, 91]), 0x1f23dc6b8b7),
((.up 123 [124, 91, 59]), 0x1f23dc5b877),
((.up 123 [127, 91, 59]), 0x1fe3dc5b877),
((.up 123 [107, 91, 59]), 0x1ee35c5b877),
((.low 123 [124, 121, 127, 115, 107, 59]), 0x3f87c0f71e43986b076),
((.up 124 [123, 122, 116]), 0x1f23dc7a8e9),
((.up 124 [123, 122, 60]), 0x1f23dc7a879)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.up 124 [123, 116, 60]), 0x1f23dc74879),
((.up 124 [122, 128, 116]), 0x2023e47a8e9),
((.up 124 [122, 116, 60]), 0x1f23d474879),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x4007c8f41d03605c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x4007c8f61d03605c078),
((.low 124 [123, 122, 116, 108, 92, 60]), 0x3e47b0f41d03605c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x4007c8f61e83605c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x4007c8f61e83a05c078),
((.low 124 [123, 122, 128, 116, 108, 92]), 0x4007c8f61e83a06c0b8),
((.up 125 [126, 127, 109]), 0x1fe3f47d8db),
((.up 125 [126, 127, 93]), 0x1fe3f47d8bb),
((.up 125 [126, 93, 61]), 0x1fa3ec5d87b),
((.up 125 [127, 109, 61]), 0x1fe3ec6d87b),
((.up 125 [127, 93, 61]), 0x1fe3ec5d87b),
((.low 125 [126, 121, 117, 109, 93, 61]), 0x3f07d8f21d43685d07a),
((.low 125 [126, 127, 121, 117, 93, 61]), 0x3f87e0fb1e43a85d07a),
((.cycle [125, 126, 127, 128]), 0x2023fc7e8fb),
((.up 126 [125, 122, 94]), 0x1fa3ec7a8bd),
((.up 126 [125, 110, 94]), 0x1fa3ec6e8bd),
((.up 126 [128, 110, 94]), 0x2023f46e8bd),
((.up 126 [128, 110, 62]), 0x2023f46e87d),
((.up 126 [122, 118, 94]), 0x1fa3d4768bd),
((.up 126 [122, 118, 62]), 0x1fa3d47687d),
((.up 126 [122, 110, 62]), 0x1fa3d46e87d),
((.up 126 [122, 94, 62]), 0x1fa3d45e87d),
((.up 126 [118, 110, 94]), 0x1fa3b46e8bd),
((.up 126 [110, 94, 62]), 0x1fa3745e87d),
((.low 126 [128, 122, 118, 110, 94, 62]), 0x4007e8f41d83705e07c),
((.low 126 [125, 128, 118, 110, 94, 62]), 0x4007e8fa1d83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0x4007e8fa1e83b05e07c),
((.up 127 [123, 119, 111]), 0x1fe3dc778df),
((.up 127 [123, 111, 63]), 0x1fe3dc6f87f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e),
((.low 127 [128, 125, 119, 111, 95, 63]), 0x4007f8fa1dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e),
((.low 127 [128, 125, 123, 119, 95, 63]), 0x4007f8fa1ec3b85f07e),
((.up 128 [127, 126, 124]), 0x2023fc7e8f9),
((.up 128 [127, 126, 120]), 0x2023fc7e8f1),
((.up 128 [127, 126, 112]), 0x2023fc7e8e1),
((.up 128 [127, 126, 96]), 0x2023fc7e8c1),
((.up 128 [127, 124, 120]), 0x2023fc7c8f1),
((.up 128 [127, 124, 112]), 0x2023fc7c8e1),
((.up 128 [127, 124, 96]), 0x2023fc7c8c1),
((.up 128 [127, 120, 112]), 0x2023fc788e1),
((.up 128 [127, 120, 96]), 0x2023fc788c1),
((.up 128 [127, 112, 96]), 0x2023fc708c1),
((.up 128 [126, 124, 120]), 0x2023f47c8f1),
((.up 128 [126, 124, 96]), 0x2023f47c8c1),
((.up 128 [126, 120, 112]), 0x2023f4788e1),
((.up 128 [126, 120, 96]), 0x2023f4788c1),
((.up 128 [126, 112, 96]), 0x2023f4708c1),
((.up 128 [124, 120, 112]), 0x2023e4788e1),
((.up 128 [124, 120, 96]), 0x2023e4788c1),
((.up 128 [124, 120, 64]), 0x2023e478881),
((.up 128 [124, 112, 96]), 0x2023e4708c1),
((.up 128 [124, 96, 64]), 0x2023e460881),
((.up 128 [120, 112, 96]), 0x2023c4708c1),
((.up 128 [120, 112, 64]), 0x2023c470881),
((.low 128 [127, 126, 120, 112, 96, 64]), 0x4047f0fc1e038060080),
((.low 128 [127, 126, 124, 112, 96, 64]), 0x4047f0fc1f038060080),
((.low 128 [127, 126, 124, 120, 112, 64]), 0x4047f0fc1f03c070080),
((.extra 10 [9, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a834c690cc194),
((.extra 20 [9, 10, 11, 17, 18, 19, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d41a6348660cb194),
((.extra 35 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.extra 37 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 51 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.dbl 9 0), 0xca814),
((.dbl 9 1), 0xca894),
((.dbl 10 0), 0xcb816),
((.dbl 10 1), 0xcb896),
((.dbl 11 0), 0xcc818),
((.dbl 17 0), 0xd2824),
((.dbl 17 1), 0xd28a4),
((.dbl 18 0), 0xd3826),
((.dbl 18 1), 0xd38a6),
((.dbl 19 0), 0xd4828),
((.dbl 19 1), 0xd48a8),
((.dbl 20 0), 0xd582a),
((.dbl 20 1), 0xd58aa),
((.dbl 21 0), 0xd682c),
((.dbl 21 1), 0xd68ac),
((.dbl 22 0), 0xd782e),
((.dbl 22 1), 0xd78ae),
((.dbl 24 0), 0xd9832),
((.dbl 24 1), 0xd98b2),
((.dbl 25 0), 0xda834),
((.dbl 25 1), 0xda8b4),
((.dbl 26 0), 0x1b7),
((.dbl 27 0), 0xdc838),
((.dbl 27 1), 0xdc8b8),
((.dbl 29 0), 0xde83c),
((.dbl 29 1), 0xde8bc),
((.dbl 30 1), 0xdf8be),
((.dbl 31 1), 0xe08c0),
((.dbl 33 1), 0xe28c4),
((.dbl 34 1), 0xe38c6)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.dbl 35 1), 0xe48c8),
((.dbl 36 1), 0xe58ca),
((.dbl 37 1), 0xe68cc),
((.dbl 38 0), 0xe784e),
((.dbl 38 1), 0xe78ce),
((.dbl 40 1), 0xe98d2),
((.dbl 41 0), 0x1d5),
((.dbl 42 1), 0xeb8d6),
((.dbl 43 0), 0xec858),
((.dbl 43 1), 0xec8d8),
((.dbl 45 0), 0xee85c),
((.dbl 46 0), 0xef85e),
((.dbl 47 0), 0xf0860),
((.dbl 47 1), 0xf08e0),
((.dbl 51 0), 0xf4868),
((.dbl 51 1), 0xf48e8),
((.dbl 53 0), 0xf686c),
((.dbl 53 1), 0xf68ec),
((.dbl 54 0), 0xf786e),
((.dbl 54 1), 0xf78ee),
((.dbl 55 0), 0xf8870),
((.dbl 55 1), 0xf88f0),
((.dbl 57 1), 0xfa8f4),
((.dbl 58 0), 0xfb876),
((.dbl 58 1), 0xfb8f6),
((.dbl 59 0), 0xfc878),
((.dbl 59 1), 0xfc8f8),
((.dbl 60 0), 0xfd87a),
((.dbl 60 1), 0xfd8fa),
((.dbl 61 0), 0xfe87c),
((.dbl 61 1), 0xfe8fc),
((.dbl 62 0), 0xff87e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows32 : List C6Projection.Row := [((.dbl 62 1), 0xff8fe),
((.dbl 63 0), 0x100880),
((.nth 11 17 31), 0xc114a10412819),
((.nth 11 18 31), 0xc114e10413819),
((.nth 11 19 31), 0xc115210414819),
((.nth 11 24 31), 0xc116610419819),
((.nth 11 31 35), 0xc918212420819),
((.nth 11 31 42), 0xd718215c20819),
((.nth 11 31 47), 0xe118218420819),
((.nth 11 31 51), 0xe91821a420819),
((.nth 11 31 53), 0xed1821b420819),
((.nth 11 31 54), 0xef1821bc20819),
((.nth 11 31 55), 0xf11821c420819),
((.nth 11 31 57), 0xf51821d420819),
((.nth 11 31 59), 0xf91821e420819),
((.nth 11 31 60), 0xfb1821ec20819),
((.nth 11 35 47), 0xe119218424819),
((.nth 11 35 55), 0xf11921c424819),
((.nth 11 35 59), 0xf91921e424819),
((.nth 11 47 55), 0xf11c21c430819),
((.nth 11 47 59), 0xf91c21e430819),
((.nth 11 55 59), 0xf91e21e438819),
((.nth 17 31 59), 0x7c8c114a1e420825),
((.nth 18 31 55), 0x788c114e1c420827),
((.nth 18 31 59), 0x7c8c114e1e420827),
((.nth 18 46 57), 0x7a8df14e1d42f827),
((.nth 19 31 47), 0x708c115218420829),
((.nth 19 31 55), 0x788c11521c420829),
((.nth 19 31 59), 0x7c8c11521e420829),
((.nth 24 31 55), 0x788c11661c420833),
((.nth 24 31 59), 0x7c8c11661e420833),
((.nth 25 31 55), 0x788c116a1c420835)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows32OK : C6Projection.checkRows cut rows32 = true := by decide +kernel
private def rows33 : List C6Projection.Row := [((.nth 29 47 55), 0x788e117a1c43083d),
((.nth 29 55 59), 0x7c8f117a1e43883d),
((.nth 30 55 59), 0x7c8f117e1e43883f),
((.nth 31 35 55), 0x788c91821c424841),
((.nth 31 45 55), 0x788dd1821c42e841),
((.nth 31 47 54), 0x778e11821bc30841),
((.nth 31 47 55), 0x788e11821c430841),
((.nth 31 47 59), 0x7c8e11821e430841),
((.nth 31 47 62), 0x7f8e11821fc30841),
((.nth 31 54 59), 0x7c8ef1821e437841),
((.nth 31 55 58), 0x7b8f11821dc38841),
((.nth 31 55 59), 0x7c8f11821e438841),
((.nth 31 55 60), 0x7d8f11821ec38841),
((.nth 31 59 60), 0x7d8f91821ec3c841),
((.nth 35 47 55), 0x788e11921c430849),
((.nth 35 47 61), 0x7e8e11921f430849),
((.nth 35 55 59), 0x7c8f11921e438849),
((.nth 46 47 55), 0x788e11be1c43085f),
((.nth 47 54 55), 0x788ef1c21c437861),
((.nth 47 55 57), 0x7a8f11c21d438861),
((.nth 47 55 59), 0x7c8f11c21e438861),
((.nth 47 55 60), 0x7d8f11c21ec38861),
((.nth 47 55 61), 0x7e8f11c21f438861),
((.nth 55 59 60), 0x7d8f91e21ec3c871),
((.nth 55 59 62), 0x7f8f91e21fc3c871),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b),
((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows33OK : C6Projection.checkRows cut rows33 = true := by decide +kernel
private def rows34 : List C6Projection.Row := [((.pair 19 0 35 0), 0x1902a024028),
((.pair 19 0 59 0), 0x1f02a03c028),
((.pair 21 0 32 1), 0x5602c),
((.pair 21 0 37 0), 0x1982b02602c),
((.pair 21 0 55 0), 0x1e02b03802c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 26 0 32 1), 0xb6),
((.pair 31 0 32 1), 0x60040),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 41 0), 0xd4),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 47 0), 0x70060),
((.pair 32 1 55 0), 0x78070),
((.pair 32 1 59 0), 0x7c078),
((.pair 32 1 61 0), 0x7e07c),
((.pair 32 1 62 0), 0x7f07e),
((.pair 35 0 59 0), 0x1f03203c048),
((.pair 37 0 41 0), 0x3506604c),
((.pair 37 0 55 0), 0x1e03303804c),
((.pair 37 0 61 0), 0x1f83303e04c),
((.hole 1), 0x81042004),
((.firstc true 0 1), 0x295205),
((.hole 2), 0x81843006),
((.incc true 1 2 2), 0x150295a07),
((.hole 4), 0x8284500a),
((.incc true 2 3 4), 0x155aa0a0b),
((.stayc true 3 3), 0x2b5557),
((.hole 8), 0x84849012),
((.incc true 4 4 8), 0x1602b5a13)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows34OK : C6Projection.checkRows cut rows34 = true := by decide +kernel
private def rows35 : List C6Projection.Row := [((.stayc true 5 4), 0x2ca581),
((.stayc true 6 4), 0x2d4595),
((.stayc true 7 4), 0x2de5a9),
((.hole 16), 0x88851022),
((.incc true 8 5 16), 0x174adea23),
((.stayc true 9 5), 0x2f35d3),
((.stayc true 10 5), 0x2fd5e7),
((.stayc true 11 5), 0x3075fb),
((.stayc true 12 5), 0x31160f),
((.stayc true 13 5), 0x31b623),
((.hole 28), 0x8e85d03a),
((.incc true 14 6 28), 0x19331ba3b),
((.stayc true 15 6), 0x33064d),
((.stayc true 16 6), 0x33a661),
((.stayc true 17 6), 0x344675),
((.stayc true 18 6), 0x34e689),
((.stayc true 19 6), 0x35869d),
((.stayc true 20 6), 0x3626b1),
((.stayc true 21 6), 0x36c6c5),
((.hole 44), 0x9686d05a),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 7), 0x3816ef),
((.hole 49), 0x99072064),
((.incc true 24 8 49), 0x1c6381a65),
((.stayc true 25 8), 0x396719),
((.hole 52), 0x9a87506a),
((.incc true 26 9 52), 0x1d0b96a6b),
((.stayc true 27 9), 0x3ab743),
((.hole 56), 0x9c879072),
((.incc true 28 10 56), 0x1db3aba73),
((.stayc true 29 10), 0x3c076d),
((.stayc true 30 10), 0x3ca781)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows35OK : C6Projection.checkRows cut rows35 = true := by decide +kernel
private def rows36 : List C6Projection.Row := [((.stayc true 31 10), 0x3d4795),
((.capc true), 0x7a9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows36OK : C6Projection.checkRows cut rows36 = true := by decide +kernel
private def rows : List C6Projection.Row := (((((rows0 ++ rows1) ++ (rows2 ++ rows3)) ++ ((rows4 ++ rows5) ++ (rows6 ++ (rows7 ++ rows8)))) ++ (((rows9 ++ rows10) ++ (rows11 ++ rows12)) ++ ((rows13 ++ rows14) ++ (rows15 ++ (rows16 ++ rows17))))) ++ ((((rows18 ++ rows19) ++ (rows20 ++ rows21)) ++ ((rows22 ++ rows23) ++ (rows24 ++ (rows25 ++ rows26)))) ++ (((rows27 ++ rows28) ++ (rows29 ++ (rows30 ++ rows31))) ++ ((rows32 ++ rows33) ++ (rows34 ++ (rows35 ++ rows36))))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((((rows0 ++ rows1) ++ (rows2 ++ rows3)) ++ ((rows4 ++ rows5) ++ (rows6 ++ (rows7 ++ rows8)))) ++ (((rows9 ++ rows10) ++ (rows11 ++ rows12)) ++ ((rows13 ++ rows14) ++ (rows15 ++ (rows16 ++ rows17))))) ((((rows18 ++ rows19) ++ (rows20 ++ rows21)) ++ ((rows22 ++ rows23) ++ (rows24 ++ (rows25 ++ rows26)))) ++ (((rows27 ++ rows28) ++ (rows29 ++ (rows30 ++ rows31))) ++ ((rows32 ++ rows33) ++ (rows34 ++ (rows35 ++ rows36))))) (C6Projection.checkJoin cut (((rows0 ++ rows1) ++ (rows2 ++ rows3)) ++ ((rows4 ++ rows5) ++ (rows6 ++ (rows7 ++ rows8)))) (((rows9 ++ rows10) ++ (rows11 ++ rows12)) ++ ((rows13 ++ rows14) ++ (rows15 ++ (rows16 ++ rows17)))) (C6Projection.checkJoin cut ((rows0 ++ rows1) ++ (rows2 ++ rows3)) ((rows4 ++ rows5) ++ (rows6 ++ (rows7 ++ rows8))) (C6Projection.checkJoin cut (rows0 ++ rows1) (rows2 ++ rows3) (C6Projection.checkJoin cut rows0 rows1 rows0OK rows1OK) (C6Projection.checkJoin cut rows2 rows3 rows2OK rows3OK)) (C6Projection.checkJoin cut (rows4 ++ rows5) (rows6 ++ (rows7 ++ rows8)) (C6Projection.checkJoin cut rows4 rows5 rows4OK rows5OK) (C6Projection.checkJoin cut rows6 (rows7 ++ rows8) rows6OK (C6Projection.checkJoin cut rows7 rows8 rows7OK rows8OK)))) (C6Projection.checkJoin cut ((rows9 ++ rows10) ++ (rows11 ++ rows12)) ((rows13 ++ rows14) ++ (rows15 ++ (rows16 ++ rows17))) (C6Projection.checkJoin cut (rows9 ++ rows10) (rows11 ++ rows12) (C6Projection.checkJoin cut rows9 rows10 rows9OK rows10OK) (C6Projection.checkJoin cut rows11 rows12 rows11OK rows12OK)) (C6Projection.checkJoin cut (rows13 ++ rows14) (rows15 ++ (rows16 ++ rows17)) (C6Projection.checkJoin cut rows13 rows14 rows13OK rows14OK) (C6Projection.checkJoin cut rows15 (rows16 ++ rows17) rows15OK (C6Projection.checkJoin cut rows16 rows17 rows16OK rows17OK))))) (C6Projection.checkJoin cut (((rows18 ++ rows19) ++ (rows20 ++ rows21)) ++ ((rows22 ++ rows23) ++ (rows24 ++ (rows25 ++ rows26)))) (((rows27 ++ rows28) ++ (rows29 ++ (rows30 ++ rows31))) ++ ((rows32 ++ rows33) ++ (rows34 ++ (rows35 ++ rows36)))) (C6Projection.checkJoin cut ((rows18 ++ rows19) ++ (rows20 ++ rows21)) ((rows22 ++ rows23) ++ (rows24 ++ (rows25 ++ rows26))) (C6Projection.checkJoin cut (rows18 ++ rows19) (rows20 ++ rows21) (C6Projection.checkJoin cut rows18 rows19 rows18OK rows19OK) (C6Projection.checkJoin cut rows20 rows21 rows20OK rows21OK)) (C6Projection.checkJoin cut (rows22 ++ rows23) (rows24 ++ (rows25 ++ rows26)) (C6Projection.checkJoin cut rows22 rows23 rows22OK rows23OK) (C6Projection.checkJoin cut rows24 (rows25 ++ rows26) rows24OK (C6Projection.checkJoin cut rows25 rows26 rows25OK rows26OK)))) (C6Projection.checkJoin cut ((rows27 ++ rows28) ++ (rows29 ++ (rows30 ++ rows31))) ((rows32 ++ rows33) ++ (rows34 ++ (rows35 ++ rows36))) (C6Projection.checkJoin cut (rows27 ++ rows28) (rows29 ++ (rows30 ++ rows31)) (C6Projection.checkJoin cut rows27 rows28 rows27OK rows28OK) (C6Projection.checkJoin cut rows29 (rows30 ++ rows31) rows29OK (C6Projection.checkJoin cut rows30 rows31 rows30OK rows31OK))) (C6Projection.checkJoin cut (rows32 ++ rows33) (rows34 ++ (rows35 ++ rows36)) (C6Projection.checkJoin cut rows32 rows33 rows32OK rows33OK) (C6Projection.checkJoin cut rows34 (rows35 ++ rows36) rows34OK (C6Projection.checkJoin cut rows35 rows36 rows35OK rows36OK))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rowsWords : rows.map Prod.snd = rootWords := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem close {p : Wedge.Path} {w d : List Nat} (hs : Wedge.Sheet p 6 w d) (hc : Higher.crossings p = 6)
    (sub : C6Projection.root ⊆ d) (hf : ∀ k, cut.testBit k = true → Higher.Six.model p d w (k/2) ≠ (k%2 == 0)) : False := by
  have r := C6Projection.rowsSound hs hc sub cut rows rowsOK hf
  rw [rowsWords] at r
  have claims : Replay.Claims (Higher.Six.model p d w) store :=
    C6Projection.mkClaims 11 rootWords (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 6 16 good prog cert
  simp at hi
end Case0

end C6R7Projected
open C6R7Projected
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h42 h27 h76 h97
  have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = false := Bool.eq_false_iff.mpr (fun e => h42 ((C6Projection.modelSeenZ z d' w' 42 (by decide)).mp e))
  have m27 : Higher.Six.model (C6Projection.ofZ z) d' w' 27 = false := Bool.eq_false_iff.mpr (fun e => h27 ((C6Projection.modelSeenZ z d' w' 27 (by decide)).mp e))
  have m76 : Higher.Six.model (C6Projection.ofZ z) d' w' 76 = true := (C6Projection.modelSeenZ z d' w' 76 (by decide)).mpr h76
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  apply Case0.close hs hc sub
  intro k hk
  change (0x8000000000200000000000000001000000040000000000000 : Nat).testBit k = true at hk
  rw [show (0x8000000000200000000000000001000000040000000000000 : Nat) = (2^84) ||| ((2^54) ||| ((2^153) ||| ((2^195)))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl <;> simp [m42,m27,m76,m97]
