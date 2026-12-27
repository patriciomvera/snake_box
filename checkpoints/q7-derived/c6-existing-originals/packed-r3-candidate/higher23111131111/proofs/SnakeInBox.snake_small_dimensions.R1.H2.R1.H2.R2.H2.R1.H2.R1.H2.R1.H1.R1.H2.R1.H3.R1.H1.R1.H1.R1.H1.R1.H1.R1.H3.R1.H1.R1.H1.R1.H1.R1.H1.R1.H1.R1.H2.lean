import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
namespace C6R7Literal
def rootWords : List Nat := [0x40803004,0x5406805,0x940a805,0x1140a805,0x11412805,0x11c0b807,0x4182302602c03804007,0x4807,0x12404807,0x4805,0xa404805,0x14809,0x24809,0x44809,0x13406805,0x1341680d,0x4680d,0xbc07807,0x13c07807,0xbc0f80f,0x13c0f80f,0x13c1780f,0x4384704e05c07807806,0x4780f,0x87903,0x780d,0x1080f,0x1880f,0x6809,0x1080d,0x1880d,0x10809,0x18809,0x28809,0x18821,0x28821,0x4402803004003806008,0x50821,0x58831,0x68851,0x740a805,0xd40e815,0xd40a805,0x2541a815,0x8a0940680700a804,0x8a903,0xf817,0xb807,0x2b817,0x4b817,0x1c817,0x2640b815,0x26410815,0x4604c0580700800a008,0x4604c0580700800b008,0x4604c0580700580a008,0x4604c0580700800b014,0x4604c0580400580a008,0x4604c0380400580a008,0x4602c0380400580a008,0x8c907,0x8c911,0xf81d,0x1d81d,0x2d81d,0x2d83b,0x11a0b40e80f01c,0x4e81d,0x4f81f,0x5d83b,0x6d85b,0x8d903,0x740a80d,0xf40e815,0x1740e815,0x23c2782f03e04007c0b00e,0x8f919,0x1081f,0x1081d,0x20821,0x30821,0x18420821,0x6a0b414825,0x5a0a412805,0x6a0a412805,0xca0d414825,0x14a0d414825,0xca0d416825,0x14a0d416825,0x490520640680b012804,0x490520640580a012804,0x92903,0xbc14827,0xa413807,0x19c14827,0x29c14827,0xbc13807,0x19c17827,0x29c17827,0x4985306605c0a013806,0x93903,0x1520c414825,0x1521a414825,0x2502a0340380600a412008,0x2502a0340380600a413008,0x2502a03403005209812008,0x2502a01c03005209812008,0x2501a01c03005209812008,0x94911,0x94919,0x760bc1682b,0x1560ec1682b,0x1561ac1682b,0x1561ac1782b,0x950aa0d40e81702b,0xda0b41580d,0x2582b03603c0600b41200c,0x2582b03603c05a0a81200c,0x2582b03603c0600b415024,0xe21b41882d,0x96919,0x96929,0x25c2b83703e05e0a81300e,0x25c2b83703e0600bc1300e,0x25c2b83703e0600bc1500e,0x97919,0x97929,0xc41782d,0xc417829,0x1041882f,0x1c41882f,0xc416829,0x1041882d,0x1c41882d,0x10418829,0x1c418829,0x1c420831,0xec1a833,0x1cc1a833,0x990b20e40e81a033,0x7a0d419815,0x6a0cc12815,0x7a0d412815,0xea0f41a815,0x16a1d41e835,0xea0d412815,0x16a0d412815,0x16a1d41a825,0x16a1d41a815,0x2682d03a03c0700d412014,0x2682d03a03806a0c812014,0x2682d03a03c0700d419014,0x2682d03a03c0700d419024,0x9a919,0x2dc1f839,0xfc19817,0x2dc1f833,0x2dc19817,0xfc13817,0x1dc1f827,0x2dc1f827,0x1dc1f817,0x2dc1f817,0x2dc3b83f,0x1dc13817,0x2dc3b827,0x2dc3b817,0x4d85b07607c0e013016,0x4d85b07607c0e019016,0x4d85b03e0700c813016,0x4d83b03e0700c813016,0x1fc3b83f,0x9b919,0x9b929,0x1c835,0x20839,0x1c829,0x3c839,0x5c839,0xf20e41a829,0xf41d82b,0x1ec1e83b,0x1ec1d82b,0xfa1041e83b,0x7a0ec1a82d,0xfa0f41d835,0x820f41a82d,0xfa1041e835,0x17a1041e835,0xfa1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0xfa0f41a81d,0x17a1f41e835,0x1021f42083d,0x1822f42083d,0x1041f82f,0x1fc2083f,0x2fc2083f,0xfc1d82f,0x1fc1f83b,0x1fc1f82f,0x2fc1f82f,0x1fc1f81f,0x2fc3f83f,0x1822fc2083f,0x1821041f83d,0x1822042083f,0x280300400410780e018020,0x2803004004107c0e018020,0x2803004004107c0f01c020,0x2803004004107c0f01c030,0x2803002083e0780e018020,0x2802002083e0780e018020,0xa0911,0xa0919,0xa0929,0xa092d,0xa0935,0xa0937,0xca13424845,0x9a12422805,0x1440c813022804,0x1440c812022804,0xa2903,0xae13c24847,0xce13c24847,0x9e12423807,0xce15c24847,0xae12423807,0xce12423807,0xae13c23807,0xa30660ac13823806,0xa3903,0xd212423845,0x1921a424847,0x1921a424845,0x290320340580a012422008,0x290320340580a012423008,0x2903202c05009211822008,0x2901a02c05009211822008,0xa4919,0xa4929,0xa4941,0xb613c2684b,0xd613c2684b,0xda13425845,0x9a12c2280d,0xda17426845,0xba1342280d,0x2983303605c0a01342200c,0x2983303605c0a01342500c,0x2983302e05009a1282200c,0x2983303605c0a013425044,0xa6919,0xa6929,0xbe13c25847,0xde13c25847,0xde17c2784b,0xde17c27847,0xbe13c2380f,0x19e17c27847,0x29c3383705e0a013c2300e,0x29c3383705e0a013c2500e,0x29c3382f05009e1282300e,0xfe1bc2f84f,0xa7919,0xa7929,0xa7949,0x14427849,0x1842884f,0x1c42884f,0x14426849,0x1842884d,0x1c42884d,0x18428849,0x1c428849,0x1c430851,0xe616c2b853,0x2a41c82d053,0x2a41c82b053,0x2a41682b053,0xa9903,0xa991b,0xa992b,0x1ae1dc2c857,0x1ae17c2b847,0x1ae1dc2b847,0x1ae15c23817,0x2ac3583b05e0b015c23016,0x2ac3583b05e0b015c29016,0x2ac3582f0580ae14823016,0x2ac1d82f0580ae14823016,0x1be35c2f857,0xab919,0xab929,0xab92d,0xab937,0xab941,0xab949,0xab94d,0xab94f,0xf21842c857,0x1842c857,0x1642b849,0x1e42c857,0x1842c849,0x1e430859,0x1e42c849,0x17c2e85b,0x1742d853,0x16c2984b,0x1ec2d853,0x2b43683d05e0b816c2904a,0xfa1842e84d,0xc21742681d,0x1ba1842e84d,0xfa1842e81d,0x1ba1f43085d,0x1ba1f42e84d,0x5706e07c0ba1682601c,0x1021f43085d,0xae903,0xc217c2d84f,0xfe1842f85b,0xc217c2b84f,0xfe1842f857,0x1be1842f857,0xfe1842f84f,0xc217c2781f,0x1be1842f84f,0xfe1842f81f,0x1be1fc3085f,0xfe17c2b84f,0x1be17c2b84f,0x1be1fc2f857,0x2bc3783f05f0b41582701e,0x1021fc3085f,0xaf903,0x1021842f85d,0x2c0380400610b816028020,0x2c0380400610bc16028020,0x2c0380400610bc17028020,0x2c0380400610bc1702c020,0x2c03803085e0b816028020,0x2c0380400610bc1702c050,0x2c02003085e0b816028020,0xb0911,0xb0919,0xb091f,0xb0929,0xb092d,0xb092f,0xb0935,0xb0937,0xb0941,0xb0949,0xb094d,0xb094f,0xb0957,0xb095b,0x33865,0x35867,0x39867,0x3986b,0x1620e41a833064,0xb1903,0xb191b,0xb1953,0x1d436865,0x1b432845,0x1d432845,0x1d432825,0x19422825,0x1bc33847,0x5983b06e0d019c23026,0xb3907,0xf21c434867,0xf21a433849,0xd219c24829,0xf21c434865,0xe21a432849,0xf21a432849,0xd219424829,0xf21c434849,0xf21c434829,0x1d21e438869,0xe21a424829,0x1d21c434849,0x1d21c434829,0xf21a424829,0x1d21e434849,0x1d21e434829,0x1d21a424829,0x1bc3686b,0x1ec3686b,0x1bc3584b,0x1ec3584b,0x1ac2582b,0x5a83d06e0d81ac2502a,0xe21b43584d,0xfa1b43584d,0xfa1c43684d,0xfa1c43682d,0x1da1f43886d,0xe21b42682d,0x1da1c43684d,0x1da1c43682d,0xfa1b42682d,0x1da1f43684d,0x1da1b42682d,0xfe1c43784f,0xfe1c43782f,0x1de1fc3886f,0xe21bc2782f,0x1de1c43784f,0x1de1c43782f,0xfe1bc3584f,0xfe1bc3582f,0xfe1bc3384f,0xde19c2782f,0xfe1bc2782f,0x1de1fc3784f,0x1de1fc3782f,0x1de1bc2782f,0x2dc3b83806f0d41982702e,0x1021fc3886f,0x1e23bc3886f,0xb7933,0x2e03c0400710d81a028030,0x2e03c0400710dc1a028030,0x2e03c0400710dc1b028030,0x2e03c03886e0d81a028030,0x2e03c0400710dc1b034030,0x2e03c0400710dc1b034050,0x2e02003886e0d81a028030,0xb8919,0xb8929,0xb892d,0xb8941,0xb8949,0xb8961,0x1ec3a873,0x1d439853,0x1d439833,0x1ec39853,0x1cc29833,0x5c83d0760e81cc29032,0xfa1e43a873,0xf21d439835,0xfa1e43a835,0x1ea1f43c875,0xf21d432835,0x1ea1e43a835,0x1ea1f43a835,0x5d07a07c0ea1c832034,0x1021f43c875,0xba903,0xba963,0x1e43b873,0xfe1e43b857,0x1fc3c877,0x1e43b867,0x1e43b857,0x3dc3c877,0x1fc3b873,0x1dc39857,0x1fc3b867,0x1fc3b857,0x1dc33857,0x3dc3b857,0xf21dc3a869,0x1f22043c869,0x2f03e0400790e81a02c038,0x2f03e0400790ec1a02c038,0x2f03e03c8760e81a02c038,0x2f03e0400790ec1d02c038,0x2f03e0400790ec1d034038,0x2f02003c8760e81a02c038,0xbc911,0xbc919,0xbc91f,0xbc929,0xbc92d,0xbc92f,0xbc935,0xbc937,0xbc941,0xbc949,0xbc94d,0xbc94f,0xbc957,0xbc961,0xbc96b,0xbc971,0xbc973,0xfe1f43d873,0xfe1f43d86b,0xfe1f43d85b,0xfe1f43d83b,0x1f61f43d86b,0x1f61f43d83b,0xfe1ec3585b,0x1f61fc3d86b,0x1f61fc3d83b,0x2f43e83f07b0e41a82d03a,0xbd953,0xfa1ec3a86d,0xfa1ec3a85d,0xfa1ec3a83d,0xfa1ec3685d,0xfa1ec3683d,0xfa1d43685d,0xfa1d43683d,0x2f83f04007d0e81b02e03c,0x2f83f04007d0f41b02e03c,0x2f83f04007d0f41d02e03c,0x2f83f04007d0f41d03603c,0x2f83f04007d0f41d03605c,0xbe919,0xbe941,0xbe961,0xbe971,0xbe979,0xfe1ec3b86f,0x2fc3f83f87a0ec1b82f03e,0x2fc3f84007f0ec1b82f03e,0x2fc3f84007f0f41d82f03e,0x2fc3f84007f0f41d83703e,0x2fc3f84007f0f41d83705e,0xbf919,0xbf929,0xbf941,0xbf957,0xbf961,0xbf971,0xbf979,0xbf97d,0x1021fc3e879,0x1021fc3e871,0x1021fc3e861,0x1021fc3e841,0x1021fc3c871,0x1021fc3c861,0x1021fc3c841,0x1021fc38861,0x1021fc38841,0x1021fc30841,0x1021f43c871,0x1021f43c861,0x1021f43c841,0x1021f438861,0x1021f438841,0x1021f430841,0x2022043e861,0x1021e438861,0x1021e438841,0x2022043c871,0x1021e430841,0x2022043c861,0x1021c430841,0x20220438861,0x20220430841,0x2a44c889,0x3244c889,0x32454889,0xc815026044808,0x2b44e88d,0x3345688d,0xcc1582704680c,0x2bc4f88f,0x33c4f88f,0x33c5788f,0x4788d,0x47889,0x5088f,0x5888f,0x6888f,0x46889,0x5088d,0x5888d,0x6888d,0x50889,0x58889,0x68889,0x588a1,0x688a1,0x688b1,0x680b014023846088,0x2744c895,0x2d44c895,0x2d44e895,0x2d44a815,0xb41382604a814,0x3644c895,0x3d45a895,0x1ae27c4c897,0x1ae2dc4c897,0xd616c2784b816,0xd616c2604b816,0xb613c2604b816,0x1ee35c5b897,0x2644b895,0x2844c897,0x2644b889,0x2e44c897,0x2844c895,0x2644a889,0x2e44c895,0x36450899,0x3644c889,0x3645c899,0x3605c0a01322584a088,0x4f89d,0x5d89d,0x6d89d,0x5d89f,0x6d89f,0x6d8bb,0x1b42e84f09c,0x2844e895,0x2744a88d,0x2f44e895,0x3744e895,0x3744e88d,0x3745e89d,0x3705e0a013a2504601c,0x2844f897,0x27c4b88f,0x2fc4f897,0x37c4f897,0x2fc4f88f,0x37c4f88f,0x37c5f89f,0x3785f0a013e2584701e,0x3045089f,0x3845089f,0x3045089d,0x3845089d,0x30450899,0x38450899,0x384608a1,0x16a2b4548a5,0x15a2a452825,0x16a2a452825,0x16a2b452825,0x1682b052824,0x1722d4548a5,0x16e2bc548a7,0x15e2a453827,0x16c2b853826,0x16c2a053826,0x1d22e4548a7,0x1722a444829,0x1d22e454829,0x1d22a444829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a0580a914c29044028,0x3a05c0b015229852028,0x2e0580a914c29044028,0x3a05c0b015229852088,0x1762bc568ab,0x15e2b45582b,0x1742b05582a,0x1742b8560ab,0x17a2b4558a5,0x1da2f4568ab,0x1da2b45588d,0x17a2b45288d,0x1da2f4568a5,0x1da2b45288d,0x1da2f45688d,0x1da2b44682d,0x3b05e0b015a2904602c,0x3b05e0b015a2a84602c,0x3b0580ad1542904602c,0x3b05e0b015a2a85202c,0x2f0580ad1542904602c,0x17e2bc558a7,0x1de2bc558a7,0x1de2bc5388f,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x3b85f0b015e2a85302e,0x2f8580af1542984702e,0x1822fc588af,0x2c4578ad,0x2c4578a9,0x304588af,0x3c4588af,0x2c4568a9,0x304588ad,0x3c4588ad,0x304588a9,0x3c4588a9,0x3c4608b1,0x1742d859832,0x1742d85a0b3,0x1722d459895,0x17a2e45a895,0x1722d44a835,0x1ea2e45a835,0x17a2d452895,0x1ea2f45a8a5,0x17a2d44a835,0x1ea2f45a835,0x3d05e0b51642904a034,0x3d05e0b816a2c84a034,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x1822f45c8b5,0x2e45b8a7,0x2e45b897,0x3dc5c8b7,0x2dc59897,0x3dc5b8b3,0x2fc5b8a7,0x2fc5b897,0x3dc5f8b7,0x2dc53897,0x3dc5b8a7,0x3dc5b897,0x1822fc5c8b7,0x1822e45b8b5,0x1722dc5a8a9,0x1f22e45b8b5,0x1822e45b8a9,0x1f23045c8b7,0x1f22e45b8a9,0x1f22e45b899,0x1822e45a8a9,0x1822e45a899,0x1f23045c8b5,0x1722d454899,0x1f22e45a8a9,0x1f22e45a899,0x1822e454899,0x1f23045c8a9,0x1f23045c899,0x1f22e454899,0x3e05c8b61682a04c038,0x3005c8b61682a04c038,0x2fc5e8bb,0x2f45d8b3,0x2f45d8ab,0x3ec5e8bb,0x2fc5d8b3,0x2fc5d8ab,0x3ec5f8bb,0x3ec5d8ab,0x1822f45d8b5,0x1822f45d8ad,0x1fa3045e8bb,0x1822f45d83d,0x17a2ec5a8ad,0x1fa2f45d8b5,0x1822f45a8ad,0x1822f45a89d,0x1fa3045e8b5,0x1822f45a83d,0x1822f45689d,0x1fa3045e8ad,0x1fa3045e89d,0x1fa3045e83d,0x1fa2f45a83d,0x3f05e8ba1682b04e03c,0x1822fc5d8b7,0x1822fc5d8af,0x1fe3045f8bb,0x1822fc5d83f,0x1822fc5b89f,0x1fe3045f8b7,0x1822fc5789f,0x1fe3045f8af,0x1822fc5783f,0x1fe3045f89f,0x1822fc4f83f,0x1fe3045f83f,0x17e2ec5b8af,0x1fe2fc5d8af,0x1fe2fc5789f,0x1fe2fc5783f,0x3f85f8ba16c2b84f03e,0x2023fc608bf,0x400608bc1702c050040,0x400608be1702c050040,0x400608be1782c050040,0x400608be1782e050040,0x400608be1782e058040,0x3045f0bc1702c050040,0x400608be1782e0580a0,0x1d236464849,0x1d232444849,0xe81b032444048,0xe81a032444048,0xd81a032444048,0xe81b034064848,0xe81b034064888,0xec1b83344604c,0xec1a03344604c,0xdc1a03344604c,0xec1b83406684c,0xec1b83406688c,0x1de37c6788f,0x1de37c6784f,0xee1bc33c4704e,0xee1a033c4704e,0xde1a033c4704e,0xee1bc3406784e,0xee1bc3406788e,0x1fe3bc6f8cf,0x344678cd,0x344678c9,0x384688cf,0x3c4688cf,0x344668c9,0x384688cd,0x3c4688cd,0x384688c9,0x3c4688c9,0x3c4708d1,0x3d46e8d9,0x3d46c895,0x3d46e895,0x3d06e094,0x3d06c094,0x3706c094,0x3d06e0d8,0x3846e8d9,0x3e47a8d9,0x3f47a8dd,0x1ee37c6c8d7,0x1be3646b897,0x1be3646b857,0x1ee3646b897,0x1ee3646b857,0x1ee37c6b897,0x1ee37c6b857,0x1be35c4b857,0x1ee35c4b857,0xf61bc35c4b056,0xf61b035c4b056,0xde1b035c4b056,0xf61bc3606b856,0xf61bc3606b896,0x1fe3dc6f8d7,0x3846c8d7,0x3646b8c9,0x3e46c8d7,0x3646b899,0x1f23646b8c9,0x3846c8c9,0x3e4708d9,0x3846c899,0x3e46c8c9,0x36464899,0x3e46c899,0x1f236464899,0x3e0700d91ac3204c058,0x37c6e8db,0x3ec6e8db,0x3ec6f8db,0xfa1bc3706d85a,0x3846e8db,0x3746d8cd,0x3f46e8db,0x3846e8cd,0x3f4708dd,0x3846e89d,0x3846e85d,0x3f46e8cd,0x3746689d,0x3746685d,0x3f46e89d,0x3f46e85d,0x3f0700dd1b43304e05c,0x1c237c6d8d7,0x1c237c6d8cf,0x1fe3846f8db,0x1c237c6b8cf,0x1fe3846f8d7,0x1c237c6b89f,0x1c237c6b85f,0x1fe3846f8cf,0x1c237c6789f,0x1c237c6785f,0x1fe3846f89f,0x1fe3846f85f,0x1c237c4f85f,0x1be36c6b8cf,0x1fe37c6d8d7,0x1fe37c6d8cf,0x1fe37c6b8cf,0x1be35c6789f,0x1fe37c6b89f,0x1fe37c6b85f,0x1fe37c6785f,0x3f8700df1b43384f05e,0x3f8700df1b43584f05e,0x3806f8da1ac3384f05e,0x1c237c6e8d1,0x2023846f8dd,0x1c237c6e8a1,0x1c237c6e861,0x2023846f8d9,0x1c237c6c8a1,0x1c237c6c861,0x1c237c68861,0x2023846f861,0x1c237c50861,0x2023846e8d1,0x1c237468861,0x2023846e8a1,0x2023846e861,0x1c237450861,0x2023846c8a1,0x400708dc1b034050060,0x400708de1b034050060,0x400708de1b834050060,0x400708de1b836050060,0x3846f0dc1b034050060,0x400708de1b836068060,0x400708de1b8360680a0,0x1f23c4748c9,0x1f23c4748a9,0x1f23c474869,0x1e23a4648a9,0x1e23a464869,0x1e23a454869,0x1f23a4648a9,0x1f23a464869,0x1f23a454869,0x1d232454869,0xf81d232054068,0xf01d232054068,0xf81e03a454068,0xf81e03a464068,0x1fa3c4768cd,0x1fa3c4768ad,0x1fa3c47686d,0x1e23b4668ad,0x1e23b46686d,0x1e23b45686d,0x1fa3b46686d,0x1fa3b45686d,0xfc1da3305606c,0xfc1e03b45606c,0xfc1e03b46606c,0x2023f4788ed,0x1fe3c4778cf,0x1fe3c4778af,0x1fe3c47786f,0x1e23bc678af,0x1e23bc6786f,0x1e23bc5786f,0x1fe3bc678af,0x1fe3bc6786f,0x1de33c5786f,0xfe1de3385706e,0xfe1e03bc5706e,0xfe1e03bc6706e,0x2023fc788ef,0x1e23bc768e9,0x2023c4778e9,0x1e23bc74871,0x2023c4768e9,0x2023c4768b1,0x2023c476871,0x2023c4748d1,0x2023c474871,0x2023c468871,0x400788ec1d034058070,0x400788ee1d034058070,0x400788ee1d834058070,0x3c4770ec1d034058070,0x400788ee1d83a058070,0x400788ee1d83a0680b0,0x3f47c8f5,0x3e47a8b5,0x3e47a875,0x3f47a8b5,0x3f47a875,0x3d45a875,0xfc1f03d45a074,0x1fe3e47b8d7,0x1fe3e47b8b7,0x1f23dc6b8b7,0x1f23dc6b877,0x1fe3dc6b8b7,0x1fe3dc6b877,0x1ee35c5b877,0xfe1ee3585b076,0xfe1f03dc5b076,0x2023e47b8f5,0x1f23dc7a8e9,0x1f23dc7a8b9,0x1f23dc7a879,0x2023e47b8e9,0x2023e47b879,0x1f23dc748b9,0x1f23dc74879,0x1f23dc6c8b9,0x1f23dc5c879,0x2023e47a8e9,0x2023e47a879,0x1f23d4748b9,0x1f23d474879,0x1f23d45c879,0x2023e4748b9,0x2023e474879,0x1f23a46c8b9,0x4007c8f41d03605c078,0x4007c8f61d03605c078,0x4007c8f61e83605c078,0x4007c8f61e83a05c078,0x4007c8f61e83a06c078,0x4007c8f61e83a06c0b8,0x1fe3f47d8db,0x1fe3f47d8bb,0xfe1f63685d07a,0xfc1f63685d07a,0x1fa3ec7a8ed,0x1fa3ec7a8bd,0x1fa3ec768dd,0x1fa3ec768bd,0x1fa3ec6e8bd,0x1fa3d4768bd,0x1fa3d47687d,0x1fa3d46e87d,0x1fa3d45e87d,0x1fa3b46e8bd,0x4007e8f41d83705e07c,0x4007e8fa1d83705e07c,0x4007e8fa1e83705e07c,0x4007e8fa1e83b05e07c,0x2023fc7d8f7,0x2023fc7d8df,0x2023fc7b8bf,0x2023fc7b87f,0x2023fc778df,0x2023fc6f8bf,0x2023fc6f87f,0x1fe3ec7b8ef,0x1fe3ec7b8bf,0x1fe3ec778bf,0x1fe3ec6f8bf,0x1fe3dc778bf,0x1fe3dc7787f,0x1fe3dc6f8bf,0x1fe3dc5f87f,0x1fe3bc6f8bf,0x1fe3bc6f87f,0x1fe37c5f87f,0x4007f8f61dc3785f07e,0x4007f8fa1dc3785f07e,0x4007f8fa1ec3785f07e,0x4007f8fa1ec3b85f07e,0x4007f8fa1ec3b86f07e,0x2023fc7e8f9,0x2023fc7e8f1,0x2023fc7e8e1,0x2023fc7c8f1,0x2023fc7c8e1,0x2023fc7c8c1,0x2023fc788e1,0x2023fc788c1,0x2023fc708c1,0x2023f47c8f1,0x2023f47c8c1,0x2023f47c881,0x2023f4788e1,0x2023f4788c1,0x2023f478881,0x2023f4708c1,0x2023e4788e1,0x2023e4788c1,0x2023e478881,0x2023e4708c1,0x2023e470881,0x2023e460881,0x2023c4708c1,0x2023c470881,0x2023c460881,0x1001fe3f87e8fc1f63e87c0f71ec3d0780ef1dc3b0758e71cc390700df1bc3706d8da1ae3586a8d41a6348660cb194,0x1001fe3f87e8fc1f63e87c0f71ec3d0780ef1dc3b0758e71c83806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x1001fe3f87e8fc1f63e87c0f71ec3d0780ef1dc3b0758e61c83806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x1001fe3f87e8fc1f63e87c0f71ec3d0780ef1d83ac738e61c83806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x1001fe3f87e8fc1f63e87c0f71ec3c0778ee1d83ac738e61c83806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x1001fe3f87e8fc1f63e07b8f61e83c0778ee1d83ac738e61c83806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0xca894,0xcb816,0xcb896,0xcc898,0xd28a4,0xd3826,0xd38a6,0xd4828,0xd48a8,0xd582a,0xd58aa,0xd682c,0xd68ac,0xd782e,0xd78ae,0xd9832,0xd98b2,0xda834,0xda8b4,0xdb8b6,0xdc838,0xde83c,0xde8bc,0xdf83e,0xdf8be,0xe0840,0xe08c0,0xe48c8,0xe68cc,0xe784e,0xe78ce,0xeb856,0xeb8d6,0xec858,0xee85c,0xee8dc,0xef85e,0xef8de,0xf0860,0xf08e0,0xf4868,0xf48e8,0xf686c,0xf68ec,0xf786e,0xf78ee,0xf8870,0xfa874,0xfa8f4,0xfb876,0xfb8f6,0xfc878,0xfc8f8,0xfd8fa,0xfe87c,0xfe8fc,0xff87e,0xff8fe,0x100880,0x100900,0x7c8d712e1e42b817,0xc114a26420825,0xc914a26424825,0xc114e26420827,0x16e2a44c829,0xe115226430829,0xf91522643c829,0xfd1522643e829,0xc915a2642482d,0xd71662642b833,0xc916a26424835,0x1822dc4c841,0x1922dc4c849,0x1ae2dc4c857,0x1c22dc4c861,0x1f22dc4c879,0xc117a2642083d,0xd717a2642b83d,0xf917a2643c83d,0xe117e2643083f,0xd71822642b841,0xe118226430841,0xe918226434841,0xef18226437841,0xf91822643c841,0xd71922642b849,0xe119226430849,0xfd1922643e849,0xf919a2643c84d,0xd719e2642b84f,0xf919e2643c84f,0xdf1ae2642f857,0xe11ae26430857,0xe91ae26434857,0xef1ae26437857,0xf11ae26438857,0xf91ae2643c857,0xfb1ae2643d857,0xf91be2643c85f,0xe91c226434861,0xed1c226436861,0xef1c226437861,0xf11c226438861,0xf91c22643c861,0xfb1c22643d861,0xfd1c22643e861,0xff1c22643f861,0x1011c226440861,0xf91da2643c86d,0xf91de2643c86f,0xf91e22643c871,0x6f8c115217c20829,0x7c8c11521e420829,0x7c8d71521e42b829,0x7d8c11561ec2082b,0x7d8c116a1ec20835,0xd71822dc2b841,0xe11822dc30841,0xf91822dc3c841,0xe11ae2dc30857,0xf11ae2dc38857,0xf91ae2dc3c857,0xf11c22dc38861,0xf91c22dc3c861,0x6b8c918215c24841,0x748d71821a42b841,0x7c8d71821e42b841,0x788e11821c430841,0x7c8e11821e430841,0x7c8ef1821e437841,0x7c8f11821e438841,0x788d71921c42b849,0x788e11921c430849,0x788ed19e1c43684f,0x7c8e11ae1e430857,0x7d8e11ae1ec30857,0x7d8f91ae1ec3c857,0x7c8f11c21e438861,0x54028,0x1902a024028,0x1f02a03c028,0x5602c,0x1982b02602c,0x1e02b03802c,0x5702e,0x5a034,0x60040,0x64048,0x6604c,0x6704e,0x6b056,0x70060,0x78070,0x7c078,0x7e07c,0x7f07e,0x1f03203c048,0x1e03303804c,0x1f83303e04c,0x8304600c,0x15f20d,0x1692bf,0x1732d3,0x8584b016,0x17d2e7,0xbf173a17,0x1872fb,0x1882fd,0x88050020,0xc9187a21,0xc9988a21,0x89052024,0x19c325,0x19d327,0xce992a25,0x1a6339,0x1a733b,0x8a85502a,0x1b034d,0x1b134f,0xd89a6a2b,0x8c058030,0xdd9b0a31,0xde1b1a31,0x8c859032,0x1c5377,0x1c6379,0xe31bba33,0x8e05c038,0xe81c5a39,0xe89c6a39,0x1da3a1,0x1db3a3,0x8f85f03e,0x1e43b5,0xf29daa3f,0xf31dba3f,0x122044,0x1ee3c9,0x1ef3cb,0x1f03cd,0xf81e5a45,0x123046,0xfc9eea47,0xfd1efa47,0xfd9f0a47,0x12504a,0x2033f3,0x2043f5,0x1021f9a4b,0x2053f7,0x1029faa4b,0x94068050,0x107203a51,0x107a04a51,0x108205a51,0x129052,0x21841d,0x21941f,0x10ca0ea53,0x21a421,0x10d20fa53,0x9606c058,0x111a18a59,0x112219a59,0x112a1aa59,0x22d447,0x22e449,0x22f44b,0x23745b,0x23845d,0x23945f,0x24146f,0x242471,0x243473,0x9a074068,0x24b483,0x24c485,0x126241a69,0x24d487,0x9b07606c,0x12b24ba6d,0x12ba4ca6d,0x24da6d,0x2604ad,0x2614af,0x26a4c1,0x26b4c3,0x2744d5,0x2754d7,0x9e87d07a,0x27f4eb,0x13fa74a7b,0xa0080080,0x27fa81,0x102004,0x295205,0x103006,0x29f207,0x150295a07,0x2aa53f,0x2ab541,0x2b4555,0x2b5557,0x2bf569,0x2c056b,0x2c957f,0x2ca581,0x8704e01c,0x2d3593,0x2d4595,0x16a2c9a1d,0x16aacaa1d,0x8784f01e,0x2dd5a7,0x2de5a9,0x16f2d3a1f,0x2df5ab,0x16fad4a1f,0x1702d5a1f,0x2e85bb,0x2e95bd,0x2ea5bf,0x2eb5c1,0x2f25d1,0x2f35d3,0x2f45d5,0x2f55d7,0x2fc5e5,0x2fd5e7,0x2fe5e9,0x2ff5eb,0x3065f9,0x3075fb,0x3085fd,0x3095ff,0x31060d,0x31160f,0x312611,0x313613,0x31a621,0x31b623,0x31c625,0x31d627,0x8e85d03a,0x325637,0x192b1aa3b,0x326639,0x32763b,0x193b1ca3b,0x32f64b,0x33064d,0x33164f,0x33965f,0x33a661,0x33b663,0x343673,0x344675,0x345677,0x34d687,0x34e689,0x34f68b,0x35769b,0x35869d,0x35969f,0x3616af,0x3626b1,0x3636b3,0x36b6c3,0x36c6c5,0x36d6c7,0x9686d05a,0x1bb36ba5b,0x3776db,0x1bbb6ca5b,0x3806ed,0x3816ef,0x132064,0x38b703,0x1c5b80a65,0x1c6381a65,0x133066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x13506a,0x3a172f,0x1d0b96a6b,0x397a6b,0x3ab743,0x139072,0x3aba73]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x19b43ce85290a46154c243854e8db3088c4348851136e26f4181832702220d5a13fc6a116e21b244d782230d9626ec03289b90f52170433b84a3093e09fc4d5809f0a9a01d40d886d910d221c442889b7137a270e0888baa8db326ac4dc87ef0fd61ed439e89bd136e063421e8111034915364dc806100c61a5c19886990f7626f438786e30dd2063421e87eb13621cf43a589b7064e044419c8b9b06b909fe4dc85c10f521b244d782230d9626ec36186cd0d4215bc282886f17661fac3da873d0e9626f44db832708721dac13f809f031a04441ae837106d62f8403a818902f60184031863113421a6428386e70a9a176c26c427f8ade26e42e0827f155a084c313806f09b213b427a80610d3101960b1815f02ca05840ae8065137226ac4cd89a90d4a15bc5b887a90cee128c250849f0d522ab413f80730096028455b89b5092621bc361872f065b084c5ae427f93721ea44d5856f0d4a0aec1b5827f136a14145cc886f0d921b0c10986270c4a26ec3f589af09b2184c30685ed0e7a088c4de89a7134226dc07f832d17c909fe4dc89ab0ade2ab435280a104f608a413f8505173221bc36187130426189c4dd84d90c2613b436a89bd0d320a3c15b46a982c2266c4d6846d0d5109fe4da827b13721a9436c89af044a0aac1598873054a09fa36cc9b504f626e436889bb0daa0aac027822d045226dc4d6873d16b11b564dc86a510e610ec13fcbb30f6a26f213dc27f04f61b6436a89c2956f12844cd89ab0ade26e4352804b014226d443786c31766084c31386250f7213642c0860d0a562abe28a8516955b1a944d5826704c626d4282886f0d8618943138bd5155713b427a86988d5326b40b181611372266c3548b86802300440e481de954b171c429862695430e840308bc9076d01fe5748ae115b22b445648ac115722ab45508aa515562abc55b8aa9157e13345638a9f159e01fc56b8ae715d62b7a5f7c28f088a0ab22c7c303060e18e2254c58d0952163a5f6c73d10d21e6a2a5c54b0baa151a5f5c01702c22f1406d80d0978b02845e247058d4a1ed43824be989ba12925f3c7f10ce21fb25f2c33b08720d825f1c36306e6077a223c33b088e0d7a18bc35d062e0d7a5f0c111088e06b21abc35d06ae0d8a2fac76b0a8d11c623885f509cd2f7e042808f00012f761f183e507ce0fa416e82e101092f6e33688750f392f6633688550f3903b601580ff16e503ae075803d01d9002e11181fd03c20c740058b4e814705dc0518407082a0aaa5ebc84b0eb21e7a0d4c73d109e1e720d3c1a7008a06a25eac5e10bde13625e9c38702ee0efc1e881a896d720ec3bc841e937f112c21b89b7137a1f063368b6a82cf059c1c38265077a1f044d94561809a15942b089ab1342027c0bd81a28a13126424886388163142405889a0933f123424386388a1f26844d480b10a1d26764df899d0622267a4dfc313062a26fa5e8c4f909fa13625e7c10f0612033a382c7a710921fca121c7050dd60ab2073c10500560cfc02480f901ce0d8a006c023001909061218241029d2f363da87bf076d2f2e050806104be2f261e1806c8d6f11ac35b84ca978f0f7c1ae4bc584c201840364b9f80562e7a5e1c21f00c20a340368bc185760ab25dfc73b0f6a1aa43f64bbd8bca17e426c436f8142005c030816100ed034e1b7836d01a600e4074425f8742097c1db4bbb8ae6215c313480d84ee0894155428182ee0c9c140880d071e101a5dcc33302f6101a5dbc1c503bd2dbe0808b6e856b110414982b685630ac402382b4824705ec0d6411f8246047c0744bb585760aca5b9c22516e52ece2de87a90fdd2ec628085c90c4d084e31385d10c4907c615982b905960b3c02481e103e2084a4e0c0a100c20acc15d82bf058e01dc06a811b02a5269615d806c81af0c3c06b49a381720c3c06847658dae1362360c2b3057601aa34fc08d0d8103f607e80f6866f1aec26c43318d2e1a7c34c432f8ec61d9419b8331065e268a19bc9a5066e27025d2c6250c4e17945d24baf86760d7a5d6c75910252eae0c681a496cf010c01f825f051a0ab22b4c56916cd2da63368b6896cf11cc24d439b808600fc1cd828f16cd2ea62f88631174f18145d2c61309b11afe27a85dd0d7e13625d1c73b10b61faa5d0c39705b92e7e19f80f68c471894311862e973b0a3c1564b998be22e3a5b3cb990559219e4338b66973710c420f486590ca11643cd4b9987b60eda28ac0c50a292e5e2b485070a552e561c282dc8a2b14544d34b93836a03a222ec45d08b21cb25c8c57310c618925c7c50510ce18925c6c5710e8a14925c5c3df06bd2e262b8873d0a492e1e3a38636970b066c20f4b838bda18925c0c7a10f0e1e6a3b6c4730c8102a63ce876d0f4100560548015019d2dfe16f82dc96fb09dc2034b7b8bc618a25bcc0a501d12dde301862896eb00ac5b9c01f00912dc633c84a90cf52dbe015804896db02e40684b6b90aa1b943974b6990c22d9e365872c96cb21a439e879c96c702e45a94b6187121eca5afc6dd16bb1b9c26c4b5b8d8e1fdc3604b4f969e0b72110c33904420d7a5acc6b10c792d5e158842f083d2d561ce838704d60efa06bc0b9014a035a5a9c73d0e7e03425a8c30506261e6a5a7c2df0001059e0b38b4d870e0ed25a5c0a104d20ab25a4c9af1342198c5a3c4730c85) (ReplayFast.packedGroup 6 0x1b3c36686cb0d921b0c1c689bb135e09fc3ee87e30f9a155404f844f02ee182403185990d3625e44a3806d0966104427d82810e5e19b44db459984d61f344dd844f02ee1824031838d0dc61b943868691136226f42cc818d0ae21b640d3892f12e62ada36cc177089e027c3ee838d0362104c0368281080e257c3cd4609813e1a5c34e80611306251c372806d137a06c40c681a68aab26ac2b785050426189c26c86e709da1a721ebc12d04d605f44d489b50d42019402b859b0aaa07bc36686cb0d921b0c25289bb135e130c25b8387137e0eec1e183d70c121cbc24c866d1582142a304c26b070e0eec21983d10dc61b9437489b1137a16642b8850b013e05dc0c681a7083e2f844968bda8a1718244d543d78e1e1a7434c8061123201dc3e2809f10b226aa0f7c9a9136a1a8433d838d0f662da44db830307720f4c1eb83df03de219c396845d0e6a26ac42686e3022226f41a489b083df26d43508b69136e0c0c115865f0cd219944d881df03ba26bc0e281ef0e661a6c34c884d131107be4d889b7136a1a8437286e9137a142c19c834906ce00dc0f782108aab26d44d480570b3609ac35085550cf61e9c3ee87ab137626fc39687330cbe199433686e5136226bc2cc89bc8b3713fc28184a48aab26a402b826b136a1a8436686cb0d9212944dd89af1216247426184690a06251c25b8387137e265c34c89bd0dc61c3438789b10b3215c44b18b890a462d943cd85150a1e150428b85550935166611189b706060c9c19c83bf07be0d9a096c17d135226d4350812d0fc21f5433b867b00ae1b342528947030712dc34b412d862209ac0be89a9136a1a84032812d13761b2c33d8679071a015c1dc83d10786060c4de850b0a222da44db87550cd2219c4d5809f13851446025850300d5142e4da843f088626dc4d5850516d104b6188826b02fa26a44da86a100ca0e1c1dc843307860f341e983df04fe015c0c189bd086e04b20c1c18300d601dc25b840180c20cc20c1c9b50dca012c04f87c113561d5442c86690e5d04b64d48057136a1a844de812d00960114023809f135615bc0c186e30dba26c41a488750cda1cb436684a5098618221a4c221136d060e4da8967136e1d541af82210cd20cf409dc655136104b64d4805700d601dc25b806100ba1a5c3e2813b028a245c097812d03061a644de86e30dd226c410e841f08420774176834917b909fe33c86770d961eca0bec9b50d4201945b886cd0d961b2436189bb135e09fc13586d911fe2b244d5809f089e2b040be85bf0a2216b4200831115420f1455b86e50f8910064da866d0ae226ac227809f11fe09ac20089bd0f8a063455b8061154201b418781b1084e05641e181a5034e053c1dd81030a2a0ff44d385270846108423f87790dd20a74254c657136110064da866d0ae223fc13586e510aa1f041e2848f061e0c0c293879d0a2a1dc428b417d936a1b2c4dd86c9135e09ac35086cd0d862b244d5844f11fe2b043368571013e05f437288550f82123c28183c506220c3c1818523159e1e6a1e2c3b715420f0c34c806300d905f636589bb0d9226bc13589ab089e1a8447f8ac10ae2027c36789bd031a05f41e28311061e100429484a90b4a1f12254c5290d361a7403085a307a910064d585070a162684084801f066605ec5c981a487ab14a4291851508d2053c0ac806c878b26ac4de818d089e027c1db83d1079e06940d3810902fe05dc4d0850709520f1434d869d00c22a842cc891102a10f162cd87c482fb26ac4de818d137626bc135844f11fe2b04336809f04461c3c37186e90dce26c41e2806100c6017434b87c50b4a2b5c1db83d108660f540d281a7083e108401e817d0692100456881f695af15c44d789bb06220c3c181879b0a522b3e19a85070ecd0f164dd89af04d626ac2278ac1013e0f141db8303159d0f164de89ab135e088c1e88433078a0f540d281a7083e108401e803702fa0d2420081f7012e2b460dd8bdc959f26f42b8826b135e26ec188830f0f3a1e6c1a78335083e1d9c213850700da11a42914ac9936a23fc135856f0a0a16e44df8ac7126123fe1ce83a1074623fc4de4ac7936a14144df8ac110ea19b43e08967137a1b8c37486e7031a26c426c8bd50c62180c4d3834d0f02107c21983b706220c0c3ce4ac1844626dc181832702222afe5e383b6926316e42b7822312d226f41ce860910ea1c3c4db832712621a6434d8989896a1f12304c9690a0a084c31384d90c121b9c27687c50d3925a62828ba710b2189a498c9b7060609ac1d083b707be0d74022810b021e2a844d084691262141c3aa852292cf141443a866d0e5d1b664da827f04d61a845b886c9135e1b2c4dd86c30d9a01943d485c10cee128c24f86d90ade141443789bf12ce084c313862509b213b42c086e70d3a1cbc34c87d5092625a42914967936a21bc282856f0b82027c4b38973130601ac2138997137a0e740c68ab70faa262439786990926018c25984ed0a4616043184989937a15bc37186e90e1a26c420f833913122ae65b289b6956f1a6c34b86e7155b018c25949978f6a23fe372869a8db309ac4dd89ab013e113c03581b106d61b64556818d031e26f43da86e50d361a7442188ff12f212cc4cb84d30ff92ab64d585c1034a069c0268109021a0444081817f134226dc4d385070e7a))) ((.seq (ReplayFast.packedGroup 6 0x266c0ab830f0f8226f4032809f021a06340b385730ace06944d381b316d9059e4da86a10f8226f40c6812d1336043404f8b69137626fc0ab830f11fe19b403281670f8a21a43ea87d90f9a1cbc39686770dc61b7437386cd09b212d40d2817d1316180c3ce89a706a21e0225ac05704d606c41e8806b16aa128e24f89a882fb06940d685e70c61059e086809f061e26d435088ff04d626ec2cb87b902ce0ef41db89a90d9a1b2436183d1135e2b1c0d24157825a266c4da86a100ca26b4334863d0c76123c23f849108d6055c4dc88ff06261d4c5b487c1137626f44df817d0f8a12d42d085a50b2e0d9404f810d031a10c434c86e30dd21b7437389b1077a1b3438784d902ce26a425181a50bc218c2251c9bd133606cc21580d1083e02e41a7822082cf043404f89b902ee059c1e881ac877b26ec4dc867b16e22d821b2c9ab10ea189a0bec9b50d4226b4334863b091e055c4dc863d025a266c189875316d226ec4df87c1137a23fc235849108fe01940be872f0e5a1b8c37486dd0dce1b344d884d9077a0d94022810d086210d428543bd937223fc0c6819b032a26ac2858629134e16442ea85cd0b2615721b2c9bd135a19a431e899b13720c4c47f863b08d6124423f8365077a26ac285843504ca0edc21983c7083e03441a6834f017e269c301855680af128c02b89a8886b1a5c2ca8ab6877b26e44d686690c7611ac04f81a5035a179c1de843184ca2a821dec9ad0cd218ec2358491091e1a5c55b85950b3e18c21b2c9bd137223fc4cd81b307a210ac06883b7083e02e405f8265069e269c55b86190aad05f635089b911fe21d44d5809f021a06340d283d1076e0ef413283890d361c3c33d4157936a26b433486a10c7a04b44cd80650e921cec4db810f02ae0d943e7817c86cb266c4db810f136a1a844d686690c76124423f848f0e5e1cb437186e50dd21b2c36489b1137a26ec4d7833908720c9c3c2836508620db420f80d10336065411ec0bf0443155c4d3417d935a1a84334863b08d618f4032886f10e221443f387db0fca26ac4de86770cf6242c04f818d00c61cd40d284a3036201d20abc9b5135a19a4350863d025a01943dd815710a21f6c4de867b07561c3c34d41578f76266c4da89ad0cd21a8431e873b136e043c3a4863b08d6123c397872d0dc61b9436589b1137a26ec1d5843904422adc1b6814b01a104b64da86a1025a26b4334846d0c7504b64da86a1025a23fc4dc87bb02ae26ac2b785c70a0a21bc109862513861b34361855482af04b44da86a111fe26e43dd817d135208f44de83ab02ae1a5c4dd87a70e6908f609689b50d4223fc4dc87bb0dca265c34e823d0d19055e0bb809f0d4223fc4dc87bb00ca055c1d5843d0d2e1a6c03186e3136210d42da87ed0e1e153425b86788b6b1d2c39e89b702222f841b882208a9b027c437870f034e19e40d8805700e910d647f89b90f76172c2da8ab6825b05f44d489b50d42019409689b90c2a027c2a68263132e26f40c684350cf619e43d380571376166c0bb843d12c61a5c34d8063096e1b8c3748075136206c4213884d034e107c4db856f069e1cf45ed4435936a1a844dc8997137a063404f89a90d9a1b2c4dd8177087a1b6437186e90e1a26c421a86090cee015c25284c3109a1c3c48846098d9226bc36586cf0f56182221ac9bd082610d40d38be1083e15bc4db834f16c91b664da86c9135e1b2c367809f13521a8434c869b0e6a1eac36c4615936a1a844d5856f0b8e141443782130c4e18944e186cd0d961b2436184d912d226ec4d786e709da183430a89bd04461a644b3872f134e26dc32f8105067610e419389b117ca0a745cd49c3936a1a8433c873309be2d7a2a6c12d137205f44d489b50d42019404f868d0a9a19ec33c87a700ae26ec2cd817712c61a5c34e80610dca1cdc03b89bd0e5a06c40c6866d17c226da4b1c9b50f6a1f1c4de87330e5a063421e86e30dd219b44d889b7109b0ce45f0842b083d1536096868d013e26e40be89a9136a1a8403286cd0d961b244dd89af02ee088c426867700ae1294261854d00ee06c448587b5137a063421e81a717c221bc488c9b70e7a1faa485c9b90d3a1c3c3f7484d936a1b2c4dd81770d9226bc367809f0d421eac36c86970d3a018437289bd031a10f430484130822069c493806c8db326ec0bb89b50f921ed44de818d087a18242098435034e2f840d6856f136e040c4b38bdb134e1ba45b5468d813e26e40be89a9136a1a8403280630e6a1e9c3d587370db226ec3da868d02ee26f4399818d087a1b3c36489af0c12104c0d38be112ce26da39ac6770cf61b342cc46d980c6027c4dc817d135226d435080650f4e26ec0bb87370db21cd433c86e50dce015c25b8599137a12cc2cd807709be063421e85950b3e1cb40d884990c62069a39bc7a7137605dc04f886f10d221c44db8111034606c4209807700ae19e43648281135d1cd64da86a10db21cce39b84970e651b664dc87a713761eac4da86a10d9e1b244d782230db212f43f6874b0e7a0f5a36cc9bb013e26e44da806d0822182421e8453137a26dc3e0873d09f61fb42da84b28c1326ec0bb8281080e26dc19a85710cda2fb22ccc9a900ae12dc25243d7936e114c08886c9135e0c9c13fc281082e0d72096c17d135226d4350806504d604b41eb86790cee) (ReplayFast.packedGroup 6 0x6de0d881a4828326d435080ab09fe140c0f786cb13761c4428289ab0096055c0328141137209ac47f844f078905064da86a1015613fc28181ef0d9626ec3928711025a266c28289ab021a13ec025815700ca05043d4867700ae06dc10c89bd031a06940d8851100ea098c031869884331ed44cb869d00c212cc4bc85950fdd06de21e844f137a1ed44cb869d0fde01842d784b2828326d405584fb09fe1a8428181ef0d86136436489af0d9626ec38886cf025a266c28289ab021a1254244804b02ae01944d484a502ee19dc3d581b7087a26f43da89970d3a098c03084b300da06c406d81ab028203420dbc9ab137605dc4cd810d034606cc20980cf080e2ee405683350a96268208ec9b50d4202ac27f850303de04b44cd8505135604340ab8065061206dc08e41ef96e2129433c41b7845614144d5850309f6125c240804b0d421b2c3648711017a26ec4d7845303de26f44cb8061036d07be4d58453031a06941b8855506ba0d6419c84a8836f08ac3da89970d3a098c259806d12ee059e1b5835c823b055c096899b061226d405585050d4201944dc826b11fe016a055c157025a266c4da86a100ca059c4db822b021e0c2405589b904d623fc08e86cb017a26ec4df8abe823b26e44da86a116e207ba05ec6cb0d9226ec19389ae80b726e44cd810f1356027c22d83b707a20f0c1e381a50346033c068813d017601dc02b811d0126001402cc05900b60002055c157025a266c0b389b70612043c11589b50d42019410c89ab013e005436586c9137626bc22983270ed60d741b8836d034a068c067818d031605dc0bd817f137a269c4d489a10dca21442b0850d0a8e123439740159356027c4cd89b7021e19ec5b886790f4e1eac4d48057137605dc22981a3036606dc1b880cf01a200540978317015602f405d8001022a2dfa10cc157025a266c0b389b70612043c11589b50d4201944378219099e1b344e1867b16e219e4399872d0f4e26a426e86e30dca126433289bb136226f44d7833908720c9c1af876b06da033c05280ad0a8e268210cc9b510de055c096899b02ce26dc184822b0d42019410c867b16e219e4399872d0f4e129437286dd0cca26ec2e489bd135e0c9c1ab4219936a21bc0ab812d1336059c4db830904561a8403286cb0d921b0c4dd89af064e08641ab89bd0f6a265c1d2855d0fda25fc3a84357933626dc087843906ae0dc41b680d10172269c2b084290c4e18c404f818d02fe2f82214c6030c1a13621d2c9b50dca25a424c872e843326d436589bb02ce26dc36489af064e1b0c367886f02ae04b44cd8309021e08ac35080650b7a17244d484a50cee1eac3e5843504c6018410c89bd0dca2e9c397883f0cbe19a44d881c506822f8a10cc10f08720d5c20b836b06da101c037811d019d059e0ab812d133626d4350806516d219b43e089bd02ce26e4434872f0e5a1b8c37486dd0dce1b3436489b109b208741d289ab0ae6153410985bd0b9210a428580db0432079c25286770fbe1f2c21a826300c2071403681df006a263425a820e894b015c2524555864e10e41b44429935615cc4d789b1137a26ec336831506122f6c3cd84b50f020cd43018b7b0ecd0e964da86a10cda059c4dc88690e5e1b7439686cd0dce136437189b10dd21f044de8b691376055c096899b00ca027c086818d087a0e9418a8309085210ac25a841f0f760eac34b87ed097a10d225ac34d069e269c2b3879c885326f421e89b110d206940d6857317b605dc1a789a90aaa1e021d2c9b50d422da44dd87c1137a10f40c6812d1336043404f866d02ce26e4434872d0d9226bc39786dd0d9a1b9c26c86e313621b3c03280fd0ace10a41d283ab075212d40d6855502ee26a225ac6a113721eec34b899b021a26ec0d98413019e03440a580bb156e12f43f787a90f5626a40bb80150156101c000832516fd10a6032812d136a1a843e089bd0cda059c4dc88690e5e1b8c4d880fd0ace2da44dd843d031a266c086809f0e5a1b244d786dd0d9a1b9c26c86e902ae10a44d487a90cee015c24f84b500d601d413180630d2e15540d9842b019e034420f8b6b017202fc19c879f0f3a0cd43e987670a5e17a4286855b0bb216322aac1a50b7a180c0be40fd831a266c08689a701720d3401580fd01a112d64de81b1084e06b420f81a50bce0d342b985bd0c62180c4d34429937a10f40c6899b021a05dc0d681b30856033c0688015083e108405580bd017600041a283e316fd059e4da86a10f8226f45b489bb02ae04b44cd806504d623fc18789bf02ce155408684b50ae610a225ac18d013e09ac0d28bd307a212d44d483b70f5219da214c9b50d421f044de818d1336043404f8b69137626fc47f866d10ea259c39686e90dba1b9c36684d90852034405c80bf134e180c2ae83b707a210cc0d68b6b02f6156c29789a08abb24bc4b98983156d10a60d98429078e06b421083fd077d15564da86a116d226ec4df899b061e23fc13587c1137a19b44d588750ae6259c39686dd0dce1b3426c82130a9a142c1e383b716aa16f44d4454d9356041c08089a1134e178c5bb450b9356084c4cd80cf01a202e44d386030c52178c2c889a1014a26a20b3c9b50d4223fc3e0866d02ce26ac43a857312ce1cb436e86e70d9a136410987d90b2e1f120b3c9b50d422da44dd89bf025a))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x268419480a506ba0db40674637935a1a9430a873b136e1d1c4cd810f0e9209ec15280a10ce61fbc3da89bd0c6e11ac25b863b0d321c6c32e829b13620abc1ba83488c6f1ed44de84e5136e266c087827b0d4a0a9405084a50bda17c44d089bb06520d741ab837509aa1b0c2af82ae8c3302ac13386a5135a1854130812b04f60a940ad80a100ca21bc42987db0f9e26f433b86970d360a6c02b8063096e0abc15d80748b5f16f42e487df0cee09fe27084a481fb02ac13389ad0d4a18543a387490b9e0984095827b03060a940ad80650c4a18c42d7846b125218ec331865d135e26c413f86190cee1fbc25b87b50d3226f435d842901f9186635287a70f921b6c26b833684ff26b430a873b136e1d1c4cd810f0e92138436b867713761ea4193827f135116be35282611556099c4d6861504f6180c34b83310f9226f433b84e104ce26b430a873b136e1d1c4cd810f0e92098415280a10b1a180c34c87130d760abc2148375088e269a095c0ab0d4a0a940ad80650cf62dc433c87a700ae26ec0958be903de133427e84df0b1a16bc1338261135a173c30a87df0f921f6c31886030d2d185631b84930c79180e2cf8aac8b9f26b424c84910c7516be050806b0576122a2c6c58d0b270a6c38189bc8b1b157c34d869d051e2ab44de859f0b6625bc429862a8abf1ed43dc89bd155a0a6c147869889170ab415b8277065b26bc332864482571e9c4dd80570f561a9415280a10b92127425b84c109661ed43dd87c90f8e26f41d286990536152c133812b055a0adc38d832d04ee122c2aec645135d04ae4dd8375025601342b785730ad6266c4db89a106121556194835c8a9718dc4d6412b937a17244dd89a901420b24162854b031a05dc09581ad12020434291899a8a9710bc20a89bd053614042e489bb13522ec41098625033613d40c2841f09b217fc37b89b106720d3c4db879d0f46199c3b08b7d135d0cb628089290dba0cb21d2c0a1127e0184130828f074912ce05086970d3a24fc0308261127a0e965e0807683071a94259849709320e944a3854b0cf619e43e68182874b02ac0ad83a5057609a435280a100ca01ac27f80570f9a19da2a5c5c9125e155431284e50a9515564a386a50fa21f7434b84b70ced152e49789470b921a945d88213066e1f3433b84b70d321aec288c4f509b10cde34b869b09560cda259c0ab02b60e941ba82bf0576105413486a500ca12cc3d487a70f561f743f187cd0fc226a44dd84ff12aa14044a3892f0d2e1a6c25b84bb095619e431f827b0d7626b4286892309ca101c36d84d912be24dc109848b0c85143631586250abe01342b7856b134e266c06b89a0896709a435280a10cee19ec02b84e100d6255426184b7097e13044a3892f0d2e1a6419887d50fa21aec4a589bd0c7e26b4259893b0e0e13d45d8804d0ade15cc1a4830f133512ce49789b10dfe136410984830ae6159432889610f050e9613486a5054a02842868955132625f41d28ab7137a1f3433d827b0e261c8c15a86991362018c32984eb0965143613486a5054a028415582ad04f619ec5b886790f4e1f3402b89bb101a26bc28686450cb626c414b828d0d35143626e8be90b32252c34e4487935e198c31f84870c890a960278229054a18f44d644ff814201b45e284a980c61a5a1d2c993132d0a961168229136e1cec4d6426b84f61b2c36882ab048308944d7415b8d4a02ac032815b16e21ea433b8057093e128412089ab10e616f4135844d08b211044dd89b7137a17c43638573174e18b2135c241135616f4439827b0f521a940508bb30daa1fac3da89bb137a1b2c36882a5088a26bc4db82250e7626b413386c0848309ec35280a108921154231845f137a26ec4db87b50e0a1b2c368873b0e7e26bc4d6822504ce01ac0f282bb03be0acc11f82198e061a6a0adc6a5015601944d4815b0f4e217c33b867b0d96138413d86d1094a16644d784c3097e089412087ef04321ed44d58449137909062208947066226f210cc85f01421fbc3f587b5137a11241528445136e2e8c5c8873f0e7a26b42fb821882b702844dd828508ae10ec228844d08aa26f44db89ab0f6a15cc13585c917621fb45df860f0c2e182c39f873d135a269c4cd82670452040405c80d102b60afc0f381df0482265c34d8703056509ae4d589bd0142055c37286f90e021bf438189b1043e09ac1988bc504c22ed2135c9ab0ae61ed405080630966167c2d987ed0c4e18b45df873f0e7a2f442f189ad0433266c4d08267020e029415982bf019d055e4de87b501421a6c34e8bc500c2098406d82bb02ae12cc26984d509da210c41f87fd0ede26544d8821f051a0aca0abc9bd0b3e16cc41f87ed0ee21cfc39e8141934e04b64cd811d82022db2055c065136a1a84096899b02ae02ac27d84ff0a0614144d581ef0d961c4439289bb02820c5418789b9023a10f44de87b504321a743f687a90b2a173a08ec9b50d4202ac27f850303de1b2c4dd86c9135e125408e89b7092e1c940ab812d1336050418a879b066a0c3c4dc87110d9e14144d5810d09f6012c03283590cee1fac13584a50b5e098c556869886b326ec4d587a90f5626a40bb81a30826101a135c12d1336055c0a0830f137202ac4da86a109fe140c0f787250e2214144d5810d09f6012c03286770432015c4de8511031a) (ReplayFast.packedGroup 6 0x284032806102ae1ed43478693137a0a3c15b82bb06ea01b403b85c9128a015c26586b7092611a44d68665133626c408783090691055e07e80ab025609ec35282a502b602840ab82b7055609340e7c28d0e4624fc4ba869d13620e94556415780c200a4095803709ca186407e80ab04f6056c35280a100ca105415d84ff00ee172449080570cee1e9c3d589bb080e0c9c194832b135e268436284730bc6190c26c84930956132a014c0370c3203f4055812b04f6060c35282a502b6028403289b710d600a44de87b508362ecc3d387ab1352073c15b82ab0e06265c49f8156839f26ec0c289bd0f6a21ac2b984e5054a105415d82bf0596102c27f85c9177e1fb44d6873f0e7a077c0cc8337038a26c43b789490dfa211a0ccc99b0426178c08689a1014a033a014c9b710d615cc095803709ca186407e80ab04f6060c35282a502b6019411f86770f521e9c3d589a9137606141d4844700ce0aec014406784f6028415b82ab05360a3c36189290d32084c25584d8805326ec4db82a50142105416782bd0596101c205855f005201dc03184b309961f24249879a805326dc2af80a100ce014c02a81cf01120a640cc80970052009c4d889a70cc21dd43cf41cf936e157c1f383e9010a023c000858d0e7e1cec4d681df03ba073c1738bdc8b1b26dc3cd87a30cc219ac4d88293004a0d3c10781c91359157e3af8335135d12464db893f0e261c8c4a7869b0f921e6a223c9bb014210d420a82bb081601ac03683e907ce014c02a805d00be2f7a21ac2a501420adc155829305360a3c39189b10ca61a6c23c855e87530a9405085c90f9613fc15d82b705560a3c21a423f89ca09ec352867300ae08fc2de85c9094908fe4358573054a02843f787eb0e7e1cec39e89ad13360ea417e806b03ca0aec0ef82b7055608fc149855f0e46111c34c43a989ca028438986bb05560b2415d806b058e189c48f818d021a06b2163c5d10a2100de30c80fd015604ac13d81830d4a0a940ad80a100ca00dc339805709c2106c4de82c7075226dc38986bb0ae621ac15582bb057e01ac2e487eb0c4a18c439e84291336269c0868b6288371a943da88530fde16bc3f942c789c2015c339827b0d4a0a9405089bd07521c4c35d829b058e0aac4dd82bb057e217403585c9093e1fbc4d487bb01a6046431843a9854a028417e806b05760adc155858d05261c8c4d883a588f2194a17ec4b7074a1a62163c9bd09c2015c13d86a5054a028438986bb05360aac16482bb057e01ac2e4849f096e26a425986910f76034c31781198ad6173a069c9bd033610a45ab833b134d00de30c80fd015604ac13d81830d4a0a940ad80a100ca19dc3d487a70f5626a44dd863701a621bc42987db0f8e21ac15589bd136e0b2420a82bb058e0af415f837509fe1a3435d829b09221a5c03184ef097612b403b87070a96014c2b586910c5e066c08c83a90daa103c20d836106ce00dc17e809717b91b561938329065626bc4d0865b168d1a460c6817717c115ae2b7856b133626840528bce823326f44dd827b033605445ab81190676101c4d3832708521b4c4d74491854a018448c86910756249c1d284cb0d6e124423489ad0c5e266c5e7819b02360542346c06501561a9407e867702b6060c095861904f618dc06987c701420a9443782ab057613fc16882cf085e21ac4db8853137a1f6c3d389bb0f5226a434d869d00c20a3c1d583a5097601542a5868d13620ce40e2820f084a092c01283e387c60f9c11886c1846e0002346c927137a0eac49c8665090a1264327862f12862e12332c9390ca6195423d89430f0518de15280a10b6617243e584ff05760adc155858d0e261c8c55b869d051a111e27581818ca626c2069c7a713761ea44d4827b0d4a0a9405084470fda034c3188625033a05dc0c081ad021a266c39e8111136d060605081b1059213fc49482aa81a701342b785730ad615942e7899b136e26844d3831503020ca405280b901a60d72223c7a713761ea44d487ab04f61a9415280a10f6a1eec3dc87c9137a18dc2238693051e0adc15d8bc50996249c2488624888f26f434c84470c4a18ac2b785730ad615942e7819b1556266c4db89a10c420c2419484cf09ae0d5a223c063014206340bb84470c622aac30184bb12520aac16482c7035a053c08689050a4a266a223c04d0ade15cc2b285cf035a266c4db89a706e20c242234637937a26ec13d871305560b2431b84f50c5618c40c68177009a06b231bc9bd05361aec389827b0e0e18dc26c86d3135e1994312862b0aca066c31046658556105416489bb031a028c0bb8281066a06b44db804d0cc21e6a31bc713055610bc16489bd05361aec4dd84cf0db6196c31b818d014605dc5f081ad136e01343af879a8c6f26f4109862b0ae6159430389b7134e0cec20f461981fa02ac095827b0d4a0a940ad80a100ca1254394850109f20aac20a842f057601ac0368bc509fe015c031805d00be1ed43dd855f0cee1a644de87a90f4e1eac3e587c70d7626a44dd8bd100a601540458001011e02141f3840b084205dc2f3819b0c5903f635280ab04ce26b407e848f092e18ea07ec6190d4a04ac0558267135a18542d7873b136e1d1c4cd810f0e9209840c182a502b6019407e84e50c6e19dc3d487a70f9226a44dd86970d3613bc35d84d90bc6))) ((.seq (ReplayFast.packedGroup 6 0x20340c182bb0f6201ac02b8676856b26e413480a10b5616e4556899b06620c4c5e2874f057618ec11482b30e060a340c04037815600a44dc8269014201940958229006e113422c845f088211844dd89b7135626f42b98139056a09ec34086d70d9619dc5d3805705fa01ac25282bb0be20acc314862d092e13e42d580a9155a1dbc1988329851a26c217ec4bf09862eea15ac0ab005226e401b844d137611044de813908be26ac22c89b70ae6118413480a100ca2dc433c80570532130c03581ef02b2133426d84df0c5216a430786170c06269c1988061056a17341d0814f0172145415742b5907220c434e42af933626dc05487a309261d642878526853319e44d5829909b6137c31142998cf226ac0f784bf174904e604686f916b500de055812b045200a44dc82690142019409c8057053200dc24f84b70982130c1d189a9056a0abc12683bb078601dc03083310d3226f4162c7c50536246c15642af937209a405082af04d60e1c4dd42b593720e8c15d83db00ee0edc030830f06060cc44cd89b70f8a16945c642af937209a405083bb01fa0f0c4de840100ed0a6609c8057015604ac1148029137209a4050806500d606c415d83c304320eec1db830f0606266c4db8571049a09ec270826b055626ec39386c90d861c8c3cd89af066a1d9c252879d053204bc4d387710eea26f415a89b0853326bc39187290e4e26ec4dc8303136e0c3c4cd85710b7224c41338ad712e210a455742678b7217b4318412f825e26aa126c67b0f5e0ef210cc8ff073a0e841d18b4b043226f209cc0ab025608a401489b904d2028403286790cee09ec34089bb071204e40c189bd073a0eec1e183db178a13fc0ab89890d31060e4dc82690142060c11fcbc500da018c1984183937209a415d83c303061efc1dd41398d0226e44dd83890f6604ac1148269014203f44de813905920f6c1dd83b507420e8c18783030d2e266c4db84b9097612f425685710a46149428385830a2a268428b815b039f26ac0dbc17b0212068a0adc8570c1e18c209cc12b045203f44de827b137209a4050818305561efc39387290d921b0c39186cd127e26bc19884ab097a04e44948ba717aa18aa09cc9b904d20eec20c83d1137602844d58ac11772254c4d0856d0f3a1dc44d3812f8206062c0d240fd84f626e413480a1073a0eec1ed81830556256c48d87c4805302ac05080650d4a056c1528029135603f43da89bd031a04bc33c867704f61ea43d387ab0f921f1c0338157135226ec095817704ce069c21a82ab056e104c3918293080e26c432980bd09061242097c029135603f43da89bd031a1eec05586a5054a056c050806500ae04bc164842f0576069c0d2804d022204340818109136e266c4d389a10e7a04ac133806b093e0bf44d4829b16d605dc4dd885b02671d643d1412f80ae00a44d580fd0f6a26f40c680ab0d4a0a940ad80a100ca04bc13d815705fa10d41338261135a04ac34c873b00c626dc03a8111036d04be02b8029135603f43da89bd031a1eec05586a5054a056c05080650cf62dc43d387c90f8e26a44dd8177034e06c4215812b04ce01ac17e829b056e0ab42458421083e09dc38d86e307fe26bc32389b108e60ce425a8768825718544d640fd805226ac05586a5054a056c05080650256060c33d8b710cf21e9c3d589a900ae00dc07e89bb02ee07bc0d88133099a068c0d3812f009a04440868103031a04e44db899b134e26f4556873d0ee21a5c34e8bd904c209341564183814209ec0ab869b04c20adc0e782aa82af1c4c2c982ae825700a405586a5054a056c0508065057603f433c867704f6019a07ec0a100ae00dc5e284a900e9019e20a82c913561ea43d387ab135226ec0bb81a3034e0134088810d020606344db899b134e26f439e8771080e157c42787a2806f015c25b84b2805302ac35282a502b60284095827b01fa00dc272802902ae019c34d86970e261aec27782ab09b22f5420a85e50bc6179c2cc89bb134219dc19487ab080d019e095803709ca186407e80ab04f61a94152815b01421ed44de8183056e0aac21a8293053621bc39185c91362194c241806683071ed44de803701fa02ac095827b02b61a9405080650576060c03580570cee1ea43d387ab135226ec0c2844683070afc20a82c90f6a26f4014812b006e139430c80ab04f6056c35280a100ca17240c184b7097612ac33b87a90f4e1eac3e487c7135226ec2a58691030a15ac2038213064e136436289ae830717241ba82c5057610bc3da89bd0f721eec0ab8029025600dc272861901fa02ac13d81830d4a0a940ad80a100ca1a6438986bb05360b1c14c8485092612642658057047e127c03b89a9069226c4383833909a6109420f8785031a065409e81371762269c42e87cf0ab2155c4dd8519030a17fc097853707f2148c087836086931aec272865b0dfe1b6c2f284d8853302ac3da89bd053604ac35d871306ea10bc20a87bb005200dc272861901fa09ec0c186a5054a056c03282990dfe2f5426c89a90bca178c2f389bb13421b540858407071e19dc11f836117ca0ce419e89a7057b11ec328429989ca1aec16389bd13621c1c19c84d309e6107c0c68195134e15945d8885d0f8e26ec36d8677093e13044d4849b030a11cc2ff41578052186407e80ab025609ec35282a502b6) ((.seq (ReplayFast.packedGroup 6 0x64c24b84930cce26bc0fe8695104220dc41981d483fb26bc4d4827b133626dc2b8883d1076209c0eac7a303aa16e44d5818d034e0694049803d021201644d080070ec207da0eac99b0ae2148c1a48507135626840c681090349064e4db81930d2a20ec413879c83272084419879c811b26c437e808c828b1c0c14980fd936202363b786610ca9014605580370d4626b411486a70d4200a44dc8269014201944de8441073a03f41db8303061e26dc4cd805100ae01ac15d8b4b051e0a4c14d819313621984329847f08f22ab42ca85a31719014601489b9137a0e7403280ab04d2110401b86a10d461a9c07e83bb027626b41db830f13360c0c4db857105fe2ca417b8b31062208a4050867504f60aac21782bb059a0b2c1698bc500d601b4031805d00be2a2404189a9011a064c028838306ee05144dd84210bd606340cd89ab0b72218c3164051937a060c0284193933626e44de839d05260a6c4d886950cc21f1432985a50b2e11fc5c64051937a109421081950326269c3bc81d3068a0b7416f82e100020144042418383060b741f2831d063226ec1c886d1072a26bc0fe80070001060e16f839700020e440288bdc811b04ec33a827b136e26f41ce8441135a08a4040828b00b2001c0f08183011a0f9c1f78ba10721023604689bd084a10840ca89a70ef2074c102834504ea0b74171823283a726c433082bc830702344db89bd06f20e0c1bb82751376109410289b10cc21ddc0544145935226f41ce838306ee0dec4dd8421031a05144d585750b7217c42c5408380a601541c38385150a26ec5a18a870dae1b1c5a28a8d153e2d045488b3b152a2cdc54c8b2f153a2c9c5538b2115622c6c55d8b1515862c3c5658b0915a62c0c56d8afd15c62bdc5768af115de2bd45728afb15ba2c0456a8b07159a2c345628b13157a2c6455a8b2315522c74269808315cd04ee3d8838d135103f64dc89bd073a11044d6822904d2028421983c307a60f6c5e2806b00da0aac5a5806300ba017c13d809504da0a4c14d89b10d2a1f142d28597028a03f4181830f136e266c3308b8d08fe194a07eca89137a26b40ef81dd000e2a140008a87011e0754546808503a62a4416a82d705b20bbc54a8b2916722d0c2118a99168a0fcc54e8b410d3e2a8c59e8b1d16662cbc5938b2316322c4c5868b0716022bec57a8aed15c62b6c5698acb15862aec5588ab3154e2aa42668a9e806f02ac01489b904d202840328037060e04ec4de8441073a0edc1e183db030619e4198827b01fa0f1414d8713056103f607e8229062611ac4d64183937226f41ce844104d2028402b807700d6018403184c10d2e1a6418982c4827700a401b8307015626e41348065030626ac22f813b066208fc15d83c304320eda11fc0a1047e12dc26084bf09860ea2198c6770f620fa209dc029137202ac0c189ab08be00dc1838269014201941da83c307b60f7c11f813b045a04441ff8331096e19e413d82ab017a254c1ae43ff815600a44dc826901420194030893f07f301dc19bc2ab02af015c13d86788277019405580a1005226e40c189ab08be09a401b8307076a0f4409789a7078608fc1ed89b70ee2055c1988061127e01dc02b867904f60aac158804f043e24f409d415780ca02ac05080291372060c4d5845f04d200dc18383b507a204bc4d389b70ee2159c1e1823f07b6106425b84ab097619e413d826b13760c4c0ab833701fa0aac39387230d9a1e7c26c894f0c36103c4ab884084330e841d182190d36087c37e89b0830700a401b8307015626e4134806503060fa41fc84a5047e133427084db09be0f0c1de824d076a0ee422c845f074226dc1988b910b2a2ab2183c9b9060e0e944db43f9937209a40508501096e1304261849d06620ea41d0892712820f0c1dc825f072611644dd89b702722e9c5dd43e9935226e433c86770d020e343d943a98662132c030838980ae01da0c1c037015600a44dc826900ca2dc40c189b7045a116418387530eaa15bc2dc846d066e0e3c11f849f0a020e2426584ab17a90e3e4dc826905760f0c10c83b6871314041c48622866f09ec4dc82690142135c26886c305560aec1ed823f04be2f3419b418396e200a44dc80ab03061814309838f089a26ec09c8764871f00a401b83a503060e3c30988570ae62dc405589b904d2028403283a9093e14042dd86770c4a1eb43d88bd513760ed436186c507b620344d743a9937209a43018bcb06610e963a1874513390e3e3098037005226e405580a100ca117c1c486030662260421843899372117c5b8827b04d2028424f89291256249c33b83310f6212ec1da83db05560c4e02782290c7626b20c1c8570ae62dc401b80ab005226e413480a100ca060c189849f0b7619dc31383490f62117c49583d107690c4e42b8573137209a4050823f03620f0c1a485ab0b2216e4314899b08be0c4c5e58bcd06621a6c2778aac8693215c2b986270c62117c27281890bda17842f889a1021206b40c6818b134e1dc415a84d90e0211dc42085590ffa25ac29942b58d7a1be4420418390ae15cc0558b7104f600dc01489b904d202840328481091e125c394850109f20ad40c1862d08be08fc15d82ab0562087c3818180847f028411f418389f214040558b710e5200a44dc8269014201945ea85f10d8a26ec4d7844d044a) (ReplayFast.packedGroup 6 0x1a9c3508029137209a40508065015e02c404687870ee22f0c4d3807901ba01ac036805700c6017434a883101be000405a808f03860bfc1db841907920f4c1ed81dd05562d2c0dd827b012a0a244d7867500b2021433380e101d71d5c32340df80ae00ac4dc82690142015400189a901be09ec15582c9057204bc5b780490ae6266c07f81030b7226842f6862c81bf26e433a813b0f5a0eec4dd83c107b6203402489af01fe199c4d084730c8903760158229137206c403d82bb078604bc15583b7077615cc13d83030622037a05acb2900ca02ac0508029137209a401b86a70d4626b402886a1028a02bc058808d0ee2269c03c802b0f0e08a405a830305ee0c441878b31133615c406e806b036201ec15d83c3025e0aac1dd827b01bf04ec06089af0cce1e6c322875d0042268407f8048818303b440689a113761d642fb881280f3017c0e480c100da01e400640dd80ae266c0288065015600a401b86a10d461a9c0a280af016202343b889a7005602844dc826917861dcc3c389ad0452000404780df05562d2c13d826d012a0a541068675010a04bc09d808b03220eec1e183cb00da018c34a883110521a7c07589a101fe037407c40eb97a215c413384710f6613643ac84f7090a1e6a06fca8900ae01940558029006e1a8435186a7028a02bc058899b0ae201440468771134e00ac05089b904d22f0c4d6822905920aec1ed82b9025e01b41dd806300ba04ec34a86751062020c4d480590b7202441a48049091e03fc065c5230a0e268205ac05100ca02ac01480370d421a8c3538145015e02c40468771134e00ac05089b904d22f0c3c389ad04520edc1e8841907860f041e483d307b604bc035806d03ba00441558b4b0ae6015c031805d000209ec13680950d2a023c0e1867500b220c44148085037e1a7c04580e103ea03b45e880491342040c2fb8628816326b411489b904d202844db830308620edc1e183d307b60f7c035806d03ba0aac5a5805d00be001c136800103860a9c1518341016102be0a28051015600dc35189ad04521a9c3508029137209a4050806503aa26c45e180df076e0f0c1e983db07be01ac03681df03ba00441558b4b00ae0174105800704f609b404a82030412000433a8059011e08dc0e18085046a044c05789b701630d9c17381f3037d02be4dc813b135a08a41db83d3002207740038001050e070c05b82df07b60aac04a827b03be071c1f083dd079a0f241e0841901c204e442587ad015e26843ac80b105da06ec0988173050502c64d0856d037e07cc0fa8049016a02c4098816902d60e0419082dc816b266c3a7810f0f4502c606580b1016902be3d6884b011605c409880af014a06fc4cd8b7301da15c408489a71356183c5e88841100218a2070c9b90276001c4dd87b3101a05cc09289af037e199c1738647081a1d740b680eb1341037e05580370d4202843538029137209a403286a300a207544d88bc3118a230c468814511ee23a44d68229111a22f446a88c911de0c0c17b82ff06220c3c4db8b31165222544cd857101be0b2415d83db059a0ae4035806d0776015c031805d00be04ec4458695151219d43de808304f626a407088f513760e0c0e78507027a1e8c3ce8485091a124c29185270b7214544d5812f0a2e06dc09b861f0aa2069c0bf854e826f26ac4dd89a9056a21042ac85df0a721ff42c483fd0aea04dc0d3413d936e15c410c89af1352141c46588a9115a239c44388d911c6238447d88af10ae206c40f88bb135604bc47888b7036e04f401e82750ec207e40fb81ed000e2d3a13ac89d134e228445b89b70ae2086445f888f11b2238c47088dd0f42121424685590aae151c298851502fe226444888b110f508fe2a7847d0ab104f64d581b7113a04bc4d388a11176223c4d488a9115a239c44388fb115e06940d1813d026e05fc2028891114a22cc2c488db10fa15d4297889a839f26ec4db89a102b6215c0e7415b937626dc3d1879d0abe199c3b340e1936e04e436b86d1109604cc4d787a3134203b440189a71082187430d84d881bf00dc35189ad005226e4187899b060626dc2b8831105fe0bdc03280ab0d4201440ea89b1028a08a4353826901420aac5a5827b04da0a541068233134208fc42b87a30f3a125c242848d0cce26bc13b8279137604e406f806b00ae19d43ff88091082139c5d340df90ae26842b889b900f60f0c07683bb134e183c4208559100a1fe429980e102b6037c2dc808513520b845ca423f936e26ac08481a50346063c0bd8175137626a409c884b01521eb441f8841092e121433a86890ff213dc25084d8846726dc09989bb101a26bc10cc6670eba1e82099c84b026508364dc81b107a201ac102c3bb03fb015c09d867483ab26b411489b904d202840c981d506060c4418789b7133615c4330879d0152195c42b89bb08fa11ec4d3812f05920aac406827b0ab907561148269076e0f4c1ed81df041a2d2a0a2c051015600dc35189ad04521a9c3508029137209a40508065028a10c41db83c307b601b45a580630e060a4c34a89b11066064e32a84850c9d051602880ab006e1a8c4d682290d4e1a8401489b904d20284032830305ee0bfc188830f136e2cc4594899b0ae2051415682c905760f6c1668bc500d601b41dd805700c6017402f813b151219d4041827b1352))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x15cc42187f917a22eec31485910bf2201c40084a50ce9000e02880ab006e1a8c4d682290d4e1a8401489b900ca02541d083a3000626dc1818011001626c437e81930efa1dec1af8033820a269a005c065015600a44dc80370d421a9c35189ad0452014404a83a10746004400189b7060609a4050800b0d2a018c03681e505760f0c0ee81df05562d2c1da820904f60d9c1af840303e603bc4dd89af13421d8c3b6400b806e1a8c4d680291372000c4db8303015e02541cf8b31166e014405582290d4e1a8413480a100ca1be438187010015004613480a106d60dd40368b4b00c61c0c34a4003805226e404a83a307420e7402880370d4e02ac13480a100ca0234001805f00221a540318aad006601b40a3814b0ee203ec4d38105173d004602f80370d4626b401489b900060c0c028808d015e02541cf8b31166e02ac11486a70d4209a405080650df21c0c005c2ad05760f6c165806b00da0ed400881dd00ba0ba45548b2900162cbc59340338d4626b411486a70d420284031868500da00cc15d807e80bf00dc35189ad005226e4001830300a2023404a83a307420e7405582290d4e1a8413480a100ca133426a87010d2a018c00e84e900da06c403d80db03ca0aec1b583c303be0aac5a583b5041209ec09d8675094a017c4d38771107e01fe42587930f3202d44dd405f855609ec082812f06d2215c06084031375000e028808d005226e404a839916862d145a0839f16620e8c1d0839d015600dc35189ad04521a9c35082690142019400187870ee21dcc4d3802b00f22a245458a8f15262a5c54d805f0e060a2414a869500c600740368843036201ec06d80fb05760f0c09782ab04f6020c55684d3099a1354274807f163a2bcc57c8aff160a2c2c5888b17163e2c9405889a9018226ec3fe827d07f60fb41f583b5010a0bfc17082dc818315cc3d68ba90be203042dc8629135e266c08186670eae2d445b640b18ae6269c4dc82690142024c1da82ff06220c3c594899b165a2cd459e8b390162129433a87b30ffe20043cd8629091a199c081818b135e2dcc07c89a101c61522058c5730b722ea45dd896d0ff9024e09d83870cea26ec252857d1751020e2b989a7137216542d18147029603dc07f810302022684313862d1336123c2f685f7171a26a45a689ba80bf019405580a1005226e413480370d4e1a8c4d68051011a1dc44d3807900561dbc3b9809507322d0c5a28b41073e2cc41d183a104521a8415682c905760f6c16782c3059604bc035806d042215cc031805d028605240a6869501ee03d428b86f90e0203fc080831f155226844cd8b39167a2cd45958b2700160bfc18882dd05be000402a89a90a0e16e4294400b80ae2a244d689b9076a077409d82e9000e19d459480830101000e0578029137202541cf8b31166e0e8c1d0839d00a202ac01b86a3135a08a435386a104d20284032800300661be43818701055a0aec1ed82cb001601ac036830700ae017402f83b503ba2aa4544813b05d2001c33a8b29165e020c593808080671a5441f801d89da180a005c00300a2023401489b9012a0e8c1cf839907420e7405580370d4626b411486a70d4209a405080650592105415d83db059a0ae4165806b00da015c031805f02861a5438186fd012615cc3ce87a30cce26bc005875b02662684076801f134e02c4307827b108a1ffc33a400b935e26b411489b91376157c13b80b1006600f400e809103e20e1c1da840f05fe075c00540b1935e07dc0fc8007037607b45a74093935606940d3803d009a0424049879d0f46268433387610eb226bc4dd827702ee07dc0038058800701440468095015600dc35189ad04521a9c3508029137209a405080651096215c4dd80b10006126402685710ace1e4405a899b134e0afc4d140b1935a08a44dc826901420c1c3c78795016a0aec1ed82cb00d60ed40ee8387000e02c205ac2ab101a09ec32389ae8163015c4d589ad05920aec165806d0022050c02c8093034d000e02888571356212c4dd8029137202541d183a1015600dc35189ad04521a9c350826911de028403280b500d601b402b80630286221c34a800300be1c0c15682c9034e024c0bb805880070e8c1d082690142212c05a806d00c61a54035800700aa000c45480b1135102d60d882bb0466073a058c857135622ec42589bb11ea0e8c47583a1118a0e7447b88fb135a08a444688bd11aa09a446480a1115e1a1438186fd104a207444588cf055a230c47882c905760b34165812f036e073c03681dd043205341d8830f135e22b44728895133609dc28388cb03ee0cd413a409580a202ac01b86a3135a08a435386a1005226e413480a100ca02bc04a86f90e061bf438082ad13620b2415d83db059a01ac03683b70776015c02e805f06060bdc17f8311061e04ec5548a89136e2cc4594899b0cea15c413d80831352024459b8b2f164e020400380b1016a212c42b89bb039e26ac2838219036e26bc0fb86db066a13942718546816b26dc3ce87a30cce26bc0fb83350eb626ea058c82310721dc406f89a681032a245428059150e02045468b1d15222c8c54a8b1915322c4c54e8b0d15462c1c5598b0115762bec5618af515962bb45698ae315b502be59d8b3f16822ce45a282db16850246048800300b102560a28051015600dc35189ad0452) (ReplayFast.packedGroup 6 0x2c03086c30d9a00b402b849f098601dc4d4809f135615cc00dc87512ce006c286402d936a1b3436180031366005c13186ab006e26e40b183e9005a01340808107021a269c4d089ab0bda21d42dd84290c5900b600b8913136a1b3436186c90a060f1c1e1866d000626cc131800b00c2034406780b90176269c2b3802d00ee027c4d588750b7610a4313402d920626bc11183d30782098c0348091000a01240008059005e00c405b807d093600b423a81c5121e078c0dd80b2806f0f1c1e189b902c6002c00189b300c200da00bc9b50016000c4d98061135a19a4355812b0c76123c236846b1336058400b89b716d21cec1d289bb13720e84132801907860f1c01bc06d00de011404e805701a2033c1f480bb000a049402c4019876e0e4c1dc4017935a26d433486ab0c7611b44cd816108d6123c09585cf0016000c4d98061021e0c3400b89b90e76006436586c90d861b3405e89bb135e089c01b867700ae129401f89ab10de00e4397403f813e114c0b380748073266c0b085bd06ae26f45d386f117aa18c201bc9b50d9626ec36686c3135a1aac095873b0cd218ec24785cf0f521f7c3ed89a90e5e0f5c4d580298c4a006e1638626803326d44d686690d5618ec247812b0cf61f6c3964017936a26b4355812b0cd218ec236899b061a123c00b867b0e5a1f843cb8752802f26d400b8003136609944d686ab025619a431d846d13360c34087816108d6002c03086c9017a26bc11380190e761f841ae867706d6015c0374019936a1b343618017000626cc13283a1135a1aac09586690c7611b44cd830d021e0584235847f091e173c00584310ea6016c1db809f12ce21d43c683c70a16034426c80b9017e13d41104017935a19a4355863b091e112c22e86cb1375002e00d8019135a002c4da86690d5618ea005c01b0032005c4cd8029136e004c4dc8459001500a64d687410cd618e2009c9ad0e8e003e358812a8017000c4d983a102c6098400780130002070c16f8019135a010c01f801b007201840148307025618e435986630cd6197400589af136e26c415d83db059a0b4417a82fb051a01c41dd81c1048e015c09d83790cea0b7413d832303ed00a60b18261002e266c00c89ad0086010400d825f07b60f7c00586390c761d0435589b716ce0e6c5a5835f136226f4148877d0325002e334865d16ce26c2001c003003600fc02080430026006400b800f000226b4354899b05be1a8c30a87410e8e1d3431d89b7137219a432e89b513621164134838f00160aac5a58b6704f619e414b869900c6015c25b8070801726e44db83db06ea0edc1da831706ba0e641cf82e505b9000e03288af0156028401488ef137209a446480370d421a8c35388d5117a26b444680510006113422c845f0882118447989bb11c626dc45c89ab11ee23f409c808d0ae6002c34286870d061c0c37e87011116231447588cf118601ac03f88a3177a22cc02f85b90b6222ac456801d1126017426780870dae13f42bb88cd0c52229c41788390c2e23c440b881511c222d4338813b0eae1d643ad888709ce239445f889f0a1e14d446d848d111e226c05488830a3e225202ec45f0882118422689bb08b226dc03f89ab0ae62ef402f85b1003a16e44d38ba709b218a43fc848f092e0174422407f935615cc3b8860f108a1fe45e884d90bf218a2035c9b7135615cc4d689b913360c3c3a7806b134e1dc43078011108a20143d1406b933626b4114802b020202e406882bf01b2079c159804903ba09ec01081f5135e1d5c32040118ae601fa005c0ab005226e40018459136e117c4d5857300a2023422689bb0272118401b86a3135a08a445e86a111aa1a9c13480a100ca002c344868b07461ef446280110be2017c2dc899b061e1d3c03589a700ff1dc430780a9092e18a2035c9b913360c3c0158079020202e406880db078e036403583b90092015c094809080bf26ac316862509fa2e9a008c9b908b226dc22f89ab0ae611344dd846108820284008848f092e13f45e88ba70ff21794420862d0ee217344d3801d00bb01743c488150cde206202ec9a908b226dc22f89ab0ae611344dd88650eae1d644d789a10a1e03b407f852701b2035a00ec05d134d0046456888b13720e8c4688459136e117c4d58573089a26ec2308269014200445d38ba50c5217342f285f70aee136428788a7011213dc242847f08fa11e423b88c31146269c29a889b003a0c44187852700bb031428b401d937211344dd845f1356118422c89b70ae62e9c31485f70a1e223c2fd88b1113e129444388b7174a26a445588e911fa110447b88b911c623cc4468269119223bc45788d7003a09ec3688811100e232c45f88dd10ca1e7c478851b0a3e1dcc449889511be221200ec5f7134226e413480a1012619d41dc88090782192407689ae802326dc4d58573137626e404386d70bf218a441588310c1e205c40a89a70ce204ec3ab875909ce26bc4d0848d01da02a41e083070771002e05580291372000c22c89b708be26ac2b98051011a11344dd813908c2110401b86a3135a08a435386a104d20284032800b003a182c30286170c262e9c307869517a2021c2fc89a700c20e845e2828d038a188c015809902b2079412782bb0566025c0ef815104960c3c137837f133608c42dc82391352044c042400b9356))) ((.seq (ReplayFast.packedGroup 6 0x5c13189b902c60e844da867d0d861b3436589bb005e0f0c00c8303136e0c3c4cd80370ae20bdc0ff8159084e06c436489af04461b3c00d800b00c2027c22783bb06620e0c1c384a500b616e42d68579025e269c01e877117b100f609789a7136e26bc4de818d034a069c0a8803d02de10141fe81f9022e1084211831b06b6081c3bc835480b726ec227809f060626dc187899b0ae219b40b1805110ea215409781b7137a269c4d0818d0a0e0f54289852880a326ec227809f060626dc187899b0ae2058c3ce879b15ae157c3b385150a0e014409789a70ee2144c4de818d07a90146133819d0b3a053a01bc9b9006e113c1dd8331070e128a01bc57100b626d2017c9b50d9226bc36686c30d961b3c33e801b000626cc4dc83a102c6005c131800b00c200bc181830f136e266c2b88031006e014402dc9ab10ea259c2e282130a22189a028c99b08d226ec4dc809f089e01dc02b83e9066216fc1dd85230832141c02d4037936a00c42b886cd0d8619f4037806d00ae027c1f489ab0b7221d44b38365058e1892018c04b0a0601b2017c017136a1b244d782230d9626ec33e8003136626e41d0816304c6002c00c83c707a60f7c01b81dd03be07340e280690062140c00580031366005c13189b902c626d436589bb074200641e986c9135e088c33e803703ba0f1c0ef81cd07be071403480311362106436686c30d9e006c030805108d201942b8809f089e01dc02b83e9066216fc5dc802f019501964da89ab0ade21d44b385c504260192034c9b10cbe1b2c4dd89b7017a112c1ae8367020a269c3bf82bc80a326c44da86cb137626e400c83df078e1b244d782230d9a1b0c33e899b00a201a44db80bd0896043c1ae4069935626d42b9887512ce00e4032c6ed09b101464cd89b1137200641e3810d089e034456080b9134e011e3ba81d28073266c2a6850a806f006c00189b3002e098c4da86690c7e11b423580371335006e00189b313720e840b1801704c626d400580610622006c4db87530eaa08ac33486ab005a1b2c36486c30d9a02f44dd89af0032112c1e183df15820d744d58045009a04140858505154201dc4d389a10b8a015c21483e90bda18ba016c9b9136a0ef433c8b71049a015c1dc859b0786219c03b809f1355006e4dc80170622058c00189b304c626d400580610cda00b44cd874100361abc33e803900961204244871700da0cb40f28050807326d400d867d0d5e00b44cd85710e8226e400b8311000626cc1d0816304c6002c030803900ba26ec00c83c307a601b40378047013e027402b81dd03be26ac33a8007039a21d42dc80590b0e189202ec9b50cda26e44d9826310c21eb4398867500ae128403780f103ca093c1e183b90032017403280eb135d01964d9822303ba077c0de82e9039a071400089b1072a1bbc1c88379048d0176430857d0b0a049c090881710261afc3ab87590eb60d944d789a10212007c0744039936a006c33e86af005a266c2b887410cda26e400b8311000626cc1d0816304c6002c03089a900ba2184398806308660f0c1e783d307b200e4036806f0a36011c04f805503ba077c4d581cd039607142d8800113620b7c11b80c90dbe1bb437586ef177a26f412386290336053c0a880c7022a08c41398421083a10fc1a3877705ba1e7c0dd8757135d018e131805d135226e41dc801902760e141c5867500ae12940378be9099e134426f81e5065a205c11181dd03be06f40e681cb038a00044d882df0dd60b744de83f10ff501764d489b9137600641c383c30f6601bc02b8674803700b44cd85710e8226e400b8311000626cc1d0816304c626d4005806100821b3c36586c90d861b344dd89af0032088c20c83c3078e0f4c0ee81df039a07144d880310a06018c02e83e90986006a02ec99b08d2140c4dc80031366018424f85bf066201742654063936226d4336872f0f16064a02ec9bb133615c437686eb095e26f42cf85a3086e0d945cb805b97722682018c9b902c6000c4d9801704c626d4005806100da01bc003804b013e027402b89ab00b219dc1f488750afe00c42864041936a016c1de402d800626cc4dc83a102c6005c4da800b00c200b44dd86cb0082016e5b4867916e2136c28184a4808326d443086cb0cda26e418889b304c618cc357874f0a3e15c401c83b7077204ec33a805700de079412780410e621204244832d00a3088c0ef81c5030101064d98263008226ac22189bd0de61bac12281c5136101064d98263008225942218245137a0714021c6eb136101065c78b9909be129201cc9b510c219b413183c307a601b40258047013e1cc40ef89ab06ca2e3c27a81c5177a1b7c4d8402d9372005c188800313660e840b18263136a002c030801907860f4c016874f0a3e15c4290802f00da01bc0258047013e027402b81dd03be26ac00381cd10ea01643128387006219f433a8587101e1eca018c6770b0e0fa2017c5711372058c00189b30742005c131801907a60f1c1e189b50cda002c03086af0a06241c48683bd0d921b0c36689af0446077c0e289b10036132c25784eb09de194a00dc9b50a061abc0b18057093e01dc4d4809f003626aa016c9b902c6005c188800313660e841318019136a1aac31a8741006e00b449a83bc805b26d400189b3002e098c35580370a060f1c1e189b902c6) ((.seq (ReplayFast.packedGroup 6 0x1b2c4dd86cd0d861b3c00d86ad000626cc131800b00c2125c242848d09261264334866d0e1a197c39089b7136202f40e28037007a012c18183090616266c2e385250fda25a41d785a50f85012e4d981c5136e098c03081df03ca079c1b9804b087226f45d38969154a2ec42d98039096201b426c809b09ed012e4db835d06ce0114082833900da269c4de860f176100f64db82231366098c0888453007a077c020c37306b900f64db84530222027c11189b304c6018418183090616266c2e387eb0a4614943f687a90a1e0ebc2d289a90f8600741408177174e104c2088417035a18c40368361031614dc4968558806f26dc4d78223137626ac04f811108a60d6433b805700ee06c40f281b70346077c4d0817702fe0c242fa89a90a0e266a016c9b500361ab400189b3002e098c00580610cf219ec5b880570f4e1eac4d4859b137600b4017872d0e66124c24c86690cda197c4d881c5053e013c4db803703be0c24185803d1356027c088845302ee01dc0d881a2807b266c02b89b300c2171c2928be7075e169412287c3049e20d403b809f0c4d00de02b89b300c2079412c806f00ee0914261849d013e0eac4d586250c4e26f437082c6805f1ab45b889a90cf621bc39b89aa805b26d44d983a10fba1cb4399866d0cbe26dc4d883030896071414f83bf07b2091200dc0031366005c13189b5001601844dc8163074200bc00d89b7060608ac01e802d0cbe26c40e281df07a601041dc86af049900b600189b300c2002c00b89b902c60e84017801b04c626dc181803d006e269c11589b5005a1abc02081df038a26c423d86530ca21bac3bf89bd087e2a841db8045171501064dc81e507a6012a01ec9b50cd21aac0164037936e08ac4dc830304c626d401b86af005a093432f83b913620f4c5db4037936e08ac4dc830304c626d401e83b70772116c21f813b135626f433a8505006e015c4d8806f038a07940ef403d936e0414115830304c626d41e183d307be00c403681df013e07144d589b1006e26f421f8bae806f197c42c86eb0e61006e017801b000626cc4dc83a102c6005c13189b50016018402086ab0d5e00dc4cd830f007a269c08080b901a2036c1e3804b80de07f41dc403d93720c3c4da866d1366098c01e804b136208740e281df03ca0f4c01883b710ee1cc2025c77508f6195a01ec56713720c3c33689b304c61c5402586eb0eea26f43d2879d03a60ce44c8822b087e043c1db83df06d100de4da802f00821abc355866d0036000c4d989b90742058c00b8263001601842b880371356141443a8731007a269c02586ef0eea2f6c0e98303045607140ef82590489012e4d98263136208740e2829f048a093c12e825900da077c01a8303041e1de43ce403d936a19b401b89ab10ea00bc28287310ae20104355801b000626cc4dc83a1002e098c0058061007a08740e2829f0056091412e825903be0c0c3ce864d06a6083a01ec9b50cda00dc4d58875005e141439880410d5e000c4d989b90742058c00b82630016018446089b10dde1bac4de8195007a10fc19d804a807b26d43368037135621d401785050e621bac4de86ef119e1bb436f857100821abc00d8003136626e41d08163002e098c005806111c61e743cd864b0eee1dd446f804b086e26ec3ab8759007a26bc00f89a0809726f44dc841f084e10cc102806e807b228c45a88f9136a00dc4d5887511fa141445c8571005e0104357888d0d5622f4336801b11b2000c4d989b9074223a40b188af11de005c13188c911a6018444488c7177a1d5c3ac875b11662e4431488bf113e236c2dc85b11156143c456801d0c42223c44984cf0bba17642ed84a508ea23c4453889b110e19d424d813b1016147447288f3112a220201bc571136a00bc02086af0d5619b400d8003136626e41d08163002e098c0058061013e01b40d8807b03ca093c1e1803710c20144398804b1352018c181879b007a1d5c3ac89a7135e26840c581030446007c0ba8049035a00ac22189b10dd626f2028c8610cda26cc24084890e2e0cb41118181038a091414e89bd03be0c0c5ec879b0ee21d644d389a102062dd2025c9b510c200bc02086af0016000c4d98061002e098c4dc8163013e01b4127807b084e1aac336801b07420174398830301521e6c01e87570eb2269c4d789a10316040c111801f009200ac4d886ef0dd61ddc4de8443083d00de4da802f00821abc00580031366018400b82631372058c04f806d0786093c0ac8427036215c4336801b074226ec227801907760c0c187813b070e19d44d480370a0a21d42dc879b007a01444d3875d0316040c09189a0806f15c44da812f036e269c4d08037007a21544de818d034e0ff42108423042a1de40e9403d936a19b44d987310f3a1dd44d881c5053e091201bc5070ae219b4244848f0e56148c293879d0af6154c2a7402f8036000c4d989b90742058c00b8263136a19f436586c90d861b344dd802f03620f0c00c8303061e26dc4cd866d0ae200dc02584890a0a1c9428184fb13561e6c26c844f0abe1d9c1dd812f036e0cc44d384a50a5e141c2f4854e806f005c4dc8163136a1b2c4dd800313660e84131802f0786006418189b7061e266c2b8866d0d9a1b0c364867d003600dc01e89ab10ea1e6c2af876700b612941f4405b8b722e0a01ec0031366) (ReplayFast.packedGroup 6 0x13c0214035806a00344cd810d013e26d4282801b0d5a00dc437872f005a1b2c4dd80031366005c131800b00c200e402289b10dd61bbc4de83ab087a01044d48177035a06c412b842b00ee0914123842100aa07341f14041800626cc4da850500361ab401b886f0e5e01144d886eb137a0eac01686c30d9a1bb426c80610016005c01a800d1336043401c8041013e098c3d48bd50cee18c402b8601085201dc4d381590172053a022c0031366018400589b5002e006c01680370a0a1ab4437872f006a00344cd810d0072010404f86cd0d861b243658263038a0a7c02289a90f5219dc02b8077049e09141d083af176501164d9829f038a266c086809f1376098c0308177008a26f41d5843d048a095c0d64045937605dc4cd810d013e14144d786f1174e136431885e31342007c19980a50ece03a407880f300da06645e7892b170226da020c09f10de1b244d782230d9626ec35682630b7a17242d789a900da05dc0d88217035a114c21e89b7137a1e7437986eb007b1dcc3b889b1134e0714015820e807300d4006899b021a027c4da850500361ab401b886f0e5e00b436489af0d9626ec36686c30d9e000c4d9801704c6002c03081a1031a063c0cf89bd0de61bac37889b109b2071401c86310b7a17242d789a900da129420886770f560a0420389b7066a2e0201cc99b136617842f189a91342007c19980a501d203cc12980d5027e0912006c9b50a0a00d404f89d700361ab401b886f0e5e005c01686c9135e088c51786cb13761b3436186cf000626cc1318a43001601842b785c713fe010426c8039001a022c318874b0bc2178c2ea85d70ba626a44d0850f0212007c199803d13e211d43b389bd138a299c37589c714da26c44e48a65038a272c52d8a1b139e29544e98a4f13b229244ef89e513d627cc4fc8a01140a282c5098a1d144a28c451c8a451496294452b8a5f14d229bc5398a77008a28240d08a81150629f453f8a7914f629d45388a6b14c229645298a4d148e28ec51e8a33146e28a4139837d0462288c1fb81ed07e901164ff89cf13a627644ef89e513d627cc4fc8a01140a000c4d981c5143628fc51a8a2b1442285c131800b00c2283c5068a07142a28645018a1f142227ec4fe8a27145a06f44fa89f71466288c4f689ef022a29040f681eb13ce27a451b89e113c608c44ed89dd046e08ec4ea80cd000203944e8852300f212ec4e640418b8e15bc437850513661bd427a86ed0de218c44d889bd031207141d5818d087a09142da884d085a26dc25a841e801b006c2e389ff0ade26d42828035013e275c356803710de1cbc00b802d0d9226bc1118a2f0d9626ec36686c30d9e000c4d982631486002c03084d9011600e431885e10bc617542e989a91342042400f833313e211d43b389c514ce271c53689c914ca272c52d89cf14aa274c52789d91492277c4f289eb13e627e45008a051416284c01e89bd0dd626c40e28a1b143a28945188a39148a292c5288a57001a28240d08a81150629f453c8a7514e229ac5318a5d0e8e1cf40ef8041136d003651f8a351456000c4d981c51436288450b89eb13e627e45008a05001601845068a0f142a28645038a1f1422280c5138a2d037a06ec4fd89fd1466288c4fa89f7148207b40f589ef022a28dc4f4823105c608dc11d82dd000203941a580c3075a003417982f0807b0ccc00f8109013e063421e817d036206d42098077023e2ee201cc4d90b8e15bc04f85050d5a26cc030819d0c022e9c21484af137a269c1d582a1087a00e420f842700da01dc234803b80ae132a01cc35106762ae201ac9b50a0a006c356803710de1cbc01686cd0d86005c0058003009600d42b785c7005100d643785050d9226bc11186cb13761b3436186cf1366098c030899b0076010c01485bd0b6617244d4803d0c5200e426c86f109e626f437689b30756266c03089b1053e0914127825d04a201b401a8045041e03441a6834f047900e60c2899b007215342f180f31342007c1998b788087266c36589bb009a15cc2b289b7134e02f405c80d106da2f941b189bd067e010a01dc86f0a0a26cc0e681cb038a26c437586ef0dda26f426c83ab0076120c2b985650ca2269c1a887828077022c4d782231366098c0308029007216f42e480db040209444d4806f00da091c02a80530076026c00082df011e0214138822f03f607e40dd832505b9012e45c89b50a0a006c356803710de1cbc47e802d0d9226bc45f86cb137623d436788cb0d9a1b0c45780031366005c13188c911a6002c0308889118e013c014804b0b8e16f42d985c90b5e07640e28897133622ac25288ad111a236445e846f13620c3c18488870cee1bac37786ed11da238c4db879d0f361eac3e588f9119e13643ba864b0eee0cd43b388e511d6178c45189a7003a126c46f88db116618a40cb88930a7615042a286bf0bb222d444d888f113a23c4453887e809f15bc2b9899b061226da025c9b50a0a006c356803710de1cbc00b802d0d9226bc11186cb13761b3436186cf000626cc131800b00c200a42e385b30b9216bc4cd8309136e1e6c19a8767007a18a42f1854309b21bd437884f3137a126c1d5846f048a076c127825b03ee00ec036403d936613d45d3842909b226f44d3860707560a8405c824504aa053a01bc017136a00b436489af0446))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x26ac4cd89a9002615bc3d48229001a001c33a801b00f603ec15d836b005226f41d5828f17de0ab44db887908761cf44dd8be70be21f0c2d0862c805326ac4cd856f10a600b4313862d091e17c42f685810a4626ec4d0874b0e7a26dc0858028805b26ac429899b0ade185c305860f003a269c01686250902123c24b852517122e5c3a589b71342039c4d881810cb21942016c99b0ade17c42f685811376268429480ff0e961cf44db802988a2155200fc9ab174e007a003c15f135605844cd856f02ba26a40b189b902ca001c429802900be007c2f78ba68053001c002827b0006058c0af816502ba26a44d58161133615bc00689b9002608a44d9826101421b1c35d89bb00520a344d8819300461dbc1ba89b708a20aaa014c6c713761aec0b189b902be26ac0038853000a09ec001816502ba26a40b0899b0ade003400982290f5226cc13080a10016018415982bb05960b441ba801b0cee1ac401181c5048a077c1d7874b0fe1008e4d881930efa1dbc3bd89b7134e1b54228810506c1001e002827b0006058c0af816502ba26a44d58161133615bc00689b9002608a43d489b304c202840058061137a0eac14782b305760b341688375048a07340e289b1003619dc35a80730122001c36286c70d7626ec0c9843b00461cf443587770fe22d5c09a87c2804726bc4db86d5067a07dc0eb8366800f057400189b300c2002c00280a104c226a40b1815f02ca26ac0b0899b0ade003413d89b9002608a44de828f05660aec00d83ab05a209140e687a90cee1ad40398091038a26c416680230052021c36b86d309ca01644dd89af0c4a001c43581f70daa26da014c00302be26ac0b1816502ba26a40b0899b0ade00344d98005137a0a3c4dc801300c209841d5827b014208a415982d1048a0714011800b0576006c0e687a90cee1ad403980911362072c12382c1059a1054014885d10e621ac4dd89b701a61b5431785f317aa17b42038409011226841bc818302160bac0744029936226ac00f82130c4a00a426c85f109e21b6c32d81808047120424b84f90e12060200fc9ab0c4e18b42f08bd08037015c24f8072801b26e43d489ab13661ab4282886f16e2189c00687ee802f0ebc3e14005800626cc4da801b0d5a00140b1815f02ca05840ae89ab133626a4282886f176615bc5b88627001b0ebc36186cd0b422e9c3e140058036000c4d9801704c626d4030802d0d9626ec01b800d13560014011801f0222040c4db8b65134e01043b887750ef226f44d883ab087a0a740e2841f085a091200fc023000a00344d5809f006e26d401686cb13761b34361801b0d5a000c4d9801704c6002c03080310e7a21a400f8711006a2d940208039036201b403b85cb08d2015c26584ef095e24742d387ec808306340c589bd0ee2269a01ac00313660184005801704c626d400d86ad005a1b0c36686cb137600dc0068005006221a400f80231356027c36780bd08a60d6433b805700ee06c401c81a3036e04bc0c6818f02ee05fc4d089a7137a26a428387710de208fc29784d88063008c00689ab013e005c4da802d0d9226bc11186cb13761b3c00d86ad000626cc131800b00c226dc05e845306b219dc02b807703620dac01c81a306ba06340bb874b060626f44d488510b821faa011c00d1356027c00b89b5005a1b244d782230d9626ec367801b0d5a000c4d98263001601844cd810d004626dc05e845306120d641ae867706d60e22011c00d1356266c0868005013e00dc00b89b5005a1b244d782230d9626ec36686c30d9e006c35680031366098c005806110d2007c01180bd08a60c241ac867700ae01dc0d880db049e0dac01c812f01a20da40c689a7027e1de44de81d30de6009e0e282448047000c4d980610016005c13189b500361ab401686c30d9a1b2c4dd8037001a00144d5899b021a21a400f809f0d9226bc1118023007206c40d981b903d2095c215806d00ee015c33b87a91352009c4d380b901a22d4c06a830f023605540a983af0b6e1fb2013c9b3004e26f41d582a1087a09145b581c503a5009e375877113622f640e2873b0e7e077a011c869021a26bc11189bb031a063c0c589bd134e1bac3788771136213645ec879f038a1cec39f833503be1d9c0f3852f16a602fc2ad401f9356027c4da872f090213ec01884d9036200e40c6818f031626f44d387710ab2177c4204005806e26d400d86ad002e125400f899b006a0014184872f10d226da00fc04d001a26ac04f89b5005a1b2c4dd86cf00361ab400189b3002e098c00580610ae2158c4db89a7017a114c0c581a506b206c41c48676800b013400689ab013e005c4da802d0d9226bc11186cb13761b0c00189b304c6002c03080af133600d418482f9060226dc5988b290ada159c59b89a1134e2cbc00f817b031602e459381ab035e06c40d9804916de01dc06a8027004626c402b8005014a1bb40408aa8806b013400689ab002e26d401686c9135e088c36589bb0036000c4d982630016018401a818b134e159c4db80bd08a60d741b88560806b01344d5809f0d9626ec356803513521ea433b805700ee06c401cc1ab030e069201ac99b009a26ac04f86cb137605dc0d581b1036601dc0678057014a19dc4d0856d07ad003601b8017136a00b436489af0446006c356800b0a0a21bc397800d006a) (ReplayFast.packedGroup 6 0x284494811102ee068c0d8841300ee015c33b86090cf1006e4db89090d6a0144281891b08d2004c4d48043136609840508061003626ac437806f0ade18944d3801d020a14ac287853d007626c4146806b038a0cfc015821b041d00ee4db85030cbe1b5424d835d08f20dac257803b00ed01be4d5886f0d6a0144281891b08d2010c4d98261014201842b18bb10c1e249430689bd095e0eac14784cb0f86015c3f780770ce6109c0f282bb0916107c035848d08fa254432889b08037098405089290035016e3d386cb0cf5006e4db811102ee068c0f4837100d6016c1ae4015806e1ad400489a9000a010c003800313660984050800b00c2266c00a801f0f4e1eac4dd806305760b441b780570cf209ec033850100de006c03889b70e7e21ac09587ed075e009c4d886610f361e742af80290146189a013c28d004d01c6184830d025501be16582bf1336019408e89a7008201ac335846b0e7618fa035cbb7135901961ba82bf133626dc087805d019e0d74052832706562d22031c2ab055a203413d828d052226bc4d8865b0c8a11f4329405d935a26dc165837503be0d740e2805b8daa26c2029c2ad17de0a3402589bc802b266c01b86b5000e001405080031366018448d850300a226b400a89a7020202e40298309062a26dc43487ed075e1f0c02c8929031604bc0dc814e80b326dc4d5801b17b600a45dd4053935a266c0028043000e000c4d982610142002c06880db057e079c1b6836f03be015c0e286770cf21e9c13d871313760adc011828f1379005600286b500a226b448d899b006e010c00189b304c2002c00a895310d219b40208567051a071402981df0e7e1fb43ce8055875e1dc43e14053800626cc002826101420794165836f02ae0ada00ac0050d6a01444d685031236266c01b8043000e02840058003136e043c1848751002e24a400a827b0e4e1b2c05e83590fd5005e4d989ab0aca21bc31387ed0c1e005a028c93308d619a431d40378d6a00140218007000626cc13080a1001601841d08955123a00dc4cd801308d2007c3d5804f077e0c0c4db8b89003a010414681c5055a0b44122404f81420f0c1ed83f8809b04440bb81a2803f028433b867b00ae09ec00f8076806f000c4d983a1000a010c0038261014200dc3d587e102560c3c1df83c307b60cdc1b74037800626cc0028261014219dc33d805704f60dbc00fc2bb055500260028043000e000c4d982610142002c030801f00da06c415d8009135600dc4db811108c60694097818d134e26f4025828d17860adc356827b16e1012e4d8847b0ef6090c3274037801226ac00280a10016000c4d9806104c2001c00f806d057606c4021803716e209ec02486cb13761154097803f856e00e64d3828d008100de00489ab000a02840058003136601841308007003e01b415d824f03ca06c43d480430d5a1ac402489ad04f619d4250800d08be11542338449055226f400781c5048a077c01ac3af0e7e1fc2007c9bb135626c402086610ede269c32881930316040c23c86fb035613642fe87f9102d0036050806104c201b40d8812f178601044d34009800a02840058003136601841308007003e01b415d87a9008600242b7800d001e1cf4435804d0f52010c5b887eb04f6261c22f82aa801f00242b7800d000a02840058003136601841308007003e01b41b587a9008626dc0888463001e1ab4437898716e21fac05e874b06b9003e00280090ade003423180a10016000c4d9806104c2001c00f806d06d60aec3d4804317de0aac4de827b10a600e401a8675137612842f8804b102d00264cd8037001200fc4db8309061a003c4d6403f933600dc004801b001a0014050800b000626cc0308261000e007c03682bb0f52010c435873f007e0136356804904f619d4250804d008f0ab45e1828f008d013622a8449137626f42f888170072012e3fc8bd11751012615582b308920a34023c291008b03f44de403f82560c3c3f54037809a0434006400993360014050800b000626cc0308261000e007c03682bb01b61ea402180d1019e02e405d89a70aca003401b805700122dc413d803f136e010414682b3056e1b2c22a89ba807f09ec050806d0576118c13582ab1376261405e803e80130dac15d81e500861ab435889ad03ba077c1768009038a00040e181bf008226dc23182ab03e60d72020c047136100de02186750cee09ec35682ab0566118c224828d136e26f43b881d2803f1ea435a849f0ced006e2b989b70ade266c027830d0a1226b2006c7a9000a010c003800313660984050800b00c2006c33a867704f61ab435a806d0576003415589bd10e6007c01b84e500bd006e3d480050086000c4d982610142002c03084a10036093c15d801f137a0eac147800d048a09ec33d86ad0d622fbc15689ad136e21e414281c5137626c42f888171722198431686bf0902194a00fc7a90086214c00f80410071010e11482a50d6226b2020c6ad0d862dc201cc36b057600dc01c82b3055a0a144dd85f10fee205a01cc28d05221a7c01187f7137500de1b582bb04f61b1c35d82b313760a34011400d800626cc002826101420a3c15982b70882003201ac26101422f0c15680318522008a016c441173900a64d983af0b4220c43e14007800626cc00282610142002c030816302be05940b0815d1372))) ((.seq (ReplayFast.packedGroup 6 0x2c00189b300361ad4006401b936e002400380031366001413080a1001601840368017036200562e385c1135601344d4400d936e010c13080a10b96172426185c3133626ac33b8679135201c413d83d700ca0aaa004c0050086001c00189b304c2028400580610012005403680db03ca093c15d836b001a008c4db801b13761e9c00986ad0d6200a44de803513620104330876f0ca2269c24181a901521cfc0964035935a21b44d9806b004e0ecc01a402984c202841478449056626ac13d8675094a13f42fc8b90803726dc436804313660a1422a843b089a26f401b89a700620acc35689b7135615cc33685051776006c096873d035200a43f6401b935614144db873f003500de4d580410c1e0a345dd85050565008e4d4846308a2111423289ab137626f43d380130d6226b42b58023006619d425284d10bf2017a019c6c70dae2e9a011c9ab0c4e18b427e84f9094a2ef43638674802719dc13f867a801b0014050800b000626cc0308261000e005403682bb0012010c01980370ae2004c4dd87a710b609ac33d86750d5a12945e182ad001a13f42fc89b1051e0a443188817137a20b40c94013806600dc39e8571000a02840058003136601841308007002a01b41b582bb084e06c402180630d5a19b400989b10082269c097802316ca1ddc3b789bd07560a3c017c195083d008e2828869136625ec4cc89850fda0d941d787c3106a008a009c6ad006600dc39e8013000a02840058003136601841308007002a01b41278027074200ba01bc0050142002c00189b300c20984003801500da0dac15d8009008626dc01b86ad0cfe2f0c15582ad00c62fbc02989b104f60a444dd89bd134e19d40c988490efa041425284df06c20cbc4094037800a02840058003136601841308007002a01b415d8037136e00cc00980050142002c00189b300c20984003801500da0dac15d8427036200244d4804300c600ec01c83030e9600bc4d886d5008e269c082836117ca0d0c4de82430325011e2b18046805f00cc00980050142002c00189b300c20984003801500da0aec1278043051a009c15b83af04f600bc3f640479362012c23d865f137a19440c083ab051e1a443bf871f0e3a26ac3138611083d00e64db836b03ca01ac4d880390daa269c082835c807711b43a386690c7d00e64db836b057626c4025847b0cbe1b544de8651067a0d9a019c0050142002c00189b300c20984003801500da0aec021801700661ab40234033802a005c00280a10016000c4d9806104c2001c03682bb006600de4dd87a704d619ea019c99b0576093c21381b1008626cc03188690cda00ac019873f02560c3c3f683af004e26c402089a7025e14142b9879d0eee1dbc01489bd06ca0a3c0c6841e8067266c15d81e501b6010c08e89a700820a3403582b70e7609ec13b8486805719b44cd81e501b601c408e89a7008201ac4c7873b0c79005e4cd80050142002c00189b300c20984003806d0576036c02189b7002e1ab43588053135a269c184811c802f266c4db810f000a0284005800313660184130800700da0dac15d80db008601c408e835d134e014c02d80bd137607bc33c832709ba0cb200ac005000626cc35a8015002e00ac4db857110da1cf401989bb0f4e19dc33d87eb0fea127425f86c70742247422f87c3174a26aa019c9b70e7a21b42b884690d6a115421d844d13562ec44de87eb0fda1404305860f0052188c3d3801d02b61e8c29f852c80571ad42318451088a11944d589bb137a14042b787a7154a189433d86130d8e2ef200bc017002a1ad400489a9000a010c003800313660984005899b005626dc436803307661cfc3f587ed0f4e26ec1428455087626ac4de85010ae62eec3db860f0c2e00a44d3879d020202e43308329138100ce4cd802b136e005c00a86b5001226a40028043000e000c4d982610142002c01989bb0f4e19dc33d805704f60dbc06d82bb023a00e41594033933609841428455087626ac4de85011776182c3078617134e040405c811d13820db4018c28d006100ae00a86b5001226a4003800313660014130800b08c611442228465135626ec4de85010f4e19dc33d8057093a1b1c1b78ba501b6046200bc0150d6a00140218007000626cc130800b1236140c028805b12ba26ec22a843b08a226ac4de89b71776183c4d3801d0056005c2348909171100ae2818955129a006e02c87ec802f266c08e81e706da01ac4d886eb0045005635a8009000a010c003800313660984050800b00c200dc00a801308d2005c00f87a70f5626ec03182bb05a20dd403b80570cf209ec0338501099600ac00d873d10d61fb41d785a70f86009c25784ef0045006e2b782d1135226cc4db801b0e9601c429185250a1e168c00e84af099a135423b86db0ad2196c4d8802707560ebc4de88530fd9006e4db89bb1366017400d8032805711a44d980610e8e18fc48b8663095e133426a86da803726dc1ba82cb082a26ec4d9805d00d604444d8847b0daa0d9c203877f030a193c311862f05221aec27a8708802f005423480370d6a001400189b31236242400b85710e7a254c434866d17122d943f680550039005e35a805b1376001400a89090a06246c2348037001226a40038003136609840058061136e006c3a5802b1356005c2b7801d0a4900ae35a805b1376) ((.seq (ReplayFast.packedGroup 6 0x26cc030800b000a02841308007001226e41d0800d001e0044009801508b21104230845f089a26f44d589bb0ae6005c03686b900f6036c12782bb0cd6091c00d8019043e0c1c159826f000100663cd879d0eae1d643b889af134203b44d34001800626cc00489b9074201840028261001a003c050800b000e004400a845908c2117c22089bd089a26ec00b806d049e09144d5857300261ae406d801b03a20064123866b07860ee41bc8231046e000400e8741133604b44d3877117ae26840538107019d0076335879d0c721dc42368140803719ac4d880410ede269c3ce83070e8204b200cc66b136618cc013879d0ede26c200bc9ab0ae626cc13086b3094e132426289ad0c4e1894114861300662ef433a87f710121a7c37d883913621e8c01381c5060e09640ef40158006002c0028007001226e40068011002626cc00783a104c20284030801500da1ae4218824f057619ac183824505620ab40ec827b044a267c2ae40158006002c0028007001226e40068011002626cc00783a104c2028403086b3094e132426284c7135a08a415682c9085e0f6c168825f0776009c187813b136201044cd86750cc2269c5c6812f003a24542ce8bbb0052064c32886bb08f21c22009c9b30742098405080610d561abc38c89ad00da109c12780271362064c3b789bd088200a2008c00313660014006800f001226e41d0800704c202840058061002611344dd8015002e01b415d801104f61b4412082b280230014050800b000626cc0308261000e005c03683c3049e003400489b90742003c009845f135615cc22689bb088226f4230845916e209340f783b909a213f42fc8307053218a409580110b52009c187801d13621dbc1574017800a00244dc8003136601840058261000e0e84006800f002611344dd845f135611044de80170d0200cc17e8676802f00244dc8005000626cc030800b04c2001c1d0800d001e004c22f89ab0a0215cc22689bb088226f423080a116e2093433c80570986130417e80770c4a182c307861702b20f0c2fb89a7003a053c1dc850f01720c1c296899a802b26e44d98261001e004c22689bb08be26ac22089bd08c2028433686cb0a0a093433c873900ae1bac03b89b1049e0f0c01383b9060e04aa009c0a10026005413d82b70562089436489ae801f0a4400740159372093433c83bb00ae0f0c03b401393720aec1ed80770776015c198400f851e0a34022400d801226e400380031366001413080a1001626dc22c800d001e10c41818305135a266c236858f0d5619745e189b0801f26e44db8459045a1acc35789ad0606097c1e983db07be01ac156802d00a626c414889bd134e064c3be810506bd00360028009137226dc22c800313660e8400382610142002c030800f00262f2c12f800d078626ec03b86cb00ae19e2009c9b9060e0c0c095400f93721164116801f009e04ec1dd400d936e08b44dc826100a225644d683bd060600641e983df00d601a2004c007000626cc00282610142002c03080430012003400989bb0f4e217c00a86ad0d621ad403681b100f6079415d8017136e006c4d58449009226f413d86750042269c081818b0356003c4d4817502f22eb44d0400f935a26ec3d385c1094215ec4cd800f102607145b7875703c207d44d74021801a001400189b301420984021800b00c2001c00480150d6a01b415d86b1002e26dc356801b135601241548449137a093c0f2807b135a1fa400989bb10be01042b38771004e07143d18133074e09240f08757134209bc4d7810916e608c40de80250d81006e00189b30016001400380430012003403080150d621ad400b89b70142098403680db0fd2004c4dd885f0ae6171c2de899b1352006c4d381010172035405280ad134217dc3ac879b091a151a00dc0090b7a000c4d9800b000a001c021800d00c2005435886b5002e26dc2b980a104c201b415d824f135a1f5c3f486ad002626ec42f87a700820a3401382b3075609ec4de86750ee2183c252879d107e133426886610e15005e050806104c201b40f280db135a118c22289ab137a171c2de899b1352043c184856b17d6047403580bf134e26c4307847b0ef6155a00ac01313761e9c02182610142016c33b867b00ae1384261827b00ee129415d85bd1356118c02489b68027010c13080a1050a115c22a843b08a226ac4de89b70ae616f42e4806d042e0aec1b5803105661ab433680130fbe04ac3ce876f0079003600480050086001c00189b304c202840058061001a26ec00a86ad0d6a2f0c03689b103620aec156828f052226f40c9804b0ede269c0178016802b1e9c021805b003d00360028043000e000c4d982610142002c030800d0d5a1ad44d28062801b003400480050086001c00189b304c202840058061003601b40d8842700f6093c15d836b00c621a433680150046004c3ef812b00561e7401480210ee2266c4d3802f8b8e04ba015c5730ace04bc4d34021936600a401887710ede0adc4d389b104f62dbc010848a805326cc4de83ab051e009c4d880410eee00bc4d34023801200140218007000626cc13080a10b7a2dc4097827b007d00560d880150055006e00480050086001c00189b304c202842e585c90986170c4cd89ab0cee19e44d4810d02ee09ec0d1806706e20adc1478031137900360048007000a) (ReplayFast.packedGroup 0 0x6))))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
theorem cert :
    (ReplayFast.runProg 6 (ReplayFast.evenMask 15) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by decide +kernel
end C6R7Literal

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
  rows.all fun t =>
    let dst := Replay.readBits 40 t.2
    let delta := t.1.val ^^^ dst
    decide (t.1.good root) && (((delta &&& cut) == delta) && (prune t.1.val delta == dst))
theorem checkAppend (cut : Nat) (a b : List Row) :
    checkRows cut (a++b) = (checkRows cut a && checkRows cut b) := by
  simp only [checkRows,List.all_append]
theorem checkJoin (cut : Nat) (a b : List Row) (ha : checkRows cut a = true) (hb : checkRows cut b = true) :
    checkRows cut (a ++ b) = true := by
  rw [checkAppend,ha,hb]; rfl
theorem cutSub {f : Nat → Bool} {delta cut : Nat} (hh : delta &&& cut = delta)
    (hf : ∀ k, cut.testBit k = true → f (k/2) ≠ (k%2 == 0)) :
    ∀ k, delta.testBit k = true → f (k/2) ≠ (k%2 == 0) := by
  intro k hk
  apply hf k
  have e := congrArg (fun n => n.testBit k) hh
  simpa only [Nat.testBit_and,hk,Bool.true_and] using e
theorem rowsSound {p : Path} {w d : List Nat} (h : Sheet p 6 w d) (c : crossings p=6)
    (sub : root ⊆ d) (cut : Nat) (rows : List Row) (checked : checkRows cut rows = true)
    (hf : ∀ k, cut.testBit k = true → model p d w (k/2) ≠ (k%2 == 0)) :
    ∀ u ∈ rows.map Prod.snd, Replay.Sat (model p d w) (Replay.readBits 40 u) := by
  intro u hu
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp hu
  subst u
  have a := List.all_eq_true.mp checked t ht
  obtain ⟨good,rest⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨subset,eq⟩ := Bool.and_eq_true_iff.mp rest
  rw [←beq_iff_eq.mp eq]
  exact pruneSound (DonorSeed.Rule.sound h c sub (by decide) (by decide) rfl t.1 (of_decide_eq_true good)) (cutSub (beq_iff_eq.mp subset) hf)
theorem satPow {f : Nat → Bool} {k : Nat} (h : Replay.Sat f (2^k)) :
    f (k/2) = (k%2 == 0) := by
  obtain ⟨i,hi,e⟩ := h
  have same : i = k := by simpa [Nat.testBit_two_pow, eq_comm] using hi
  subst i
  exact e
end C6Projection

namespace C6Projection
theorem modelEnd164 (z : Fin 52 → Bool × Fin 64) (d w : List Nat) :
    Higher.Six.model (ofZ z) d w 164 = true ↔ 35=(z 0).2.val ∨ 35=(z 51).2.val := by
  change Higher.Six.model (ofZ z) d w (Higher.Six.E 35) = true ↔ _
  rw [Higher.Six.endE (by decide : 35 < 64)]
  unfold Higher.isSixEnd
  rw [colOfZ z 0, colOfZ z 51]
end C6Projection

namespace C6R7OldProjected
open C6R7Literal
def cut : Nat := 0x1000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000808000000000000140450000000000000000000000000000000000000000000000000000404580024045800000004080604580000000800100004008000040a060408
private def unitRule0 : DonorSeed.Rule := (.pin 0 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood0 : DonorSeed.Rule.good C6Projection.root unitRule0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune0 : C6Projection.prune unitRule0.val 0x0 = 2^2 := by decide +kernel
private def unitRule1 : DonorSeed.Rule := (.pin 0 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood1 : DonorSeed.Rule.good C6Projection.root unitRule1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune1 : C6Projection.prune unitRule1.val 0x0 = 2^130 := by decide +kernel
private def unitRule2 : DonorSeed.Rule := (.pin 12 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood2 : DonorSeed.Rule.good C6Projection.root unitRule2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune2 : C6Projection.prune unitRule2.val 0x0 = 2^26 := by decide +kernel
private def unitRule3 : DonorSeed.Rule := (.pin 12 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood3 : DonorSeed.Rule.good C6Projection.root unitRule3 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune3 : C6Projection.prune unitRule3.val 0x0 = 2^154 := by decide +kernel
private def unitRule4 : DonorSeed.Rule := (.pin 48 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood4 : DonorSeed.Rule.good C6Projection.root unitRule4 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune4 : C6Projection.prune unitRule4.val 0x0 = 2^98 := by decide +kernel
private def unitRule5 : DonorSeed.Rule := (.pin 48 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood5 : DonorSeed.Rule.good C6Projection.root unitRule5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune5 : C6Projection.prune unitRule5.val 0x0 = 2^226 := by decide +kernel
private def unitRule6 : DonorSeed.Rule := (.pin 7 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood6 : DonorSeed.Rule.good C6Projection.root unitRule6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune6 : C6Projection.prune unitRule6.val 0x0 = 2^16 := by decide +kernel
private def unitRule7 : DonorSeed.Rule := (.pin 7 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood7 : DonorSeed.Rule.good C6Projection.root unitRule7 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune7 : C6Projection.prune unitRule7.val 0x0 = 2^144 := by decide +kernel
private def unitRule8 : DonorSeed.Rule := (.cycle [1, 33, 65, 97])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood8 : DonorSeed.Rule.good C6Projection.root unitRule8 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune8 : C6Projection.prune unitRule8.val 0x8000000000000000800000000000000000000000000000008 = 2^67 := by decide +kernel
private def unitRule9 : DonorSeed.Rule := (.up 65 [66, 97, 1])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood9 : DonorSeed.Rule.good C6Projection.root unitRule9 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune9 : C6Projection.prune unitRule9.val 0x8000000000000000800000000000000000000000000000008 = 2^133 := by decide +kernel
private def unitRule10 : DonorSeed.Rule := (.up 65 [69, 97, 1])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood10 : DonorSeed.Rule.good C6Projection.root unitRule10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune10 : C6Projection.prune unitRule10.val 0x8000000000000000800000000000000000000000000000008 = 2^139 := by decide +kernel
private def unitRule11 : DonorSeed.Rule := (.up 65 [73, 97, 1])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood11 : DonorSeed.Rule.good C6Projection.root unitRule11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune11 : C6Projection.prune unitRule11.val 0x8000000000000000800000000000000000000000000000008 = 2^147 := by decide +kernel
private def unitRule12 : DonorSeed.Rule := (.up 65 [81, 97, 1])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood12 : DonorSeed.Rule.good C6Projection.root unitRule12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune12 : C6Projection.prune unitRule12.val 0x8000000000000000800000000000000000000000000000008 = 2^163 := by decide +kernel
private def unitRule13 : DonorSeed.Rule := (.up 97 [98, 113, 65])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood13 : DonorSeed.Rule.good C6Projection.root unitRule13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune13 : C6Projection.prune unitRule13.val 0x800000008000000000000000800000000000000000000000000000000 = 2^197 := by decide +kernel
private def unitRule14 : DonorSeed.Rule := (.up 97 [99, 113, 65])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood14 : DonorSeed.Rule.good C6Projection.root unitRule14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune14 : C6Projection.prune unitRule14.val 0x800000008000000000000000800000000000000000000000000000000 = 2^199 := by decide +kernel
private def unitRule15 : DonorSeed.Rule := (.up 97 [101, 113, 65])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood15 : DonorSeed.Rule.good C6Projection.root unitRule15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune15 : C6Projection.prune unitRule15.val 0x800000008000000000000000800000000000000000000000000000000 = 2^203 := by decide +kernel
private def unitRule16 : DonorSeed.Rule := (.up 97 [105, 113, 65])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood16 : DonorSeed.Rule.good C6Projection.root unitRule16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune16 : C6Projection.prune unitRule16.val 0x800000008000000000000000800000000000000000000000000000000 = 2^211 := by decide +kernel
private def unitRule17 : DonorSeed.Rule := (.up 113 [114, 97, 49])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood17 : DonorSeed.Rule.good C6Projection.root unitRule17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune17 : C6Projection.prune unitRule17.val 0x800000008000000000000000000000008000000000000000000000000 = 2^229 := by decide +kernel
private def unitRule18 : DonorSeed.Rule := (.up 113 [115, 97, 49])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood18 : DonorSeed.Rule.good C6Projection.root unitRule18 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune18 : C6Projection.prune unitRule18.val 0x800000008000000000000000000000008000000000000000000000000 = 2^231 := by decide +kernel
private def unitRule19 : DonorSeed.Rule := (.up 113 [117, 97, 49])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood19 : DonorSeed.Rule.good C6Projection.root unitRule19 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune19 : C6Projection.prune unitRule19.val 0x800000008000000000000000000000008000000000000000000000000 = 2^235 := by decide +kernel
private def unitRule20 : DonorSeed.Rule := (.up 113 [121, 97, 49])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood20 : DonorSeed.Rule.good C6Projection.root unitRule20 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune20 : C6Projection.prune unitRule20.val 0x800000008000000000000000000000008000000000000000000000000 = 2^243 := by decide +kernel
private def unitRule21 : DonorSeed.Rule := (.dbl 33 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood21 : DonorSeed.Rule.good C6Projection.root unitRule21 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune21 : C6Projection.prune unitRule21.val 0x10000000000000000000000000000000000000000000000000 = 2^453 := by decide +kernel
private def unitRule22 : DonorSeed.Rule := (.dbl 34 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood22 : DonorSeed.Rule.good C6Projection.root unitRule22 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune22 : C6Projection.prune unitRule22.val 0x40000000000000000000000000000000000000000000000000 = 2^455 := by decide +kernel
private def unitRule23 : DonorSeed.Rule := (.dbl 36 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood23 : DonorSeed.Rule.good C6Projection.root unitRule23 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune23 : C6Projection.prune unitRule23.val 0x400000000000000000000000000000000000000000000000000 = 2^459 := by decide +kernel
private def unitRule24 : DonorSeed.Rule := (.dbl 40 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood24 : DonorSeed.Rule.good C6Projection.root unitRule24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune24 : C6Projection.prune unitRule24.val 0x40000000000000000000000000000000000000000000000000000 = 2^467 := by decide +kernel
private def unitRule25 : DonorSeed.Rule := (.dbl 41 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood25 : DonorSeed.Rule.good C6Projection.root unitRule25 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune25 : C6Projection.prune unitRule25.val 0x1000000000000000000000 = 2^469 := by decide +kernel
private def unitRule26 : DonorSeed.Rule := (.pair 4 0 32 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood26 : DonorSeed.Rule.good C6Projection.root unitRule26 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune26 : C6Projection.prune unitRule26.val 0x8000000000000000000000000000000000000000000000000 = 2^11 := by decide +kernel
private def unitRule27 : DonorSeed.Rule := (.pair 8 0 32 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood27 : DonorSeed.Rule.good C6Projection.root unitRule27 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune27 : C6Projection.prune unitRule27.val 0x8000000000000000000000000000000000000000000000000 = 2^19 := by decide +kernel
private def unitRule28 : DonorSeed.Rule := (.pair 16 0 32 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood28 : DonorSeed.Rule.good C6Projection.root unitRule28 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune28 : C6Projection.prune unitRule28.val 0x8000000000000000000000000000000000000000000000000 = 2^35 := by decide +kernel
private def unitRule29 : DonorSeed.Rule := (.capc false)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood29 : DonorSeed.Rule.good C6Projection.root unitRule29 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune29 : C6Projection.prune unitRule29.val 0x0 = 2^1301 := by decide +kernel
private def unitRule30 : DonorSeed.Rule := (.hole 4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood30 : DonorSeed.Rule.good C6Projection.root unitRule30 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune30 : C6Projection.prune unitRule30.val 0x40000000000000000000000000000000400 = 2^522 := by decide +kernel
private def unitRule31 : DonorSeed.Rule := (.hole 8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood31 : DonorSeed.Rule.good C6Projection.root unitRule31 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune31 : C6Projection.prune unitRule31.val 0x4000000000000000000000000000000040000 = 2^530 := by decide +kernel
private def unitRule32 : DonorSeed.Rule := (.hole 16)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood32 : DonorSeed.Rule.good C6Projection.root unitRule32 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune32 : C6Projection.prune unitRule32.val 0x40000000000000000000000000000000400000000 = 2^546 := by decide +kernel
private def unitRule33 : DonorSeed.Rule := (.capc true)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood33 : DonorSeed.Rule.good C6Projection.root unitRule33 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune33 : C6Projection.prune unitRule33.val 0x0 = 2^1961 := by decide +kernel
private def unitRule34 : DonorSeed.Rule := (.stayc false 31 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood34 : DonorSeed.Rule.good C6Projection.root unitRule34 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune34 : C6Projection.prune unitRule34.val 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1281 := by decide +kernel
private def unitRule35 : DonorSeed.Rule := (.stayc true 31 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood35 : DonorSeed.Rule.good C6Projection.root unitRule35 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune35 : C6Projection.prune unitRule35.val 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1941 := by decide +kernel
private def unitRule36 : DonorSeed.Rule := (.stayc false 30 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood36 : DonorSeed.Rule.good C6Projection.root unitRule36 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune36 : C6Projection.prune unitRule36.val 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1261 := by decide +kernel
private def unitRule37 : DonorSeed.Rule := (.stayc true 30 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood37 : DonorSeed.Rule.good C6Projection.root unitRule37 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune37 : C6Projection.prune unitRule37.val 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1921 := by decide +kernel
private def unitRule38 : DonorSeed.Rule := (.stayc false 29 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood38 : DonorSeed.Rule.good C6Projection.root unitRule38 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune38 : C6Projection.prune unitRule38.val 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1241 := by decide +kernel
private def unitRule39 : DonorSeed.Rule := (.stayc true 29 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood39 : DonorSeed.Rule.good C6Projection.root unitRule39 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune39 : C6Projection.prune unitRule39.val 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1901 := by decide +kernel
private def unitRule40 : DonorSeed.Rule := (.stayc false 28 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood40 : DonorSeed.Rule.good C6Projection.root unitRule40 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune40 : C6Projection.prune unitRule40.val 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1221 := by decide +kernel
private def unitRule41 : DonorSeed.Rule := (.stayc true 28 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood41 : DonorSeed.Rule.good C6Projection.root unitRule41 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune41 : C6Projection.prune unitRule41.val 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1881 := by decide +kernel
private def unitRule42 : DonorSeed.Rule := (.stayc false 27 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood42 : DonorSeed.Rule.good C6Projection.root unitRule42 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune42 : C6Projection.prune unitRule42.val 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1201 := by decide +kernel
private def unitRule43 : DonorSeed.Rule := (.stayc true 27 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood43 : DonorSeed.Rule.good C6Projection.root unitRule43 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune43 : C6Projection.prune unitRule43.val 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1861 := by decide +kernel
private def rows0 : List C6Projection.Row := [((.low 1 [2, 3, 5, 9, 17, 33]), 0x40803004),
((.up 2 [1, 6, 10]), 0x5406805),
((.up 2 [1, 10, 18]), 0x940a805),
((.up 2 [1, 10, 34]), 0x1140a805),
((.up 2 [1, 18, 34]), 0x11412805),
((.up 3 [1, 11, 35]), 0x11c0b807),
((.low 3 [4, 7, 11, 19, 35, 67]), 0x4182302602c03804007),
((.up 4 [3, 8, 12]), 0x4807),
((.up 4 [3, 8, 36]), 0x12404807),
((.up 4 [2, 8, 12]), 0x4805),
((.up 4 [2, 8, 20]), 0xa404805),
((.up 4 [8, 12, 20]), 0x14809),
((.up 4 [8, 12, 36]), 0x24809),
((.cycle [4, 8, 68, 72]), 0x44809),
((.up 6 [8, 2, 38]), 0x13406805),
((.up 6 [8, 22, 38]), 0x1341680d),
((.cycle [6, 8, 70, 72]), 0x4680d),
((.up 7 [8, 3, 23]), 0xbc07807),
((.up 7 [8, 3, 39]), 0x13c07807),
((.up 7 [8, 15, 23]), 0xbc0f80f),
((.up 7 [8, 15, 39]), 0x13c0f80f),
((.up 7 [8, 23, 39]), 0x13c1780f),
((.low 7 [5, 3, 15, 23, 39, 71]), 0x4384704e05c07807806),
((.cycle [7, 8, 71, 72]), 0x4780f),
((.endpt 6 0), 0x87903),
((.up 8 [7, 6, 72]), 0x780d),
((.up 8 [7, 16, 72]), 0x1080f),
((.up 8 [7, 24, 72]), 0x1880f),
((.up 8 [6, 4, 72]), 0x6809),
((.up 8 [6, 16, 72]), 0x1080d),
((.up 8 [6, 24, 72]), 0x1880d),
((.up 8 [4, 16, 72]), 0x10809)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.up 8 [4, 24, 72]), 0x18809),
((.up 8 [4, 40, 72]), 0x28809),
((.up 8 [16, 24, 72]), 0x18821),
((.up 8 [16, 40, 72]), 0x28821),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x4402803004003806008),
((.cycle [8, 16, 72, 80]), 0x50821),
((.cycle [8, 24, 72, 88]), 0x58831),
((.cycle [8, 40, 72, 104]), 0x68851),
((.up 10 [12, 14, 2]), 0x740a805),
((.up 10 [12, 14, 26]), 0xd40e815),
((.up 10 [12, 2, 26]), 0xd40a805),
((.up 10 [12, 26, 74]), 0x2541a815),
((.low 10 [9, 14, 2, 26, 42, 74]), 0x8a0940680700a804),
((.endpt 9 0), 0x8a903),
((.up 11 [12, 15, 27]), 0xf817),
((.up 11 [12, 3, 27]), 0xb807),
((.up 11 [12, 27, 43]), 0x2b817),
((.up 11 [12, 27, 75]), 0x4b817),
((.cycle [11, 12, 27, 28]), 0x1c817),
((.up 12 [11, 10, 76]), 0x2640b815),
((.up 12 [10, 16, 76]), 0x26410815),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x4604c0580700800a008),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x4604c0580700800b008),
((.low 12 [11, 10, 4, 28, 44, 76]), 0x4604c0580700580a008),
((.low 12 [11, 10, 16, 28, 44, 76]), 0x4604c0580700800b014),
((.low 12 [11, 10, 16, 4, 44, 76]), 0x4604c0580400580a008),
((.low 12 [11, 10, 16, 4, 28, 76]), 0x4604c0380400580a008),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x4602c0380400580a008),
((.endpt 11 2), 0x8c907),
((.endpt 11 7), 0x8c911),
((.up 13 [14, 15, 77]), 0xf81d),
((.up 13 [14, 29, 77]), 0x1d81d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 13 [14, 45, 77]), 0x2d81d),
((.up 13 [29, 45, 77]), 0x2d83b),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x11a0b40e80f01c),
((.cycle [13, 14, 77, 78]), 0x4e81d),
((.cycle [13, 15, 77, 79]), 0x4f81f),
((.cycle [13, 29, 77, 93]), 0x5d83b),
((.cycle [13, 45, 77, 109]), 0x6d85b),
((.endpt 12 0), 0x8d903),
((.up 14 [13, 10, 6]), 0x740a80d),
((.up 14 [13, 10, 30]), 0xf40e815),
((.up 14 [13, 10, 46]), 0x1740e815),
((.low 15 [16, 11, 7, 31, 47, 79]), 0x23c2782f03e04007c0b00e),
((.endpt 14 11), 0x8f919),
((.up 16 [15, 12, 8]), 0x1081f),
((.up 16 [14, 12, 8]), 0x1081d),
((.up 16 [12, 8, 32]), 0x20821),
((.up 16 [12, 8, 48]), 0x30821),
((.up 16 [8, 32, 48]), 0x18420821),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 22, 2]), 0x5a0a412805),
((.up 18 [20, 26, 2]), 0x6a0a412805),
((.up 18 [20, 26, 50]), 0xca0d414825),
((.up 18 [20, 26, 82]), 0x14a0d414825),
((.up 18 [22, 26, 50]), 0xca0d416825),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.low 18 [17, 22, 26, 2, 50, 82]), 0x490520640680b012804),
((.low 18 [17, 20, 22, 2, 50, 82]), 0x490520640580a012804),
((.endpt 17 0), 0x92903),
((.up 19 [20, 23, 27]), 0xbc14827),
((.up 19 [20, 27, 3]), 0xa413807),
((.up 19 [20, 27, 51]), 0x19c14827),
((.up 19 [20, 27, 83]), 0x29c14827)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.up 19 [23, 27, 3]), 0xbc13807),
((.up 19 [23, 27, 51]), 0x19c17827),
((.up 19 [23, 27, 83]), 0x29c17827),
((.low 19 [20, 17, 23, 3, 51, 83]), 0x4985306605c0a013806),
((.endpt 18 0), 0x93903),
((.up 20 [18, 24, 84]), 0x1520c414825),
((.up 20 [18, 52, 84]), 0x1521a414825),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.low 20 [19, 18, 24, 4, 52, 84]), 0x2502a03403005209812008),
((.low 20 [19, 18, 24, 28, 4, 84]), 0x2502a01c03005209812008),
((.low 20 [19, 18, 24, 28, 4, 52]), 0x2501a01c03005209812008),
((.endpt 19 7), 0x94911),
((.endpt 19 11), 0x94919),
((.up 21 [22, 23, 29]), 0x760bc1682b),
((.up 21 [22, 29, 85]), 0x1560ec1682b),
((.up 21 [22, 53, 85]), 0x1561ac1682b),
((.up 21 [23, 53, 85]), 0x1561ac1782b),
((.low 21 [23, 17, 29, 5, 53, 85]), 0x950aa0d40e81702b),
((.up 22 [21, 6, 54]), 0xda0b41580d),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 18, 30, 6, 54, 86]), 0x2582b03603c05a0a81200c),
((.low 22 [21, 24, 18, 30, 54, 86]), 0x2582b03603c0600b415024),
((.cycle [22, 24, 54, 56]), 0xe21b41882d),
((.endpt 21 11), 0x96919),
((.endpt 21 19), 0x96929),
((.low 23 [21, 19, 31, 7, 55, 87]), 0x25c2b83703e05e0a81300e),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 31, 7, 55, 87]), 0x25c2b83703e0600bc1500e),
((.endpt 22 11), 0x97919),
((.endpt 22 19), 0x97929),
((.up 24 [23, 22, 8]), 0xc41782d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 24 [23, 20, 8]), 0xc417829),
((.up 24 [23, 32, 8]), 0x1041882f),
((.up 24 [23, 8, 56]), 0x1c41882f),
((.up 24 [22, 20, 8]), 0xc416829),
((.up 24 [22, 32, 8]), 0x1041882d),
((.up 24 [22, 8, 56]), 0x1c41882d),
((.up 24 [20, 32, 8]), 0x10418829),
((.up 24 [20, 8, 56]), 0x1c418829),
((.up 24 [32, 8, 56]), 0x1c420831),
((.up 25 [26, 27, 29]), 0xec1a833),
((.up 25 [26, 27, 57]), 0x1cc1a833),
((.low 25 [26, 29, 17, 9, 57, 89]), 0x990b20e40e81a033),
((.up 26 [25, 30, 10]), 0x7a0d419815),
((.up 26 [25, 18, 10]), 0x6a0cc12815),
((.up 26 [30, 18, 10]), 0x7a0d412815),
((.up 26 [30, 10, 58]), 0xea0f41a815),
((.up 26 [30, 58, 90]), 0x16a1d41e835),
((.up 26 [18, 10, 58]), 0xea0d412815),
((.up 26 [18, 10, 90]), 0x16a0d412815),
((.up 26 [18, 58, 90]), 0x16a1d41a825),
((.up 26 [10, 58, 90]), 0x16a1d41a815),
((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014),
((.low 26 [25, 28, 18, 10, 58, 90]), 0x2682d03a03806a0c812014),
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014),
((.low 26 [25, 28, 30, 18, 58, 90]), 0x2682d03a03c0700d419024),
((.endpt 25 11), 0x9a919),
((.up 27 [28, 31, 91]), 0x2dc1f839),
((.up 27 [25, 31, 11]), 0xfc19817),
((.up 27 [25, 31, 91]), 0x2dc1f833),
((.up 27 [25, 11, 91]), 0x2dc19817),
((.up 27 [31, 19, 11]), 0xfc13817),
((.up 27 [31, 19, 59]), 0x1dc1f827)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.up 27 [31, 19, 91]), 0x2dc1f827),
((.up 27 [31, 11, 59]), 0x1dc1f817),
((.up 27 [31, 11, 91]), 0x2dc1f817),
((.up 27 [31, 59, 91]), 0x2dc3b83f),
((.up 27 [19, 11, 59]), 0x1dc13817),
((.up 27 [19, 59, 91]), 0x2dc3b827),
((.up 27 [11, 59, 91]), 0x2dc3b817),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x4d85b07607c0e013016),
((.low 27 [28, 25, 31, 11, 59, 91]), 0x4d85b07607c0e019016),
((.low 27 [28, 25, 31, 19, 11, 91]), 0x4d85b03e0700c813016),
((.low 27 [28, 25, 31, 19, 11, 59]), 0x4d83b03e0700c813016),
((.cycle [27, 31, 59, 63]), 0x1fc3b83f),
((.endpt 26 11), 0x9b919),
((.endpt 26 19), 0x9b929),
((.up 28 [27, 26, 12]), 0x1c835),
((.up 28 [27, 32, 12]), 0x20839),
((.up 28 [27, 20, 12]), 0x1c829),
((.up 28 [27, 12, 60]), 0x3c839),
((.up 28 [27, 12, 92]), 0x5c839),
((.up 28 [26, 20, 60]), 0xf20e41a829),
((.up 29 [30, 21, 13]), 0xf41d82b),
((.up 29 [30, 13, 61]), 0x1ec1e83b),
((.up 29 [21, 13, 61]), 0x1ec1d82b),
((.up 30 [29, 32, 62]), 0xfa1041e83b),
((.up 30 [29, 26, 22]), 0x7a0ec1a82d),
((.up 30 [29, 26, 62]), 0xfa0f41d835),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 62]), 0xfa1041e835),
((.up 30 [32, 26, 94]), 0x17a1041e835),
((.up 30 [32, 22, 62]), 0xfa1041e82d),
((.up 30 [32, 14, 62]), 0xfa1041e81d),
((.up 30 [32, 62, 94]), 0x17a1f42083d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [26, 14, 62]), 0xfa0f41a81d),
((.up 30 [26, 62, 94]), 0x17a1f41e835),
((.cycle [30, 32, 62, 64]), 0x1021f42083d),
((.cycle [30, 32, 94, 96]), 0x1822f42083d),
((.up 31 [32, 27, 23]), 0x1041f82f),
((.up 31 [32, 27, 63]), 0x1fc2083f),
((.up 31 [32, 27, 95]), 0x2fc2083f),
((.up 31 [29, 27, 23]), 0xfc1d82f),
((.up 31 [29, 27, 63]), 0x1fc1f83b),
((.up 31 [27, 23, 63]), 0x1fc1f82f),
((.up 31 [27, 23, 95]), 0x2fc1f82f),
((.up 31 [27, 15, 63]), 0x1fc1f81f),
((.up 31 [27, 63, 95]), 0x2fc3f83f),
((.cycle [31, 32, 95, 96]), 0x1822fc2083f),
((.up 32 [31, 30, 96]), 0x1821041f83d),
((.up 32 [31, 64, 96]), 0x1822042083f),
((.low 32 [30, 28, 24, 16, 64, 96]), 0x280300400410780e018020),
((.low 32 [31, 28, 24, 16, 64, 96]), 0x2803004004107c0e018020),
((.low 32 [31, 30, 28, 16, 64, 96]), 0x2803004004107c0f01c020),
((.low 32 [31, 30, 28, 24, 64, 96]), 0x2803004004107c0f01c030),
((.low 32 [31, 30, 28, 24, 16, 96]), 0x2803002083e0780e018020),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x2802002083e0780e018020),
((.endpt 31 7), 0xa0911),
((.endpt 31 11), 0xa0919),
((.endpt 31 19), 0xa0929),
((.endpt 31 21), 0xa092d),
((.endpt 31 25), 0xa0935),
((.endpt 31 26), 0xa0937),
((.up 34 [36, 38, 50]), 0xca13424845),
((.up 34 [36, 38, 2]), 0x9a12422805),
((.low 34 [33, 38, 42, 50, 2, 98]), 0x1440c813022804)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.low 34 [33, 36, 42, 50, 2, 98]), 0x1440c812022804),
((.endpt 33 0), 0xa2903),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 51]), 0xce13c24847),
((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [36, 43, 51]), 0xce15c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.up 35 [36, 51, 3]), 0xce12423807),
((.up 35 [39, 43, 3]), 0xae13c23807),
((.low 35 [33, 39, 43, 51, 3, 99]), 0xa30660ac13823806),
((.endpt 34 0), 0xa3903),
((.up 36 [35, 34, 52]), 0xd212423845),
((.up 36 [35, 52, 100]), 0x1921a424847),
((.up 36 [34, 52, 100]), 0x1921a424845),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x290320340580a012422008),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x290320340580a012423008),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x2903202c05009211822008),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x2901a02c05009211822008),
((.endpt 35 11), 0xa4919),
((.endpt 35 19), 0xa4929),
((.endpt 35 31), 0xa4941),
((.up 37 [38, 39, 45]), 0xb613c2684b),
((.up 37 [38, 39, 53]), 0xd613c2684b),
((.up 38 [37, 34, 54]), 0xda13425845),
((.up 38 [37, 34, 6]), 0x9a12c2280d),
((.up 38 [34, 46, 54]), 0xda17426845),
((.up 38 [34, 46, 6]), 0xba1342280d),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.low 38 [37, 40, 46, 54, 6, 102]), 0x2983303605c0a01342500c),
((.low 38 [37, 40, 34, 46, 6, 102]), 0x2983302e05009a1282200c),
((.low 38 [37, 40, 34, 46, 54, 102]), 0x2983303605c0a013425044),
((.endpt 37 11), 0xa6919)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.endpt 37 19), 0xa6929),
((.up 39 [37, 35, 47]), 0xbe13c25847),
((.up 39 [37, 35, 55]), 0xde13c25847),
((.up 39 [37, 47, 55]), 0xde17c2784b),
((.up 39 [35, 47, 55]), 0xde17c27847),
((.up 39 [35, 47, 7]), 0xbe13c2380f),
((.up 39 [35, 47, 103]), 0x19e17c27847),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 47, 55, 7, 103]), 0x29c3383705e0a013c2500e),
((.low 39 [40, 37, 35, 47, 7, 103]), 0x29c3382f05009e1282300e),
((.cycle [39, 47, 55, 63]), 0xfe1bc2f84f),
((.endpt 38 11), 0xa7919),
((.endpt 38 19), 0xa7929),
((.endpt 38 35), 0xa7949),
((.up 40 [39, 36, 8]), 0x14427849),
((.up 40 [39, 48, 8]), 0x1842884f),
((.up 40 [39, 56, 8]), 0x1c42884f),
((.up 40 [38, 36, 8]), 0x14426849),
((.up 40 [38, 48, 8]), 0x1842884d),
((.up 40 [38, 56, 8]), 0x1c42884d),
((.up 40 [36, 48, 8]), 0x18428849),
((.up 40 [36, 56, 8]), 0x1c428849),
((.up 40 [48, 56, 8]), 0x1c430851),
((.up 41 [43, 45, 57]), 0xe616c2b853),
((.low 41 [42, 45, 33, 57, 9, 105]), 0x2a41c82d053),
((.low 41 [42, 43, 33, 57, 9, 105]), 0x2a41c82b053),
((.low 41 [42, 43, 45, 33, 9, 105]), 0x2a41682b053),
((.endpt 40 0), 0xa9903),
((.endpt 40 12), 0xa991b),
((.endpt 40 20), 0xa992b),
((.up 43 [44, 59, 107]), 0x1ae1dc2c857),
((.up 43 [47, 35, 107]), 0x1ae17c2b847)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 43 [35, 59, 107]), 0x1ae1dc2b847),
((.up 43 [35, 11, 107]), 0x1ae15c23817),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.low 43 [44, 41, 47, 35, 11, 107]), 0x2ac3582f0580ae14823016),
((.low 43 [44, 41, 47, 35, 59, 11]), 0x2ac1d82f0580ae14823016),
((.cycle [43, 47, 107, 111]), 0x1be35c2f857),
((.endpt 42 11), 0xab919),
((.endpt 42 19), 0xab929),
((.endpt 42 21), 0xab92d),
((.endpt 42 26), 0xab937),
((.endpt 42 31), 0xab941),
((.endpt 42 35), 0xab949),
((.endpt 42 37), 0xab94d),
((.endpt 42 38), 0xab94f),
((.up 44 [43, 48, 60]), 0xf21842c857),
((.up 44 [43, 48, 12]), 0x1842c857),
((.up 44 [43, 36, 12]), 0x1642b849),
((.up 44 [43, 60, 12]), 0x1e42c857),
((.up 44 [48, 36, 12]), 0x1842c849),
((.up 44 [48, 60, 12]), 0x1e430859),
((.up 44 [36, 60, 12]), 0x1e42c849),
((.up 45 [46, 47, 13]), 0x17c2e85b),
((.up 45 [46, 41, 13]), 0x1742d853),
((.up 45 [41, 37, 13]), 0x16c2984b),
((.up 45 [41, 61, 13]), 0x1ec2d853),
((.low 45 [46, 47, 41, 37, 61, 109]), 0x2b43683d05e0b816c2904a),
((.up 46 [48, 38, 62]), 0xfa1842e84d),
((.up 46 [48, 38, 14]), 0xc21742681d),
((.up 46 [48, 38, 110]), 0x1ba1842e84d),
((.up 46 [48, 62, 14]), 0xfa1842e81d),
((.up 46 [48, 62, 110]), 0x1ba1f43085d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.up 46 [38, 62, 110]), 0x1ba1f42e84d),
((.low 46 [45, 42, 38, 62, 14, 110]), 0x5706e07c0ba1682601c),
((.cycle [46, 48, 62, 64]), 0x1021f43085d),
((.endpt 45 0), 0xae903),
((.up 47 [48, 45, 39]), 0xc217c2d84f),
((.up 47 [48, 45, 63]), 0xfe1842f85b),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 63]), 0xfe1842f857),
((.up 47 [48, 43, 111]), 0x1be1842f857),
((.up 47 [48, 39, 63]), 0xfe1842f84f),
((.up 47 [48, 39, 15]), 0xc217c2781f),
((.up 47 [48, 39, 111]), 0x1be1842f84f),
((.up 47 [48, 63, 15]), 0xfe1842f81f),
((.up 47 [48, 63, 111]), 0x1be1fc3085f),
((.up 47 [43, 39, 63]), 0xfe17c2b84f),
((.up 47 [43, 39, 111]), 0x1be17c2b84f),
((.up 47 [43, 63, 111]), 0x1be1fc2f857),
((.low 47 [45, 43, 39, 63, 15, 111]), 0x2bc3783f05f0b41582701e),
((.cycle [47, 48, 63, 64]), 0x1021fc3085f),
((.endpt 46 0), 0xaf903),
((.up 48 [47, 46, 64]), 0x1021842f85d),
((.low 48 [46, 44, 40, 64, 16, 112]), 0x2c0380400610b816028020),
((.low 48 [47, 44, 40, 64, 16, 112]), 0x2c0380400610bc16028020),
((.low 48 [47, 46, 40, 64, 16, 112]), 0x2c0380400610bc17028020),
((.low 48 [47, 46, 44, 64, 16, 112]), 0x2c0380400610bc1702c020),
((.low 48 [47, 46, 44, 40, 16, 112]), 0x2c03803085e0b816028020),
((.low 48 [47, 46, 44, 40, 64, 112]), 0x2c0380400610bc1702c050),
((.low 48 [47, 46, 44, 40, 64, 16]), 0x2c02003085e0b816028020),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919),
((.endpt 47 14), 0xb091f),
((.endpt 47 19), 0xb0929)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.endpt 47 21), 0xb092d),
((.endpt 47 22), 0xb092f),
((.endpt 47 25), 0xb0935),
((.endpt 47 26), 0xb0937),
((.endpt 47 31), 0xb0941),
((.endpt 47 35), 0xb0949),
((.endpt 47 37), 0xb094d),
((.endpt 47 38), 0xb094f),
((.endpt 47 42), 0xb0957),
((.endpt 47 44), 0xb095b),
((.up 49 [50, 51, 113]), 0x33865),
((.up 49 [51, 53, 113]), 0x35867),
((.up 49 [51, 57, 113]), 0x39867),
((.up 49 [53, 57, 113]), 0x3986b),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x1620e41a833064),
((.endpt 48 0), 0xb1903),
((.endpt 48 12), 0xb191b),
((.endpt 48 40), 0xb1953),
((.up 50 [49, 54, 58]), 0x1d436865),
((.up 50 [49, 54, 34]), 0x1b432845),
((.up 50 [49, 58, 34]), 0x1d432845),
((.up 50 [49, 58, 18]), 0x1d432825),
((.up 50 [49, 34, 18]), 0x19422825),
((.up 51 [49, 55, 35]), 0x1bc33847),
((.low 51 [52, 55, 59, 35, 19, 115]), 0x5983b06e0d019c23026),
((.endpt 50 2), 0xb3907),
((.up 52 [51, 56, 60]), 0xf21c434867),
((.up 52 [51, 60, 36]), 0xf21a433849),
((.up 52 [51, 36, 20]), 0xd219c24829),
((.up 52 [50, 56, 60]), 0xf21c434865),
((.up 52 [50, 56, 36]), 0xe21a432849),
((.up 52 [50, 60, 36]), 0xf21a432849)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.up 52 [50, 36, 20]), 0xd219424829),
((.up 52 [56, 60, 36]), 0xf21c434849),
((.up 52 [56, 60, 20]), 0xf21c434829),
((.up 52 [56, 60, 116]), 0x1d21e438869),
((.up 52 [56, 36, 20]), 0xe21a424829),
((.up 52 [56, 36, 116]), 0x1d21c434849),
((.up 52 [56, 20, 116]), 0x1d21c434829),
((.up 52 [60, 36, 20]), 0xf21a424829),
((.up 52 [60, 36, 116]), 0x1d21e434849),
((.up 52 [60, 20, 116]), 0x1d21e434829),
((.up 52 [36, 20, 116]), 0x1d21a424829),
((.up 53 [54, 55, 49]), 0x1bc3686b),
((.up 53 [54, 49, 61]), 0x1ec3686b),
((.up 53 [55, 49, 37]), 0x1bc3584b),
((.up 53 [49, 61, 37]), 0x1ec3584b),
((.up 53 [49, 37, 21]), 0x1ac2582b),
((.low 53 [54, 55, 61, 37, 21, 117]), 0x5a83d06e0d81ac2502a),
((.up 54 [53, 56, 38]), 0xe21b43584d),
((.up 54 [53, 62, 38]), 0xfa1b43584d),
((.up 54 [56, 62, 38]), 0xfa1c43684d),
((.up 54 [56, 62, 22]), 0xfa1c43682d),
((.up 54 [56, 62, 118]), 0x1da1f43886d),
((.up 54 [56, 38, 22]), 0xe21b42682d),
((.up 54 [56, 38, 118]), 0x1da1c43684d),
((.up 54 [56, 22, 118]), 0x1da1c43682d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.up 54 [38, 22, 118]), 0x1da1b42682d),
((.up 55 [56, 63, 39]), 0xfe1c43784f),
((.up 55 [56, 63, 23]), 0xfe1c43782f),
((.up 55 [56, 63, 119]), 0x1de1fc3886f),
((.up 55 [56, 39, 23]), 0xe21bc2782f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.up 55 [56, 39, 119]), 0x1de1c43784f),
((.up 55 [56, 23, 119]), 0x1de1c43782f),
((.up 55 [53, 63, 39]), 0xfe1bc3584f),
((.up 55 [53, 63, 23]), 0xfe1bc3582f),
((.up 55 [51, 63, 39]), 0xfe1bc3384f),
((.up 55 [51, 39, 23]), 0xde19c2782f),
((.up 55 [63, 39, 23]), 0xfe1bc2782f),
((.up 55 [63, 39, 119]), 0x1de1fc3784f),
((.up 55 [63, 23, 119]), 0x1de1fc3782f),
((.up 55 [39, 23, 119]), 0x1de1bc2782f),
((.low 55 [56, 53, 51, 39, 23, 119]), 0x2dc3b83806f0d41982702e),
((.cycle [55, 56, 63, 64]), 0x1021fc3886f),
((.cycle [55, 56, 119, 120]), 0x1e23bc3886f),
((.endpt 54 24), 0xb7933),
((.low 56 [54, 52, 64, 40, 24, 120]), 0x2e03c0400710d81a028030),
((.low 56 [55, 52, 64, 40, 24, 120]), 0x2e03c0400710dc1a028030),
((.low 56 [55, 54, 64, 40, 24, 120]), 0x2e03c0400710dc1b028030),
((.low 56 [55, 54, 52, 40, 24, 120]), 0x2e03c03886e0d81a028030),
((.low 56 [55, 54, 52, 64, 24, 120]), 0x2e03c0400710dc1b034030),
((.low 56 [55, 54, 52, 64, 40, 120]), 0x2e03c0400710dc1b034050),
((.low 56 [55, 54, 52, 64, 40, 24]), 0x2e02003886e0d81a028030),
((.endpt 55 11), 0xb8919),
((.endpt 55 19), 0xb8929),
((.endpt 55 21), 0xb892d),
((.endpt 55 31), 0xb8941),
((.endpt 55 35), 0xb8949),
((.endpt 55 47), 0xb8961),
((.up 57 [58, 61, 49]), 0x1ec3a873),
((.up 57 [58, 49, 41]), 0x1d439853),
((.up 57 [58, 49, 25]), 0x1d439833),
((.up 57 [61, 49, 41]), 0x1ec39853),
((.up 57 [49, 41, 25]), 0x1cc29833)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.low 57 [58, 59, 61, 41, 25, 121]), 0x5c83d0760e81cc29032),
((.up 58 [57, 60, 62]), 0xfa1e43a873),
((.up 58 [57, 60, 26]), 0xf21d439835),
((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 62, 122]), 0x1ea1f43c875),
((.up 58 [60, 50, 26]), 0xf21d432835),
((.up 58 [60, 26, 122]), 0x1ea1e43a835),
((.up 58 [62, 26, 122]), 0x1ea1f43a835),
((.low 58 [57, 62, 50, 42, 26, 122]), 0x5d07a07c0ea1c832034),
((.cycle [58, 60, 62, 64]), 0x1021f43c875),
((.endpt 57 0), 0xba903),
((.endpt 57 48), 0xba963),
((.up 59 [60, 57, 27]), 0x1e43b873),
((.up 59 [60, 63, 43]), 0xfe1e43b857),
((.up 59 [60, 63, 27]), 0x1fc3c877),
((.up 59 [60, 51, 27]), 0x1e43b867),
((.up 59 [60, 43, 27]), 0x1e43b857),
((.up 59 [60, 27, 123]), 0x3dc3c877),
((.up 59 [57, 63, 27]), 0x1fc3b873),
((.up 59 [57, 43, 27]), 0x1dc39857),
((.up 59 [63, 51, 27]), 0x1fc3b867),
((.up 59 [63, 43, 27]), 0x1fc3b857),
((.up 59 [51, 43, 27]), 0x1dc33857),
((.up 59 [43, 27, 123]), 0x3dc3b857),
((.up 60 [59, 58, 52]), 0xf21dc3a869),
((.up 60 [64, 52, 124]), 0x1f22043c869),
((.low 60 [58, 64, 52, 44, 28, 124]), 0x2f03e0400790e81a02c038),
((.low 60 [59, 64, 52, 44, 28, 124]), 0x2f03e0400790ec1a02c038),
((.low 60 [59, 58, 52, 44, 28, 124]), 0x2f03e03c8760e81a02c038),
((.low 60 [59, 58, 64, 44, 28, 124]), 0x2f03e0400790ec1d02c038),
((.low 60 [59, 58, 64, 52, 28, 124]), 0x2f03e0400790ec1d034038),
((.low 60 [59, 58, 64, 52, 44, 28]), 0x2f02003c8760e81a02c038)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.endpt 59 7), 0xbc911),
((.endpt 59 11), 0xbc919),
((.endpt 59 14), 0xbc91f),
((.endpt 59 19), 0xbc929),
((.endpt 59 21), 0xbc92d),
((.endpt 59 22), 0xbc92f),
((.endpt 59 25), 0xbc935),
((.endpt 59 26), 0xbc937),
((.endpt 59 31), 0xbc941),
((.endpt 59 35), 0xbc949),
((.endpt 59 37), 0xbc94d),
((.endpt 59 38), 0xbc94f),
((.endpt 59 42), 0xbc957),
((.endpt 59 47), 0xbc961),
((.endpt 59 52), 0xbc96b),
((.endpt 59 55), 0xbc971),
((.endpt 59 56), 0xbc973),
((.up 61 [62, 63, 57]), 0xfe1f43d873),
((.up 61 [62, 63, 53]), 0xfe1f43d86b),
((.up 61 [62, 63, 45]), 0xfe1f43d85b),
((.up 61 [62, 63, 29]), 0xfe1f43d83b),
((.up 61 [62, 53, 125]), 0x1f61f43d86b),
((.up 61 [62, 29, 125]), 0x1f61f43d83b),
((.up 61 [63, 53, 45]), 0xfe1ec3585b),
((.up 61 [63, 53, 125]), 0x1f61fc3d86b),
((.up 61 [63, 29, 125]), 0x1f61fc3d83b),
((.low 61 [63, 57, 53, 45, 29, 125]), 0x2f43e83f07b0e41a82d03a),
((.endpt 60 40), 0xbd953),
((.up 62 [61, 58, 54]), 0xfa1ec3a86d),
((.up 62 [61, 58, 46]), 0xfa1ec3a85d),
((.up 62 [61, 58, 30]), 0xfa1ec3a83d),
((.up 62 [61, 54, 46]), 0xfa1ec3685d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.up 62 [61, 54, 30]), 0xfa1ec3683d),
((.up 62 [58, 54, 46]), 0xfa1d43685d),
((.up 62 [58, 54, 30]), 0xfa1d43683d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x2f83f04007d0e81b02e03c),
((.low 62 [61, 64, 54, 46, 30, 126]), 0x2f83f04007d0f41b02e03c),
((.low 62 [61, 64, 58, 46, 30, 126]), 0x2f83f04007d0f41d02e03c),
((.low 62 [61, 64, 58, 54, 30, 126]), 0x2f83f04007d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x2f83f04007d0f41d03605c),
((.endpt 61 11), 0xbe919),
((.endpt 61 31), 0xbe941),
((.endpt 61 47), 0xbe961),
((.endpt 61 55), 0xbe971),
((.endpt 61 59), 0xbe979),
((.up 63 [61, 59, 55]), 0xfe1ec3b86f),
((.low 63 [61, 59, 55, 47, 31, 127]), 0x2fc3f83f87a0ec1b82f03e),
((.low 63 [64, 59, 55, 47, 31, 127]), 0x2fc3f84007f0ec1b82f03e),
((.low 63 [64, 61, 59, 47, 31, 127]), 0x2fc3f84007f0f41d82f03e),
((.low 63 [64, 61, 59, 55, 31, 127]), 0x2fc3f84007f0f41d83703e),
((.low 63 [64, 61, 59, 55, 47, 127]), 0x2fc3f84007f0f41d83705e),
((.endpt 62 11), 0xbf919),
((.endpt 62 19), 0xbf929),
((.endpt 62 31), 0xbf941),
((.endpt 62 42), 0xbf957),
((.endpt 62 47), 0xbf961),
((.endpt 62 55), 0xbf971),
((.endpt 62 59), 0xbf979),
((.endpt 62 61), 0xbf97d),
((.up 64 [63, 62, 60]), 0x1021fc3e879),
((.up 64 [63, 62, 56]), 0x1021fc3e871),
((.up 64 [63, 62, 48]), 0x1021fc3e861),
((.up 64 [63, 62, 32]), 0x1021fc3e841),
((.up 64 [63, 60, 56]), 0x1021fc3c871)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.up 64 [63, 60, 48]), 0x1021fc3c861),
((.up 64 [63, 60, 32]), 0x1021fc3c841),
((.up 64 [63, 56, 48]), 0x1021fc38861),
((.up 64 [63, 56, 32]), 0x1021fc38841),
((.up 64 [63, 48, 32]), 0x1021fc30841),
((.up 64 [62, 60, 56]), 0x1021f43c871),
((.up 64 [62, 60, 48]), 0x1021f43c861),
((.up 64 [62, 60, 32]), 0x1021f43c841),
((.up 64 [62, 56, 48]), 0x1021f438861),
((.up 64 [62, 56, 32]), 0x1021f438841),
((.up 64 [62, 48, 32]), 0x1021f430841),
((.up 64 [62, 48, 128]), 0x2022043e861),
((.up 64 [60, 56, 48]), 0x1021e438861),
((.up 64 [60, 56, 32]), 0x1021e438841),
((.up 64 [60, 56, 128]), 0x2022043c871),
((.up 64 [60, 48, 32]), 0x1021e430841),
((.up 64 [60, 48, 128]), 0x2022043c861),
((.up 64 [56, 48, 32]), 0x1021c430841),
((.up 64 [56, 48, 128]), 0x20220438861),
((.up 64 [48, 32, 128]), 0x20220430841),
((.up 68 [72, 76, 84]), 0x2a44c889),
((.up 68 [72, 76, 100]), 0x3244c889),
((.up 68 [72, 84, 100]), 0x32454889),
((.low 68 [67, 66, 76, 84, 100, 4]), 0xc815026044808),
((.up 70 [72, 78, 86]), 0x2b44e88d),
((.up 70 [72, 86, 102]), 0x3345688d),
((.low 70 [69, 66, 78, 86, 102, 6]), 0xcc1582704680c),
((.up 71 [72, 79, 87]), 0x2bc4f88f),
((.up 71 [72, 79, 103]), 0x33c4f88f),
((.up 71 [72, 87, 103]), 0x33c5788f),
((.up 72 [71, 70, 8]), 0x4788d),
((.up 72 [71, 68, 8]), 0x47889)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.up 72 [71, 80, 8]), 0x5088f),
((.up 72 [71, 88, 8]), 0x5888f),
((.up 72 [71, 104, 8]), 0x6888f),
((.up 72 [70, 68, 8]), 0x46889),
((.up 72 [70, 80, 8]), 0x5088d),
((.up 72 [70, 88, 8]), 0x5888d),
((.up 72 [70, 104, 8]), 0x6888d),
((.up 72 [68, 80, 8]), 0x50889),
((.up 72 [68, 88, 8]), 0x58889),
((.up 72 [68, 104, 8]), 0x68889),
((.up 72 [80, 88, 8]), 0x588a1),
((.up 72 [80, 104, 8]), 0x688a1),
((.up 72 [88, 104, 8]), 0x688b1),
((.low 72 [71, 70, 68, 80, 88, 104]), 0x680b014023846088),
((.up 74 [76, 78, 106]), 0x2744c895),
((.up 74 [76, 90, 106]), 0x2d44c895),
((.up 74 [78, 90, 106]), 0x2d44e895),
((.up 74 [90, 106, 10]), 0x2d44a815),
((.low 74 [73, 76, 78, 66, 90, 10]), 0xb41382604a814),
((.cycle [74, 76, 106, 108]), 0x3644c895),
((.cycle [74, 90, 106, 122]), 0x3d45a895),
((.up 75 [76, 79, 107]), 0x1ae27c4c897),
((.up 75 [76, 91, 107]), 0x1ae2dc4c897),
((.low 75 [73, 79, 67, 91, 107, 11]), 0xd616c2784b816),
((.low 75 [76, 73, 67, 91, 107, 11]), 0xd616c2604b816),
((.low 75 [76, 73, 79, 67, 91, 11]), 0xb613c2604b816),
((.cycle [75, 91, 107, 123]), 0x1ee35c5b897),
((.up 76 [75, 74, 12]), 0x2644b895),
((.up 76 [75, 80, 12]), 0x2844c897),
((.up 76 [75, 68, 12]), 0x2644b889),
((.up 76 [75, 92, 12]), 0x2e44c897),
((.up 76 [74, 80, 12]), 0x2844c895)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.up 76 [74, 68, 12]), 0x2644a889),
((.up 76 [74, 92, 12]), 0x2e44c895),
((.up 76 [80, 108, 12]), 0x36450899),
((.up 76 [68, 108, 12]), 0x3644c889),
((.up 76 [92, 108, 12]), 0x3645c899),
((.low 76 [75, 74, 80, 68, 92, 108]), 0x3605c0a01322584a088),
((.up 77 [78, 79, 13]), 0x4f89d),
((.up 77 [78, 93, 13]), 0x5d89d),
((.up 77 [78, 109, 13]), 0x6d89d),
((.up 77 [79, 93, 13]), 0x5d89f),
((.up 77 [79, 109, 13]), 0x6d89f),
((.up 77 [93, 109, 13]), 0x6d8bb),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x1b42e84f09c),
((.up 78 [77, 80, 74]), 0x2844e895),
((.up 78 [77, 74, 70]), 0x2744a88d),
((.up 78 [77, 74, 94]), 0x2f44e895),
((.up 78 [77, 74, 110]), 0x3744e895),
((.up 78 [77, 70, 110]), 0x3744e88d),
((.up 78 [77, 94, 110]), 0x3745e89d),
((.low 78 [80, 74, 70, 94, 110, 14]), 0x3705e0a013a2504601c),
((.up 79 [80, 77, 75]), 0x2844f897),
((.up 79 [77, 75, 71]), 0x27c4b88f),
((.up 79 [77, 75, 95]), 0x2fc4f897),
((.up 79 [77, 75, 111]), 0x37c4f897),
((.up 79 [77, 71, 95]), 0x2fc4f88f),
((.up 79 [77, 71, 111]), 0x37c4f88f),
((.up 79 [77, 95, 111]), 0x37c5f89f),
((.low 79 [80, 75, 71, 95, 111, 15]), 0x3785f0a013e2584701e),
((.up 80 [79, 72, 96]), 0x3045089f),
((.up 80 [79, 72, 112]), 0x3845089f),
((.up 80 [78, 72, 96]), 0x3045089d),
((.up 80 [78, 72, 112]), 0x3845089d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.up 80 [76, 72, 96]), 0x30450899),
((.up 80 [76, 72, 112]), 0x38450899),
((.up 80 [72, 96, 112]), 0x384608a1),
((.up 82 [84, 86, 90]), 0x16a2b4548a5),
((.up 82 [84, 86, 18]), 0x15a2a452825),
((.up 82 [84, 90, 18]), 0x16a2a452825),
((.up 82 [86, 90, 18]), 0x16a2b452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x1682b052824),
((.cycle [82, 84, 90, 92]), 0x1722d4548a5),
((.up 83 [84, 87, 91]), 0x16e2bc548a7),
((.up 83 [84, 87, 19]), 0x15e2a453827),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x16c2b853826),
((.low 83 [84, 81, 91, 67, 115, 19]), 0x16c2a053826),
((.up 84 [83, 92, 116]), 0x1d22e4548a7),
((.up 84 [92, 68, 20]), 0x1722a444829),
((.up 84 [92, 116, 20]), 0x1d22e454829),
((.up 84 [68, 116, 20]), 0x1d22a444829),
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 88, 68, 116, 20]), 0x3a0580a914c29044028),
((.low 84 [83, 82, 88, 92, 116, 20]), 0x3a05c0b015229852028),
((.low 84 [83, 82, 88, 92, 68, 20]), 0x2e0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 116]), 0x3a05c0b015229852088),
((.up 85 [86, 87, 93]), 0x1762bc568ab),
((.up 85 [86, 87, 21]), 0x15e2b45582b),
((.low 85 [86, 81, 93, 69, 117, 21]), 0x1742b05582a),
((.low 85 [86, 87, 81, 93, 69, 117]), 0x1742b8560ab),
((.up 86 [85, 82, 94]), 0x17a2b4558a5),
((.up 86 [85, 94, 118]), 0x1da2f4568ab),
((.up 86 [85, 70, 118]), 0x1da2b45588d),
((.up 86 [82, 94, 70]), 0x17a2b45288d),
((.up 86 [82, 94, 118]), 0x1da2f4568a5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.up 86 [82, 70, 118]), 0x1da2b45288d),
((.up 86 [94, 70, 118]), 0x1da2f45688d),
((.up 86 [70, 118, 22]), 0x1da2b44682d),
((.low 86 [88, 82, 94, 70, 118, 22]), 0x3b05e0b015a2904602c),
((.low 86 [85, 88, 94, 70, 118, 22]), 0x3b05e0b015a2a84602c),
((.low 86 [85, 88, 82, 70, 118, 22]), 0x3b0580ad1542904602c),
((.low 86 [85, 88, 82, 94, 118, 22]), 0x3b05e0b015a2a85202c),
((.low 86 [85, 88, 82, 94, 70, 22]), 0x2f0580ad1542904602c),
((.up 87 [85, 83, 95]), 0x17e2bc558a7),
((.up 87 [85, 83, 119]), 0x1de2bc558a7),
((.up 87 [83, 71, 119]), 0x1de2bc5388f),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x3b85f0b015e2984702e),
((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e),
((.low 87 [88, 85, 83, 95, 119, 23]), 0x3b85f0b015e2a85302e),
((.low 87 [88, 85, 83, 95, 71, 23]), 0x2f8580af1542984702e),
((.cycle [87, 88, 95, 96]), 0x1822fc588af),
((.up 88 [87, 86, 72]), 0x2c4578ad),
((.up 88 [87, 84, 72]), 0x2c4578a9),
((.up 88 [87, 96, 72]), 0x304588af),
((.up 88 [87, 72, 120]), 0x3c4588af),
((.up 88 [86, 84, 72]), 0x2c4568a9),
((.up 88 [86, 96, 72]), 0x304588ad),
((.up 88 [86, 72, 120]), 0x3c4588ad),
((.up 88 [84, 96, 72]), 0x304588a9),
((.up 88 [84, 72, 120]), 0x3c4588a9),
((.up 88 [96, 72, 120]), 0x3c4608b1),
((.low 89 [91, 93, 81, 73, 121, 25]), 0x1742d859832),
((.low 89 [90, 91, 93, 81, 73, 121]), 0x1742d85a0b3),
((.up 90 [89, 92, 74]), 0x1722d459895),
((.up 90 [92, 94, 74]), 0x17a2e45a895),
((.up 90 [92, 74, 26]), 0x1722d44a835),
((.up 90 [92, 122, 26]), 0x1ea2e45a835)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.up 90 [94, 82, 74]), 0x17a2d452895),
((.up 90 [94, 82, 122]), 0x1ea2f45a8a5),
((.up 90 [94, 74, 26]), 0x17a2d44a835),
((.up 90 [94, 122, 26]), 0x1ea2f45a835),
((.low 90 [89, 94, 82, 74, 122, 26]), 0x3d05e0b51642904a034),
((.low 90 [89, 92, 94, 74, 122, 26]), 0x3d05e0b816a2c84a034),
((.low 90 [89, 92, 94, 82, 122, 26]), 0x3d05e0b816a2c852034),
((.low 90 [89, 92, 94, 82, 74, 26]), 0x2f05c0b51642904a034),
((.cycle [90, 92, 94, 96]), 0x1822f45c8b5),
((.up 91 [92, 83, 27]), 0x2e45b8a7),
((.up 91 [92, 75, 27]), 0x2e45b897),
((.up 91 [92, 123, 27]), 0x3dc5c8b7),
((.up 91 [89, 75, 27]), 0x2dc59897),
((.up 91 [89, 123, 27]), 0x3dc5b8b3),
((.up 91 [95, 83, 27]), 0x2fc5b8a7),
((.up 91 [95, 75, 27]), 0x2fc5b897),
((.up 91 [95, 123, 27]), 0x3dc5f8b7),
((.up 91 [83, 75, 27]), 0x2dc53897),
((.up 91 [83, 123, 27]), 0x3dc5b8a7),
((.up 91 [75, 123, 27]), 0x3dc5b897),
((.cycle [91, 92, 95, 96]), 0x1822fc5c8b7),
((.up 92 [91, 90, 96]), 0x1822e45b8b5),
((.up 92 [91, 90, 84]), 0x1722dc5a8a9),
((.up 92 [91, 90, 124]), 0x1f22e45b8b5),
((.up 92 [91, 96, 84]), 0x1822e45b8a9),
((.up 92 [91, 96, 124]), 0x1f23045c8b7),
((.up 92 [91, 84, 124]), 0x1f22e45b8a9),
((.up 92 [91, 76, 124]), 0x1f22e45b899),
((.up 92 [90, 96, 84]), 0x1822e45a8a9),
((.up 92 [90, 96, 76]), 0x1822e45a899),
((.up 92 [90, 96, 124]), 0x1f23045c8b5),
((.up 92 [90, 84, 76]), 0x1722d454899)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.up 92 [90, 84, 124]), 0x1f22e45a8a9),
((.up 92 [90, 76, 124]), 0x1f22e45a899),
((.up 92 [96, 84, 76]), 0x1822e454899),
((.up 92 [96, 84, 124]), 0x1f23045c8a9),
((.up 92 [96, 76, 124]), 0x1f23045c899),
((.up 92 [84, 76, 124]), 0x1f22e454899),
((.low 92 [91, 90, 84, 76, 124, 28]), 0x3e05c8b61682a04c038),
((.low 92 [91, 90, 96, 84, 76, 28]), 0x3005c8b61682a04c038),
((.up 93 [94, 95, 77]), 0x2fc5e8bb),
((.up 93 [94, 89, 77]), 0x2f45d8b3),
((.up 93 [94, 85, 77]), 0x2f45d8ab),
((.up 93 [94, 77, 125]), 0x3ec5e8bb),
((.up 93 [95, 89, 77]), 0x2fc5d8b3),
((.up 93 [95, 85, 77]), 0x2fc5d8ab),
((.up 93 [95, 77, 125]), 0x3ec5f8bb),
((.up 93 [85, 77, 125]), 0x3ec5d8ab),
((.up 94 [93, 96, 90]), 0x1822f45d8b5),
((.up 94 [93, 96, 86]), 0x1822f45d8ad),
((.up 94 [93, 96, 126]), 0x1fa3045e8bb),
((.up 94 [93, 96, 30]), 0x1822f45d83d),
((.up 94 [93, 90, 86]), 0x17a2ec5a8ad),
((.up 94 [93, 90, 126]), 0x1fa2f45d8b5),
((.up 94 [96, 90, 86]), 0x1822f45a8ad),
((.up 94 [96, 90, 78]), 0x1822f45a89d),
((.up 94 [96, 90, 126]), 0x1fa3045e8b5),
((.up 94 [96, 90, 30]), 0x1822f45a83d),
((.up 94 [96, 86, 78]), 0x1822f45689d),
((.up 94 [96, 86, 126]), 0x1fa3045e8ad),
((.up 94 [96, 78, 126]), 0x1fa3045e89d),
((.up 94 [96, 126, 30]), 0x1fa3045e83d),
((.up 94 [90, 126, 30]), 0x1fa2f45a83d),
((.low 94 [93, 90, 86, 78, 126, 30]), 0x3f05e8ba1682b04e03c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.up 95 [96, 93, 91]), 0x1822fc5d8b7),
((.up 95 [96, 93, 87]), 0x1822fc5d8af),
((.up 95 [96, 93, 127]), 0x1fe3045f8bb),
((.up 95 [96, 93, 31]), 0x1822fc5d83f),
((.up 95 [96, 91, 79]), 0x1822fc5b89f),
((.up 95 [96, 91, 127]), 0x1fe3045f8b7),
((.up 95 [96, 87, 79]), 0x1822fc5789f),
((.up 95 [96, 87, 127]), 0x1fe3045f8af),
((.up 95 [96, 87, 31]), 0x1822fc5783f),
((.up 95 [96, 79, 127]), 0x1fe3045f89f),
((.up 95 [96, 79, 31]), 0x1822fc4f83f),
((.up 95 [96, 127, 31]), 0x1fe3045f83f),
((.up 95 [93, 91, 87]), 0x17e2ec5b8af),
((.up 95 [93, 87, 127]), 0x1fe2fc5d8af),
((.up 95 [87, 79, 127]), 0x1fe2fc5789f),
((.up 95 [87, 127, 31]), 0x1fe2fc5783f),
((.low 95 [93, 91, 87, 79, 127, 31]), 0x3f85f8ba16c2b84f03e),
((.cycle [95, 96, 127, 128]), 0x2023fc608bf),
((.low 96 [94, 92, 88, 80, 128, 32]), 0x400608bc1702c050040),
((.low 96 [95, 92, 88, 80, 128, 32]), 0x400608be1702c050040),
((.low 96 [95, 94, 88, 80, 128, 32]), 0x400608be1782c050040),
((.low 96 [95, 94, 92, 80, 128, 32]), 0x400608be1782e050040),
((.low 96 [95, 94, 92, 88, 128, 32]), 0x400608be1782e058040),
((.low 96 [95, 94, 92, 88, 80, 32]), 0x3045f0bc1702c050040),
((.low 96 [95, 94, 92, 88, 80, 128]), 0x400608be1782e0580a0),
((.up 100 [108, 116, 36]), 0x1d236464849),
((.up 100 [116, 68, 36]), 0x1d232444849),
((.low 100 [99, 98, 108, 116, 68, 36]), 0xe81b032444048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0xe81a032444048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0xd81a032444048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0xe81b034064848),
((.low 100 [99, 98, 104, 108, 116, 68]), 0xe81b034064888)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.low 102 [101, 98, 110, 118, 70, 38]), 0xec1b83344604c),
((.low 102 [101, 104, 98, 118, 70, 38]), 0xec1a03344604c),
((.low 102 [101, 104, 98, 110, 70, 38]), 0xdc1a03344604c),
((.low 102 [101, 104, 98, 110, 118, 38]), 0xec1b83406684c),
((.low 102 [101, 104, 98, 110, 118, 70]), 0xec1b83406688c),
((.up 103 [111, 119, 71]), 0x1de37c6788f),
((.up 103 [111, 119, 39]), 0x1de37c6784f),
((.low 103 [101, 99, 111, 119, 71, 39]), 0xee1bc33c4704e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0xee1a033c4704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0xde1a033c4704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0xee1bc3406784e),
((.low 103 [104, 101, 99, 111, 119, 71]), 0xee1bc3406788e),
((.cycle [103, 111, 119, 127]), 0x1fe3bc6f8cf),
((.up 104 [103, 102, 72]), 0x344678cd),
((.up 104 [103, 100, 72]), 0x344678c9),
((.up 104 [103, 112, 72]), 0x384688cf),
((.up 104 [103, 120, 72]), 0x3c4688cf),
((.up 104 [102, 100, 72]), 0x344668c9),
((.up 104 [102, 112, 72]), 0x384688cd),
((.up 104 [102, 120, 72]), 0x3c4688cd),
((.up 104 [100, 112, 72]), 0x384688c9),
((.up 104 [100, 120, 72]), 0x3c4688c9),
((.up 104 [112, 120, 72]), 0x3c4708d1),
((.up 106 [108, 110, 122]), 0x3d46e8d9),
((.up 106 [108, 122, 74]), 0x3d46c895),
((.up 106 [110, 122, 74]), 0x3d46e895),
((.low 106 [105, 110, 98, 122, 74, 42]), 0x3d06e094),
((.low 106 [105, 108, 98, 122, 74, 42]), 0x3d06c094),
((.low 106 [105, 108, 110, 98, 74, 42]), 0x3706c094),
((.low 106 [105, 108, 110, 98, 122, 42]), 0x3d06e0d8),
((.cycle [106, 108, 110, 112]), 0x3846e8d9),
((.cycle [106, 108, 122, 124]), 0x3e47a8d9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.cycle [106, 110, 122, 126]), 0x3f47a8dd),
((.up 107 [108, 111, 123]), 0x1ee37c6c8d7),
((.up 107 [108, 111, 75]), 0x1be3646b897),
((.up 107 [108, 111, 43]), 0x1be3646b857),
((.up 107 [108, 123, 75]), 0x1ee3646b897),
((.up 107 [108, 123, 43]), 0x1ee3646b857),
((.up 107 [111, 123, 75]), 0x1ee37c6b897),
((.up 107 [111, 123, 43]), 0x1ee37c6b857),
((.up 107 [111, 75, 43]), 0x1be35c4b857),
((.up 107 [123, 75, 43]), 0x1ee35c4b857),
((.low 107 [105, 111, 99, 123, 75, 43]), 0xf61bc35c4b056),
((.low 107 [108, 105, 99, 123, 75, 43]), 0xf61b035c4b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0xde1b035c4b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0xf61bc3606b856),
((.low 107 [108, 105, 111, 99, 123, 75]), 0xf61bc3606b896),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 112]), 0x3846c8d7),
((.up 108 [107, 106, 100]), 0x3646b8c9),
((.up 108 [107, 106, 124]), 0x3e46c8d7),
((.up 108 [107, 106, 76]), 0x3646b899),
((.up 108 [107, 100, 124]), 0x1f23646b8c9),
((.up 108 [106, 112, 100]), 0x3846c8c9),
((.up 108 [106, 112, 124]), 0x3e4708d9),
((.up 108 [106, 112, 76]), 0x3846c899),
((.up 108 [106, 100, 124]), 0x3e46c8c9),
((.up 108 [106, 100, 76]), 0x36464899),
((.up 108 [106, 124, 76]), 0x3e46c899),
((.up 108 [100, 124, 76]), 0x1f236464899),
((.low 108 [107, 112, 100, 124, 76, 44]), 0x3e0700d91ac3204c058),
((.up 109 [110, 111, 77]), 0x37c6e8db),
((.up 109 [110, 125, 77]), 0x3ec6e8db),
((.up 109 [111, 125, 77]), 0x3ec6f8db)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.low 109 [110, 111, 105, 101, 125, 45]), 0xfa1bc3706d85a),
((.up 110 [109, 112, 106]), 0x3846e8db),
((.up 110 [109, 106, 102]), 0x3746d8cd),
((.up 110 [109, 106, 126]), 0x3f46e8db),
((.up 110 [112, 106, 102]), 0x3846e8cd),
((.up 110 [112, 106, 126]), 0x3f4708dd),
((.up 110 [112, 106, 78]), 0x3846e89d),
((.up 110 [112, 106, 46]), 0x3846e85d),
((.up 110 [106, 102, 126]), 0x3f46e8cd),
((.up 110 [106, 102, 78]), 0x3746689d),
((.up 110 [106, 102, 46]), 0x3746685d),
((.up 110 [106, 126, 78]), 0x3f46e89d),
((.up 110 [106, 126, 46]), 0x3f46e85d),
((.low 110 [109, 112, 102, 126, 78, 46]), 0x3f0700dd1b43304e05c),
((.up 111 [112, 109, 107]), 0x1c237c6d8d7),
((.up 111 [112, 109, 103]), 0x1c237c6d8cf),
((.up 111 [112, 109, 127]), 0x1fe3846f8db),
((.up 111 [112, 107, 103]), 0x1c237c6b8cf),
((.up 111 [112, 107, 127]), 0x1fe3846f8d7),
((.up 111 [112, 107, 79]), 0x1c237c6b89f),
((.up 111 [112, 107, 47]), 0x1c237c6b85f),
((.up 111 [112, 103, 127]), 0x1fe3846f8cf),
((.up 111 [112, 103, 79]), 0x1c237c6789f),
((.up 111 [112, 103, 47]), 0x1c237c6785f),
((.up 111 [112, 127, 79]), 0x1fe3846f89f),
((.up 111 [112, 127, 47]), 0x1fe3846f85f),
((.up 111 [112, 79, 47]), 0x1c237c4f85f),
((.up 111 [109, 107, 103]), 0x1be36c6b8cf),
((.up 111 [109, 107, 127]), 0x1fe37c6d8d7),
((.up 111 [109, 103, 127]), 0x1fe37c6d8cf),
((.up 111 [107, 103, 127]), 0x1fe37c6b8cf),
((.up 111 [107, 103, 79]), 0x1be35c6789f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.up 111 [107, 127, 79]), 0x1fe37c6b89f),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f),
((.up 111 [103, 127, 47]), 0x1fe37c6785f),
((.low 111 [112, 109, 103, 127, 79, 47]), 0x3f8700df1b43384f05e),
((.low 111 [112, 109, 107, 127, 79, 47]), 0x3f8700df1b43584f05e),
((.low 111 [112, 109, 107, 103, 79, 47]), 0x3806f8da1ac3384f05e),
((.up 112 [111, 110, 104]), 0x1c237c6e8d1),
((.up 112 [111, 110, 128]), 0x2023846f8dd),
((.up 112 [111, 110, 80]), 0x1c237c6e8a1),
((.up 112 [111, 110, 48]), 0x1c237c6e861),
((.up 112 [111, 108, 128]), 0x2023846f8d9),
((.up 112 [111, 108, 80]), 0x1c237c6c8a1),
((.up 112 [111, 108, 48]), 0x1c237c6c861),
((.up 112 [111, 104, 48]), 0x1c237c68861),
((.up 112 [111, 128, 48]), 0x2023846f861),
((.up 112 [111, 80, 48]), 0x1c237c50861),
((.up 112 [110, 104, 128]), 0x2023846e8d1),
((.up 112 [110, 104, 48]), 0x1c237468861),
((.up 112 [110, 128, 80]), 0x2023846e8a1),
((.up 112 [110, 128, 48]), 0x2023846e861),
((.up 112 [110, 80, 48]), 0x1c237450861),
((.up 112 [108, 128, 80]), 0x2023846c8a1),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x400708dc1b034050060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x400708de1b034050060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x400708de1b834050060),
((.low 112 [111, 110, 108, 128, 80, 48]), 0x400708de1b836050060),
((.low 112 [111, 110, 108, 104, 80, 48]), 0x3846f0dc1b034050060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x400708de1b836068060),
((.low 112 [111, 110, 108, 104, 128, 80]), 0x400708de1b8360680a0),
((.up 116 [120, 124, 100]), 0x1f23c4748c9),
((.up 116 [120, 124, 84]), 0x1f23c4748a9),
((.up 116 [120, 124, 52]), 0x1f23c474869)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.up 116 [120, 100, 84]), 0x1e23a4648a9),
((.up 116 [120, 100, 52]), 0x1e23a464869),
((.up 116 [120, 84, 52]), 0x1e23a454869),
((.up 116 [124, 100, 84]), 0x1f23a4648a9),
((.up 116 [124, 100, 52]), 0x1f23a464869),
((.up 116 [124, 84, 52]), 0x1f23a454869),
((.up 116 [100, 84, 52]), 0x1d232454869),
((.low 116 [115, 114, 124, 100, 84, 52]), 0xf81d232054068),
((.low 116 [115, 114, 120, 100, 84, 52]), 0xf01d232054068),
((.low 116 [115, 114, 120, 124, 84, 52]), 0xf81e03a454068),
((.low 116 [115, 114, 120, 124, 100, 52]), 0xf81e03a464068),
((.up 118 [120, 126, 102]), 0x1fa3c4768cd),
((.up 118 [120, 126, 86]), 0x1fa3c4768ad),
((.up 118 [120, 126, 54]), 0x1fa3c47686d),
((.up 118 [120, 102, 86]), 0x1e23b4668ad),
((.up 118 [120, 102, 54]), 0x1e23b46686d),
((.up 118 [120, 86, 54]), 0x1e23b45686d),
((.up 118 [126, 102, 54]), 0x1fa3b46686d),
((.up 118 [126, 86, 54]), 0x1fa3b45686d),
((.low 118 [117, 114, 126, 102, 86, 54]), 0xfc1da3305606c),
((.low 118 [117, 120, 114, 126, 86, 54]), 0xfc1e03b45606c),
((.low 118 [117, 120, 114, 126, 102, 54]), 0xfc1e03b46606c),
((.cycle [118, 120, 126, 128]), 0x2023f4788ed),
((.up 119 [120, 127, 103]), 0x1fe3c4778cf),
((.up 119 [120, 127, 87]), 0x1fe3c4778af),
((.up 119 [120, 127, 55]), 0x1fe3c47786f),
((.up 119 [120, 103, 87]), 0x1e23bc678af),
((.up 119 [120, 103, 55]), 0x1e23bc6786f),
((.up 119 [120, 87, 55]), 0x1e23bc5786f),
((.up 119 [127, 103, 87]), 0x1fe3bc678af),
((.up 119 [127, 103, 55]), 0x1fe3bc6786f),
((.up 119 [103, 87, 55]), 0x1de33c5786f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.low 119 [117, 115, 127, 103, 87, 55]), 0xfe1de3385706e),
((.low 119 [120, 117, 115, 127, 87, 55]), 0xfe1e03bc5706e),
((.low 119 [120, 117, 115, 127, 103, 55]), 0xfe1e03bc6706e),
((.cycle [119, 120, 127, 128]), 0x2023fc788ef),
((.up 120 [119, 118, 116]), 0x1e23bc768e9),
((.up 120 [119, 116, 128]), 0x2023c4778e9),
((.up 120 [119, 116, 56]), 0x1e23bc74871),
((.up 120 [118, 116, 128]), 0x2023c4768e9),
((.up 120 [118, 128, 88]), 0x2023c4768b1),
((.up 120 [118, 128, 56]), 0x2023c476871),
((.up 120 [116, 128, 104]), 0x2023c4748d1),
((.up 120 [116, 128, 56]), 0x2023c474871),
((.up 120 [128, 104, 56]), 0x2023c468871),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x400788ec1d034058070),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x400788ee1d034058070),
((.low 120 [119, 118, 128, 104, 88, 56]), 0x400788ee1d834058070),
((.low 120 [119, 118, 116, 104, 88, 56]), 0x3c4770ec1d034058070),
((.low 120 [119, 118, 116, 128, 88, 56]), 0x400788ee1d83a058070),
((.low 120 [119, 118, 116, 128, 104, 88]), 0x400788ee1d83a0680b0),
((.up 122 [124, 126, 106]), 0x3f47c8f5),
((.up 122 [124, 106, 90]), 0x3e47a8b5),
((.up 122 [124, 106, 58]), 0x3e47a875),
((.up 122 [126, 106, 90]), 0x3f47a8b5),
((.up 122 [126, 106, 58]), 0x3f47a875),
((.up 122 [106, 90, 58]), 0x3d45a875),
((.low 122 [121, 124, 126, 114, 90, 58]), 0xfc1f03d45a074),
((.up 123 [124, 127, 107]), 0x1fe3e47b8d7),
((.up 123 [124, 127, 91]), 0x1fe3e47b8b7),
((.up 123 [124, 107, 91]), 0x1f23dc6b8b7),
((.up 123 [124, 107, 59]), 0x1f23dc6b877),
((.up 123 [127, 107, 91]), 0x1fe3dc6b8b7),
((.up 123 [127, 107, 59]), 0x1fe3dc6b877)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.up 123 [107, 91, 59]), 0x1ee35c5b877),
((.low 123 [121, 127, 115, 107, 91, 59]), 0xfe1ee3585b076),
((.low 123 [124, 121, 127, 115, 91, 59]), 0xfe1f03dc5b076),
((.up 124 [123, 122, 128]), 0x2023e47b8f5),
((.up 124 [123, 122, 116]), 0x1f23dc7a8e9),
((.up 124 [123, 122, 92]), 0x1f23dc7a8b9),
((.up 124 [123, 122, 60]), 0x1f23dc7a879),
((.up 124 [123, 128, 116]), 0x2023e47b8e9),
((.up 124 [123, 128, 60]), 0x2023e47b879),
((.up 124 [123, 116, 92]), 0x1f23dc748b9),
((.up 124 [123, 116, 60]), 0x1f23dc74879),
((.up 124 [123, 108, 92]), 0x1f23dc6c8b9),
((.up 124 [123, 92, 60]), 0x1f23dc5c879),
((.up 124 [122, 128, 116]), 0x2023e47a8e9),
((.up 124 [122, 128, 60]), 0x2023e47a879),
((.up 124 [122, 116, 92]), 0x1f23d4748b9),
((.up 124 [122, 116, 60]), 0x1f23d474879),
((.up 124 [122, 92, 60]), 0x1f23d45c879),
((.up 124 [128, 116, 92]), 0x2023e4748b9),
((.up 124 [128, 116, 60]), 0x2023e474879),
((.up 124 [116, 108, 92]), 0x1f23a46c8b9),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x4007c8f41d03605c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x4007c8f61d03605c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x4007c8f61e83605c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x4007c8f61e83a05c078),
((.low 124 [123, 122, 128, 116, 108, 60]), 0x4007c8f61e83a06c078),
((.low 124 [123, 122, 128, 116, 108, 92]), 0x4007c8f61e83a06c0b8),
((.up 125 [126, 127, 109]), 0x1fe3f47d8db),
((.up 125 [126, 127, 93]), 0x1fe3f47d8bb),
((.low 125 [127, 121, 117, 109, 93, 61]), 0xfe1f63685d07a),
((.low 125 [126, 121, 117, 109, 93, 61]), 0xfc1f63685d07a),
((.up 126 [125, 122, 118]), 0x1fa3ec7a8ed)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows32 : List C6Projection.Row := [((.up 126 [125, 122, 94]), 0x1fa3ec7a8bd),
((.up 126 [125, 118, 110]), 0x1fa3ec768dd),
((.up 126 [125, 118, 94]), 0x1fa3ec768bd),
((.up 126 [125, 110, 94]), 0x1fa3ec6e8bd),
((.up 126 [122, 118, 94]), 0x1fa3d4768bd),
((.up 126 [122, 118, 62]), 0x1fa3d47687d),
((.up 126 [122, 110, 62]), 0x1fa3d46e87d),
((.up 126 [122, 94, 62]), 0x1fa3d45e87d),
((.up 126 [118, 110, 94]), 0x1fa3b46e8bd),
((.low 126 [128, 122, 118, 110, 94, 62]), 0x4007e8f41d83705e07c),
((.low 126 [125, 128, 118, 110, 94, 62]), 0x4007e8fa1d83705e07c),
((.low 126 [125, 128, 122, 110, 94, 62]), 0x4007e8fa1e83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0x4007e8fa1e83b05e07c),
((.up 127 [128, 125, 123]), 0x2023fc7d8f7),
((.up 127 [128, 125, 111]), 0x2023fc7d8df),
((.up 127 [128, 123, 95]), 0x2023fc7b8bf),
((.up 127 [128, 123, 63]), 0x2023fc7b87f),
((.up 127 [128, 119, 111]), 0x2023fc778df),
((.up 127 [128, 111, 95]), 0x2023fc6f8bf),
((.up 127 [128, 111, 63]), 0x2023fc6f87f),
((.up 127 [125, 123, 119]), 0x1fe3ec7b8ef),
((.up 127 [125, 123, 95]), 0x1fe3ec7b8bf),
((.up 127 [125, 119, 95]), 0x1fe3ec778bf),
((.up 127 [125, 111, 95]), 0x1fe3ec6f8bf),
((.up 127 [123, 119, 95]), 0x1fe3dc778bf),
((.up 127 [123, 119, 63]), 0x1fe3dc7787f),
((.up 127 [123, 111, 95]), 0x1fe3dc6f8bf),
((.up 127 [123, 95, 63]), 0x1fe3dc5f87f),
((.up 127 [119, 111, 95]), 0x1fe3bc6f8bf),
((.up 127 [119, 111, 63]), 0x1fe3bc6f87f),
((.up 127 [111, 95, 63]), 0x1fe37c5f87f),
((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows32OK : C6Projection.checkRows cut rows32 = true := by decide +kernel
private def rows33 : List C6Projection.Row := [((.low 127 [128, 125, 119, 111, 95, 63]), 0x4007f8fa1dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e),
((.low 127 [128, 125, 123, 119, 95, 63]), 0x4007f8fa1ec3b85f07e),
((.low 127 [128, 125, 123, 119, 111, 63]), 0x4007f8fa1ec3b86f07e),
((.up 128 [127, 126, 124]), 0x2023fc7e8f9),
((.up 128 [127, 126, 120]), 0x2023fc7e8f1),
((.up 128 [127, 126, 112]), 0x2023fc7e8e1),
((.up 128 [127, 124, 120]), 0x2023fc7c8f1),
((.up 128 [127, 124, 112]), 0x2023fc7c8e1),
((.up 128 [127, 124, 96]), 0x2023fc7c8c1),
((.up 128 [127, 120, 112]), 0x2023fc788e1),
((.up 128 [127, 120, 96]), 0x2023fc788c1),
((.up 128 [127, 112, 96]), 0x2023fc708c1),
((.up 128 [126, 124, 120]), 0x2023f47c8f1),
((.up 128 [126, 124, 96]), 0x2023f47c8c1),
((.up 128 [126, 124, 64]), 0x2023f47c881),
((.up 128 [126, 120, 112]), 0x2023f4788e1),
((.up 128 [126, 120, 96]), 0x2023f4788c1),
((.up 128 [126, 120, 64]), 0x2023f478881),
((.up 128 [126, 112, 96]), 0x2023f4708c1),
((.up 128 [124, 120, 112]), 0x2023e4788e1),
((.up 128 [124, 120, 96]), 0x2023e4788c1),
((.up 128 [124, 120, 64]), 0x2023e478881),
((.up 128 [124, 112, 96]), 0x2023e4708c1),
((.up 128 [124, 112, 64]), 0x2023e470881),
((.up 128 [124, 96, 64]), 0x2023e460881),
((.up 128 [120, 112, 96]), 0x2023c4708c1),
((.up 128 [120, 112, 64]), 0x2023c470881),
((.up 128 [120, 96, 64]), 0x2023c460881),
((.extra 24 [9, 10, 11, 17, 18, 19, 20, 21, 22, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x1001fe3f87e8fc1f63e87c0f71ec3d0780ef1dc3b0758e71cc390700df1bc3706d8da1ae3586a8d41a6348660cb194),
((.extra 37 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x1001fe3f87e8fc1f63e87c0f71ec3d0780ef1dc3b0758e71c83806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 38 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x1001fe3f87e8fc1f63e87c0f71ec3d0780ef1dc3b0758e61c83806f8de1b836c6d0d91ae3586a8d41a6348660cb194)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows33OK : C6Projection.checkRows cut rows33 = true := by decide +kernel
private def rows34 : List C6Projection.Row := [((.extra 45 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x1001fe3f87e8fc1f63e87c0f71ec3d0780ef1d83ac738e61c83806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 51 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x1001fe3f87e8fc1f63e87c0f71ec3c0778ee1d83ac738e61c83806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 57 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 58, 59, 60, 61, 62, 63]), 0x1001fe3f87e8fc1f63e07b8f61e83c0778ee1d83ac738e61c83806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.dbl 9 1), 0xca894),
((.dbl 10 0), 0xcb816),
((.dbl 10 1), 0xcb896),
((.dbl 11 1), 0xcc898),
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
((.dbl 26 1), 0xdb8b6),
((.dbl 27 0), 0xdc838),
((.dbl 29 0), 0xde83c),
((.dbl 29 1), 0xde8bc),
((.dbl 30 0), 0xdf83e),
((.dbl 30 1), 0xdf8be),
((.dbl 31 0), 0xe0840),
((.dbl 31 1), 0xe08c0),
((.dbl 35 1), 0xe48c8),
((.dbl 37 1), 0xe68cc)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows34OK : C6Projection.checkRows cut rows34 = true := by decide +kernel
private def rows35 : List C6Projection.Row := [((.dbl 38 0), 0xe784e),
((.dbl 38 1), 0xe78ce),
((.dbl 42 0), 0xeb856),
((.dbl 42 1), 0xeb8d6),
((.dbl 43 0), 0xec858),
((.dbl 45 0), 0xee85c),
((.dbl 45 1), 0xee8dc),
((.dbl 46 0), 0xef85e),
((.dbl 46 1), 0xef8de),
((.dbl 47 0), 0xf0860),
((.dbl 47 1), 0xf08e0),
((.dbl 51 0), 0xf4868),
((.dbl 51 1), 0xf48e8),
((.dbl 53 0), 0xf686c),
((.dbl 53 1), 0xf68ec),
((.dbl 54 0), 0xf786e),
((.dbl 54 1), 0xf78ee),
((.dbl 55 0), 0xf8870),
((.dbl 57 0), 0xfa874),
((.dbl 57 1), 0xfa8f4),
((.dbl 58 0), 0xfb876),
((.dbl 58 1), 0xfb8f6),
((.dbl 59 0), 0xfc878),
((.dbl 59 1), 0xfc8f8),
((.dbl 60 1), 0xfd8fa),
((.dbl 61 0), 0xfe87c),
((.dbl 61 1), 0xfe8fc),
((.dbl 62 0), 0xff87e),
((.dbl 62 1), 0xff8fe),
((.dbl 63 0), 0x100880),
((.dbl 63 1), 0x100900),
((.nth 10 42 59), 0x7c8d712e1e42b817)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows35OK : C6Projection.checkRows cut rows35 = true := by decide +kernel
private def rows36 : List C6Projection.Row := [((.nth 11 17 31), 0xc114a26420825),
((.nth 11 17 35), 0xc914a26424825),
((.nth 11 18 31), 0xc114e26420827),
((.nth 11 19 26), 0x16e2a44c829),
((.nth 11 19 47), 0xe115226430829),
((.nth 11 19 59), 0xf91522643c829),
((.nth 11 19 61), 0xfd1522643e829),
((.nth 11 21 35), 0xc915a2642482d),
((.nth 11 24 42), 0xd71662642b833),
((.nth 11 25 35), 0xc916a26424835),
((.nth 11 26 31), 0x1822dc4c841),
((.nth 11 26 35), 0x1922dc4c849),
((.nth 11 26 42), 0x1ae2dc4c857),
((.nth 11 26 47), 0x1c22dc4c861),
((.nth 11 26 59), 0x1f22dc4c879),
((.nth 11 29 31), 0xc117a2642083d),
((.nth 11 29 42), 0xd717a2642b83d),
((.nth 11 29 59), 0xf917a2643c83d),
((.nth 11 30 47), 0xe117e2643083f),
((.nth 11 31 42), 0xd71822642b841),
((.nth 11 31 47), 0xe118226430841),
((.nth 11 31 51), 0xe918226434841),
((.nth 11 31 54), 0xef18226437841),
((.nth 11 31 59), 0xf91822643c841),
((.nth 11 35 42), 0xd71922642b849),
((.nth 11 35 47), 0xe119226430849),
((.nth 11 35 61), 0xfd1922643e849),
((.nth 11 37 59), 0xf919a2643c84d),
((.nth 11 38 42), 0xd719e2642b84f),
((.nth 11 38 59), 0xf919e2643c84f),
((.nth 11 42 46), 0xdf1ae2642f857),
((.nth 11 42 47), 0xe11ae26430857)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows36OK : C6Projection.checkRows cut rows36 = true := by decide +kernel
private def rows37 : List C6Projection.Row := [((.nth 11 42 51), 0xe91ae26434857),
((.nth 11 42 54), 0xef1ae26437857),
((.nth 11 42 55), 0xf11ae26438857),
((.nth 11 42 59), 0xf91ae2643c857),
((.nth 11 42 60), 0xfb1ae2643d857),
((.nth 11 46 59), 0xf91be2643c85f),
((.nth 11 47 51), 0xe91c226434861),
((.nth 11 47 53), 0xed1c226436861),
((.nth 11 47 54), 0xef1c226437861),
((.nth 11 47 55), 0xf11c226438861),
((.nth 11 47 59), 0xf91c22643c861),
((.nth 11 47 60), 0xfb1c22643d861),
((.nth 11 47 61), 0xfd1c22643e861),
((.nth 11 47 62), 0xff1c22643f861),
((.nth 11 47 63), 0x1011c226440861),
((.nth 11 53 59), 0xf91da2643c86d),
((.nth 11 54 59), 0xf91de2643c86f),
((.nth 11 55 59), 0xf91e22643c871),
((.nth 19 31 46), 0x6f8c115217c20829),
((.nth 19 31 59), 0x7c8c11521e420829),
((.nth 19 42 59), 0x7c8d71521e42b829),
((.nth 20 31 60), 0x7d8c11561ec2082b),
((.nth 25 31 60), 0x7d8c116a1ec20835),
((.nth 26 31 42), 0xd71822dc2b841),
((.nth 26 31 47), 0xe11822dc30841),
((.nth 26 31 59), 0xf91822dc3c841),
((.nth 26 42 47), 0xe11ae2dc30857),
((.nth 26 42 55), 0xf11ae2dc38857),
((.nth 26 42 59), 0xf91ae2dc3c857),
((.nth 26 47 55), 0xf11c22dc38861),
((.nth 26 47 59), 0xf91c22dc3c861),
((.nth 31 35 42), 0x6b8c918215c24841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows37OK : C6Projection.checkRows cut rows37 = true := by decide +kernel
private def rows38 : List C6Projection.Row := [((.nth 31 42 51), 0x748d71821a42b841),
((.nth 31 42 59), 0x7c8d71821e42b841),
((.nth 31 47 55), 0x788e11821c430841),
((.nth 31 47 59), 0x7c8e11821e430841),
((.nth 31 54 59), 0x7c8ef1821e437841),
((.nth 31 55 59), 0x7c8f11821e438841),
((.nth 35 42 55), 0x788d71921c42b849),
((.nth 35 47 55), 0x788e11921c430849),
((.nth 38 53 55), 0x788ed19e1c43684f),
((.nth 42 47 59), 0x7c8e11ae1e430857),
((.nth 42 47 60), 0x7d8e11ae1ec30857),
((.nth 42 59 60), 0x7d8f91ae1ec3c857),
((.nth 47 55 59), 0x7c8f11c21e438861),
((.pair 19 0 32 1), 0x54028),
((.pair 19 0 35 0), 0x1902a024028),
((.pair 19 0 59 0), 0x1f02a03c028),
((.pair 21 0 32 1), 0x5602c),
((.pair 21 0 37 0), 0x1982b02602c),
((.pair 21 0 55 0), 0x1e02b03802c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 31 0 32 1), 0x60040),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 47 0), 0x70060),
((.pair 32 1 55 0), 0x78070),
((.pair 32 1 59 0), 0x7c078),
((.pair 32 1 61 0), 0x7e07c),
((.pair 32 1 62 0), 0x7f07e),
((.pair 35 0 59 0), 0x1f03203c048)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows38OK : C6Projection.checkRows cut rows38 = true := by decide +kernel
private def rows39 : List C6Projection.Row := [((.pair 37 0 55 0), 0x1e03303804c),
((.pair 37 0 61 0), 0x1f83303e04c),
((.hole 5), 0x8304600c),
((.firstc false 2 5), 0x15f20d),
((.stayc false 3 1), 0x1692bf),
((.stayc false 4 1), 0x1732d3),
((.hole 10), 0x8584b016),
((.stayc false 5 1), 0x17d2e7),
((.incc false 5 2 10), 0xbf173a17),
((.stayc false 6 1), 0x1872fb),
((.stayc false 6 2), 0x1882fd),
((.hole 15), 0x88050020),
((.incc false 7 2 15), 0xc9187a21),
((.incc false 7 3 15), 0xc9988a21),
((.hole 17), 0x89052024),
((.stayc false 8 2), 0x19c325),
((.stayc false 8 3), 0x19d327),
((.incc false 8 3 17), 0xce992a25),
((.stayc false 9 2), 0x1a6339),
((.stayc false 9 3), 0x1a733b),
((.hole 20), 0x8a85502a),
((.stayc false 10 2), 0x1b034d),
((.stayc false 10 3), 0x1b134f),
((.incc false 10 3 20), 0xd89a6a2b),
((.hole 23), 0x8c058030),
((.incc false 11 3 23), 0xdd9b0a31),
((.incc false 11 4 23), 0xde1b1a31),
((.hole 24), 0x8c859032),
((.stayc false 12 3), 0x1c5377),
((.stayc false 12 4), 0x1c6379),
((.incc false 12 4 24), 0xe31bba33),
((.hole 27), 0x8e05c038)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows39OK : C6Projection.checkRows cut rows39 = true := by decide +kernel
private def rows40 : List C6Projection.Row := [((.incc false 13 4 27), 0xe81c5a39),
((.incc false 13 5 27), 0xe89c6a39),
((.stayc false 14 4), 0x1da3a1),
((.stayc false 14 5), 0x1db3a3),
((.hole 30), 0x8f85f03e),
((.stayc false 15 4), 0x1e43b5),
((.incc false 15 5 30), 0xf29daa3f),
((.incc false 15 6 30), 0xf31dba3f),
((.hole 33), 0x122044),
((.stayc false 16 4), 0x1ee3c9),
((.stayc false 16 5), 0x1ef3cb),
((.stayc false 16 6), 0x1f03cd),
((.incc false 16 6 33), 0xf81e5a45),
((.hole 34), 0x123046),
((.incc false 17 5 34), 0xfc9eea47),
((.incc false 17 6 34), 0xfd1efa47),
((.incc false 17 7 34), 0xfd9f0a47),
((.hole 36), 0x12504a),
((.stayc false 18 5), 0x2033f3),
((.stayc false 18 6), 0x2043f5),
((.incc false 18 6 36), 0x1021f9a4b),
((.stayc false 18 7), 0x2053f7),
((.incc false 18 7 36), 0x1029faa4b),
((.hole 39), 0x94068050),
((.incc false 19 6 39), 0x107203a51),
((.incc false 19 7 39), 0x107a04a51),
((.incc false 19 8 39), 0x108205a51),
((.hole 40), 0x129052),
((.stayc false 20 6), 0x21841d),
((.stayc false 20 7), 0x21941f),
((.incc false 20 7 40), 0x10ca0ea53),
((.stayc false 20 8), 0x21a421)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows40OK : C6Projection.checkRows cut rows40 = true := by decide +kernel
private def rows41 : List C6Projection.Row := [((.incc false 20 8 40), 0x10d20fa53),
((.hole 43), 0x9606c058),
((.incc false 21 7 43), 0x111a18a59),
((.incc false 21 8 43), 0x112219a59),
((.incc false 21 9 43), 0x112a1aa59),
((.stayc false 22 7), 0x22d447),
((.stayc false 22 8), 0x22e449),
((.stayc false 22 9), 0x22f44b),
((.stayc false 23 7), 0x23745b),
((.stayc false 23 8), 0x23845d),
((.stayc false 23 9), 0x23945f),
((.stayc false 24 7), 0x24146f),
((.stayc false 24 8), 0x242471),
((.stayc false 24 9), 0x243473),
((.hole 51), 0x9a074068),
((.stayc false 25 7), 0x24b483),
((.stayc false 25 8), 0x24c485),
((.incc false 25 8 51), 0x126241a69),
((.stayc false 25 9), 0x24d487),
((.hole 53), 0x9b07606c),
((.incc false 26 8 53), 0x12b24ba6d),
((.incc false 26 9 53), 0x12ba4ca6d),
((.incc false 26 10 53), 0x24da6d),
((.stayc false 27 8), 0x2604ad),
((.stayc false 27 9), 0x2614af),
((.stayc false 28 8), 0x26a4c1),
((.stayc false 28 9), 0x26b4c3),
((.stayc false 29 8), 0x2744d5),
((.stayc false 29 9), 0x2754d7),
((.hole 60), 0x9e87d07a),
((.stayc false 30 9), 0x27f4eb),
((.incc false 30 9 60), 0x13fa74a7b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows41OK : C6Projection.checkRows cut rows41 = true := by decide +kernel
private def rows42 : List C6Projection.Row := [((.hole 63), 0xa0080080),
((.incc false 31 10 63), 0x27fa81),
((.hole 1), 0x102004),
((.firstc true 0 1), 0x295205),
((.hole 2), 0x103006),
((.firstc true 1 2), 0x29f207),
((.incc true 1 2 2), 0x150295a07),
((.incc true 2 2 4), 0x2aa53f),
((.incc true 2 3 4), 0x2ab541),
((.stayc true 3 2), 0x2b4555),
((.stayc true 3 3), 0x2b5557),
((.incc true 4 3 8), 0x2bf569),
((.incc true 4 4 8), 0x2c056b),
((.stayc true 5 3), 0x2c957f),
((.stayc true 5 4), 0x2ca581),
((.hole 13), 0x8704e01c),
((.stayc true 6 3), 0x2d3593),
((.stayc true 6 4), 0x2d4595),
((.incc true 6 4 13), 0x16a2c9a1d),
((.incc true 6 5 13), 0x16aacaa1d),
((.hole 14), 0x8784f01e),
((.stayc true 7 3), 0x2dd5a7),
((.stayc true 7 4), 0x2de5a9),
((.incc true 7 4 14), 0x16f2d3a1f),
((.stayc true 7 5), 0x2df5ab),
((.incc true 7 5 14), 0x16fad4a1f),
((.incc true 7 6 14), 0x1702d5a1f),
((.incc true 8 4 16), 0x2e85bb),
((.incc true 8 5 16), 0x2e95bd),
((.incc true 8 6 16), 0x2ea5bf),
((.incc true 8 7 16), 0x2eb5c1),
((.stayc true 9 4), 0x2f25d1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows42OK : C6Projection.checkRows cut rows42 = true := by decide +kernel
private def rows43 : List C6Projection.Row := [((.stayc true 9 5), 0x2f35d3),
((.stayc true 9 6), 0x2f45d5),
((.stayc true 9 7), 0x2f55d7),
((.stayc true 10 4), 0x2fc5e5),
((.stayc true 10 5), 0x2fd5e7),
((.stayc true 10 6), 0x2fe5e9),
((.stayc true 10 7), 0x2ff5eb),
((.stayc true 11 4), 0x3065f9),
((.stayc true 11 5), 0x3075fb),
((.stayc true 11 6), 0x3085fd),
((.stayc true 11 7), 0x3095ff),
((.stayc true 12 4), 0x31060d),
((.stayc true 12 5), 0x31160f),
((.stayc true 12 6), 0x312611),
((.stayc true 12 7), 0x313613),
((.stayc true 13 4), 0x31a621),
((.stayc true 13 5), 0x31b623),
((.stayc true 13 6), 0x31c625),
((.stayc true 13 7), 0x31d627),
((.hole 28), 0x8e85d03a),
((.stayc true 14 5), 0x325637),
((.incc true 14 5 28), 0x192b1aa3b),
((.stayc true 14 6), 0x326639),
((.stayc true 14 7), 0x32763b),
((.incc true 14 7 28), 0x193b1ca3b),
((.stayc true 15 5), 0x32f64b),
((.stayc true 15 6), 0x33064d),
((.stayc true 15 7), 0x33164f),
((.stayc true 16 5), 0x33965f),
((.stayc true 16 6), 0x33a661),
((.stayc true 16 7), 0x33b663),
((.stayc true 17 5), 0x343673)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows43OK : C6Projection.checkRows cut rows43 = true := by decide +kernel
private def rows44 : List C6Projection.Row := [((.stayc true 17 6), 0x344675),
((.stayc true 17 7), 0x345677),
((.stayc true 18 5), 0x34d687),
((.stayc true 18 6), 0x34e689),
((.stayc true 18 7), 0x34f68b),
((.stayc true 19 5), 0x35769b),
((.stayc true 19 6), 0x35869d),
((.stayc true 19 7), 0x35969f),
((.stayc true 20 5), 0x3616af),
((.stayc true 20 6), 0x3626b1),
((.stayc true 20 7), 0x3636b3),
((.stayc true 21 5), 0x36b6c3),
((.stayc true 21 6), 0x36c6c5),
((.stayc true 21 7), 0x36d6c7),
((.hole 44), 0x9686d05a),
((.incc true 22 6 44), 0x1bb36ba5b),
((.stayc true 22 7), 0x3776db),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 6), 0x3806ed),
((.stayc true 23 7), 0x3816ef),
((.hole 49), 0x132064),
((.stayc true 24 7), 0x38b703),
((.incc true 24 7 49), 0x1c5b80a65),
((.incc true 24 8 49), 0x1c6381a65),
((.hole 50), 0x133066),
((.stayc true 25 8), 0x396719),
((.incc true 25 8 50), 0x1cb38ba67),
((.incc true 25 9 50), 0x1cbb8ca67),
((.hole 52), 0x13506a),
((.stayc true 26 9), 0x3a172f),
((.incc true 26 9 52), 0x1d0b96a6b),
((.incc true 26 10 52), 0x397a6b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows44OK : C6Projection.checkRows cut rows44 = true := by decide +kernel
private def rows45 : List C6Projection.Row := [((.stayc true 27 9), 0x3ab743),
((.hole 56), 0x139072),
((.incc true 28 10 56), 0x3aba73)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows45OK : C6Projection.checkRows cut rows45 = true := by decide +kernel
private def rows : List C6Projection.Row := (((((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ (rows6 ++ rows7)) ++ (rows8 ++ (rows9 ++ rows10)))) ++ (((rows11 ++ (rows12 ++ rows13)) ++ (rows14 ++ (rows15 ++ rows16))) ++ ((rows17 ++ (rows18 ++ rows19)) ++ (rows20 ++ (rows21 ++ rows22))))) ++ ((((rows23 ++ rows24) ++ (rows25 ++ (rows26 ++ rows27))) ++ ((rows28 ++ (rows29 ++ rows30)) ++ (rows31 ++ (rows32 ++ rows33)))) ++ (((rows34 ++ (rows35 ++ rows36)) ++ (rows37 ++ (rows38 ++ rows39))) ++ ((rows40 ++ (rows41 ++ rows42)) ++ (rows43 ++ (rows44 ++ rows45))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ (rows6 ++ rows7)) ++ (rows8 ++ (rows9 ++ rows10)))) ++ (((rows11 ++ (rows12 ++ rows13)) ++ (rows14 ++ (rows15 ++ rows16))) ++ ((rows17 ++ (rows18 ++ rows19)) ++ (rows20 ++ (rows21 ++ rows22))))) ((((rows23 ++ rows24) ++ (rows25 ++ (rows26 ++ rows27))) ++ ((rows28 ++ (rows29 ++ rows30)) ++ (rows31 ++ (rows32 ++ rows33)))) ++ (((rows34 ++ (rows35 ++ rows36)) ++ (rows37 ++ (rows38 ++ rows39))) ++ ((rows40 ++ (rows41 ++ rows42)) ++ (rows43 ++ (rows44 ++ rows45))))) (C6Projection.checkJoin cut (((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ (rows6 ++ rows7)) ++ (rows8 ++ (rows9 ++ rows10)))) (((rows11 ++ (rows12 ++ rows13)) ++ (rows14 ++ (rows15 ++ rows16))) ++ ((rows17 ++ (rows18 ++ rows19)) ++ (rows20 ++ (rows21 ++ rows22)))) (C6Projection.checkJoin cut ((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ((rows5 ++ (rows6 ++ rows7)) ++ (rows8 ++ (rows9 ++ rows10))) (C6Projection.checkJoin cut (rows0 ++ rows1) (rows2 ++ (rows3 ++ rows4)) (C6Projection.checkJoin cut rows0 rows1 rows0OK rows1OK) (C6Projection.checkJoin cut rows2 (rows3 ++ rows4) rows2OK (C6Projection.checkJoin cut rows3 rows4 rows3OK rows4OK))) (C6Projection.checkJoin cut (rows5 ++ (rows6 ++ rows7)) (rows8 ++ (rows9 ++ rows10)) (C6Projection.checkJoin cut rows5 (rows6 ++ rows7) rows5OK (C6Projection.checkJoin cut rows6 rows7 rows6OK rows7OK)) (C6Projection.checkJoin cut rows8 (rows9 ++ rows10) rows8OK (C6Projection.checkJoin cut rows9 rows10 rows9OK rows10OK)))) (C6Projection.checkJoin cut ((rows11 ++ (rows12 ++ rows13)) ++ (rows14 ++ (rows15 ++ rows16))) ((rows17 ++ (rows18 ++ rows19)) ++ (rows20 ++ (rows21 ++ rows22))) (C6Projection.checkJoin cut (rows11 ++ (rows12 ++ rows13)) (rows14 ++ (rows15 ++ rows16)) (C6Projection.checkJoin cut rows11 (rows12 ++ rows13) rows11OK (C6Projection.checkJoin cut rows12 rows13 rows12OK rows13OK)) (C6Projection.checkJoin cut rows14 (rows15 ++ rows16) rows14OK (C6Projection.checkJoin cut rows15 rows16 rows15OK rows16OK))) (C6Projection.checkJoin cut (rows17 ++ (rows18 ++ rows19)) (rows20 ++ (rows21 ++ rows22)) (C6Projection.checkJoin cut rows17 (rows18 ++ rows19) rows17OK (C6Projection.checkJoin cut rows18 rows19 rows18OK rows19OK)) (C6Projection.checkJoin cut rows20 (rows21 ++ rows22) rows20OK (C6Projection.checkJoin cut rows21 rows22 rows21OK rows22OK))))) (C6Projection.checkJoin cut (((rows23 ++ rows24) ++ (rows25 ++ (rows26 ++ rows27))) ++ ((rows28 ++ (rows29 ++ rows30)) ++ (rows31 ++ (rows32 ++ rows33)))) (((rows34 ++ (rows35 ++ rows36)) ++ (rows37 ++ (rows38 ++ rows39))) ++ ((rows40 ++ (rows41 ++ rows42)) ++ (rows43 ++ (rows44 ++ rows45)))) (C6Projection.checkJoin cut ((rows23 ++ rows24) ++ (rows25 ++ (rows26 ++ rows27))) ((rows28 ++ (rows29 ++ rows30)) ++ (rows31 ++ (rows32 ++ rows33))) (C6Projection.checkJoin cut (rows23 ++ rows24) (rows25 ++ (rows26 ++ rows27)) (C6Projection.checkJoin cut rows23 rows24 rows23OK rows24OK) (C6Projection.checkJoin cut rows25 (rows26 ++ rows27) rows25OK (C6Projection.checkJoin cut rows26 rows27 rows26OK rows27OK))) (C6Projection.checkJoin cut (rows28 ++ (rows29 ++ rows30)) (rows31 ++ (rows32 ++ rows33)) (C6Projection.checkJoin cut rows28 (rows29 ++ rows30) rows28OK (C6Projection.checkJoin cut rows29 rows30 rows29OK rows30OK)) (C6Projection.checkJoin cut rows31 (rows32 ++ rows33) rows31OK (C6Projection.checkJoin cut rows32 rows33 rows32OK rows33OK)))) (C6Projection.checkJoin cut ((rows34 ++ (rows35 ++ rows36)) ++ (rows37 ++ (rows38 ++ rows39))) ((rows40 ++ (rows41 ++ rows42)) ++ (rows43 ++ (rows44 ++ rows45))) (C6Projection.checkJoin cut (rows34 ++ (rows35 ++ rows36)) (rows37 ++ (rows38 ++ rows39)) (C6Projection.checkJoin cut rows34 (rows35 ++ rows36) rows34OK (C6Projection.checkJoin cut rows35 rows36 rows35OK rows36OK)) (C6Projection.checkJoin cut rows37 (rows38 ++ rows39) rows37OK (C6Projection.checkJoin cut rows38 rows39 rows38OK rows39OK))) (C6Projection.checkJoin cut (rows40 ++ (rows41 ++ rows42)) (rows43 ++ (rows44 ++ rows45)) (C6Projection.checkJoin cut rows40 (rows41 ++ rows42) rows40OK (C6Projection.checkJoin cut rows41 rows42 rows41OK rows42OK)) (C6Projection.checkJoin cut rows43 (rows44 ++ rows45) rows43OK (C6Projection.checkJoin cut rows44 rows45 rows44OK rows45OK))))))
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
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 6 15 good prog cert
  simp at hi
end C6R7OldProjected
open C6R7OldProjected

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h12 m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  intro h27 h42 h67 h97 h106
  have m12 : Higher.Six.model (C6Projection.ofZ z) d' w' 12 = true := (C6Projection.modelSeenZ z d' w' 12 (by decide)).mpr h12
  have m27 : Higher.Six.model (C6Projection.ofZ z) d' w' 27 = true := (C6Projection.modelSeenZ z d' w' 27 (by decide)).mpr h27
  have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = false := Bool.eq_false_iff.mpr (fun e => h42 ((C6Projection.modelSeenZ z d' w' 42 (by decide)).mp e))
  have m67 : Higher.Six.model (C6Projection.ofZ z) d' w' 67 = false := Bool.eq_false_iff.mpr (fun e => h67 ((C6Projection.modelSeenZ z d' w' 67 (by decide)).mp e))
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  have m106 : Higher.Six.model (C6Projection.ofZ z) d' w' 106 = true := (C6Projection.modelSeenZ z d' w' 106 (by decide)).mpr h106
  have u0 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule0.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule0 unitGood0)
    intro k hk
    simp at hk
  rw [unitPrune0] at u0
  have m1 : Higher.Six.model (C6Projection.ofZ z) d' w' 1 = true := by simpa using C6Projection.satPow u0
  have u1 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule1.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule1 unitGood1)
    intro k hk
    simp at hk
  rw [unitPrune1] at u1
  have m65 : Higher.Six.model (C6Projection.ofZ z) d' w' 65 = true := by simpa using C6Projection.satPow u1
  have u2 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule2.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule2 unitGood2)
    intro k hk
    simp at hk
  rw [unitPrune2] at u2
  have m13 : Higher.Six.model (C6Projection.ofZ z) d' w' 13 = true := by simpa using C6Projection.satPow u2
  have u3 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule3.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule3 unitGood3)
    intro k hk
    simp at hk
  rw [unitPrune3] at u3
  have m77 : Higher.Six.model (C6Projection.ofZ z) d' w' 77 = true := by simpa using C6Projection.satPow u3
  have u4 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule4.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule4 unitGood4)
    intro k hk
    simp at hk
  rw [unitPrune4] at u4
  have m49 : Higher.Six.model (C6Projection.ofZ z) d' w' 49 = true := by simpa using C6Projection.satPow u4
  have u5 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule5.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule5 unitGood5)
    intro k hk
    simp at hk
  rw [unitPrune5] at u5
  have m113 : Higher.Six.model (C6Projection.ofZ z) d' w' 113 = true := by simpa using C6Projection.satPow u5
  have u6 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule6.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule6 unitGood6)
    intro k hk
    simp at hk
  rw [unitPrune6] at u6
  have m8 : Higher.Six.model (C6Projection.ofZ z) d' w' 8 = true := by simpa using C6Projection.satPow u6
  have u7 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule7.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule7 unitGood7)
    intro k hk
    simp at hk
  rw [unitPrune7] at u7
  have m72 : Higher.Six.model (C6Projection.ofZ z) d' w' 72 = true := by simpa using C6Projection.satPow u7
  have u8 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule8.val 0x8000000000000000800000000000000000000000000000008) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule8 unitGood8)
    intro k hk
    change (0x8000000000000000800000000000000000000000000000008 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000800000000000000000000000000000008 : Nat) = (2^3) ||| ((2^131) ||| ((2^195))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m1,m65,m97]
  rw [unitPrune8] at u8
  have m33 : Higher.Six.model (C6Projection.ofZ z) d' w' 33 = false := by simpa using C6Projection.satPow u8
  have u9 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule9.val 0x8000000000000000800000000000000000000000000000008) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule9 unitGood9)
    intro k hk
    change (0x8000000000000000800000000000000000000000000000008 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000800000000000000000000000000000008 : Nat) = (2^3) ||| ((2^131) ||| ((2^195))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m1,m65,m97]
  rw [unitPrune9] at u9
  have m66 : Higher.Six.model (C6Projection.ofZ z) d' w' 66 = false := by simpa using C6Projection.satPow u9
  have u10 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule10.val 0x8000000000000000800000000000000000000000000000008) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule10 unitGood10)
    intro k hk
    change (0x8000000000000000800000000000000000000000000000008 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000800000000000000000000000000000008 : Nat) = (2^3) ||| ((2^131) ||| ((2^195))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m1,m65,m97]
  rw [unitPrune10] at u10
  have m69 : Higher.Six.model (C6Projection.ofZ z) d' w' 69 = false := by simpa using C6Projection.satPow u10
  have u11 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule11.val 0x8000000000000000800000000000000000000000000000008) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule11 unitGood11)
    intro k hk
    change (0x8000000000000000800000000000000000000000000000008 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000800000000000000000000000000000008 : Nat) = (2^3) ||| ((2^131) ||| ((2^195))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m1,m65,m97]
  rw [unitPrune11] at u11
  have m73 : Higher.Six.model (C6Projection.ofZ z) d' w' 73 = false := by simpa using C6Projection.satPow u11
  have u12 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule12.val 0x8000000000000000800000000000000000000000000000008) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule12 unitGood12)
    intro k hk
    change (0x8000000000000000800000000000000000000000000000008 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000800000000000000000000000000000008 : Nat) = (2^3) ||| ((2^131) ||| ((2^195))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m1,m65,m97]
  rw [unitPrune12] at u12
  have m81 : Higher.Six.model (C6Projection.ofZ z) d' w' 81 = false := by simpa using C6Projection.satPow u12
  have u13 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule13.val 0x800000008000000000000000800000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule13 unitGood13)
    intro k hk
    change (0x800000008000000000000000800000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000800000000000000000000000000000000 : Nat) = (2^131) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m65,m97,m113]
  rw [unitPrune13] at u13
  have m98 : Higher.Six.model (C6Projection.ofZ z) d' w' 98 = false := by simpa using C6Projection.satPow u13
  have u14 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule14.val 0x800000008000000000000000800000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule14 unitGood14)
    intro k hk
    change (0x800000008000000000000000800000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000800000000000000000000000000000000 : Nat) = (2^131) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m65,m97,m113]
  rw [unitPrune14] at u14
  have m99 : Higher.Six.model (C6Projection.ofZ z) d' w' 99 = false := by simpa using C6Projection.satPow u14
  have u15 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule15.val 0x800000008000000000000000800000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule15 unitGood15)
    intro k hk
    change (0x800000008000000000000000800000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000800000000000000000000000000000000 : Nat) = (2^131) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m65,m97,m113]
  rw [unitPrune15] at u15
  have m101 : Higher.Six.model (C6Projection.ofZ z) d' w' 101 = false := by simpa using C6Projection.satPow u15
  have u16 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule16.val 0x800000008000000000000000800000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule16 unitGood16)
    intro k hk
    change (0x800000008000000000000000800000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000800000000000000000000000000000000 : Nat) = (2^131) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m65,m97,m113]
  rw [unitPrune16] at u16
  have m105 : Higher.Six.model (C6Projection.ofZ z) d' w' 105 = false := by simpa using C6Projection.satPow u16
  have u17 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule17.val 0x800000008000000000000000000000008000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule17 unitGood17)
    intro k hk
    change (0x800000008000000000000000000000008000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000000000008000000000000000000000000 : Nat) = (2^99) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m49,m97,m113]
  rw [unitPrune17] at u17
  have m114 : Higher.Six.model (C6Projection.ofZ z) d' w' 114 = false := by simpa using C6Projection.satPow u17
  have u18 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule18.val 0x800000008000000000000000000000008000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule18 unitGood18)
    intro k hk
    change (0x800000008000000000000000000000008000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000000000008000000000000000000000000 : Nat) = (2^99) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m49,m97,m113]
  rw [unitPrune18] at u18
  have m115 : Higher.Six.model (C6Projection.ofZ z) d' w' 115 = false := by simpa using C6Projection.satPow u18
  have u19 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule19.val 0x800000008000000000000000000000008000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule19 unitGood19)
    intro k hk
    change (0x800000008000000000000000000000008000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000000000008000000000000000000000000 : Nat) = (2^99) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m49,m97,m113]
  rw [unitPrune19] at u19
  have m117 : Higher.Six.model (C6Projection.ofZ z) d' w' 117 = false := by simpa using C6Projection.satPow u19
  have u20 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule20.val 0x800000008000000000000000000000008000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule20 unitGood20)
    intro k hk
    change (0x800000008000000000000000000000008000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000000000008000000000000000000000000 : Nat) = (2^99) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m49,m97,m113]
  rw [unitPrune20] at u20
  have m121 : Higher.Six.model (C6Projection.ofZ z) d' w' 121 = false := by simpa using C6Projection.satPow u20
  have u21 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule21.val 0x10000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule21 unitGood21)
    intro k hk
    change (0x10000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x10000000000000000000000000000000000000000000000000 : Nat) = (2^196) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m98]
  rw [unitPrune21] at u21
  have m226 : Higher.Six.model (C6Projection.ofZ z) d' w' 226 = false := by simpa using C6Projection.satPow u21
  have u22 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule22.val 0x40000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule22 unitGood22)
    intro k hk
    change (0x40000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x40000000000000000000000000000000000000000000000000 : Nat) = (2^198) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m99]
  rw [unitPrune22] at u22
  have m227 : Higher.Six.model (C6Projection.ofZ z) d' w' 227 = false := by simpa using C6Projection.satPow u22
  have u23 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule23.val 0x400000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule23 unitGood23)
    intro k hk
    change (0x400000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x400000000000000000000000000000000000000000000000000 : Nat) = (2^202) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m101]
  rw [unitPrune23] at u23
  have m229 : Higher.Six.model (C6Projection.ofZ z) d' w' 229 = false := by simpa using C6Projection.satPow u23
  have u24 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule24.val 0x40000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule24 unitGood24)
    intro k hk
    change (0x40000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x40000000000000000000000000000000000000000000000000000 : Nat) = (2^210) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m105]
  rw [unitPrune24] at u24
  have m233 : Higher.Six.model (C6Projection.ofZ z) d' w' 233 = false := by simpa using C6Projection.satPow u24
  have u25 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule25.val 0x1000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule25 unitGood25)
    intro k hk
    change (0x1000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x1000000000000000000000 : Nat) = (2^84) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m42]
  rw [unitPrune25] at u25
  have m234 : Higher.Six.model (C6Projection.ofZ z) d' w' 234 = false := by simpa using C6Projection.satPow u25
  have u26 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule26.val 0x8000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule26 unitGood26)
    intro k hk
    change (0x8000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000000000000000000000000000000000000 : Nat) = (2^195) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m97]
  rw [unitPrune26] at u26
  have m5 : Higher.Six.model (C6Projection.ofZ z) d' w' 5 = false := by simpa using C6Projection.satPow u26
  have u27 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule27.val 0x8000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule27 unitGood27)
    intro k hk
    change (0x8000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000000000000000000000000000000000000 : Nat) = (2^195) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m97]
  rw [unitPrune27] at u27
  have m9 : Higher.Six.model (C6Projection.ofZ z) d' w' 9 = false := by simpa using C6Projection.satPow u27
  have u28 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule28.val 0x8000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule28 unitGood28)
    intro k hk
    change (0x8000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000000000000000000000000000000000000 : Nat) = (2^195) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m97]
  rw [unitPrune28] at u28
  have m17 : Higher.Six.model (C6Projection.ofZ z) d' w' 17 = false := by simpa using C6Projection.satPow u28
  have u29 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule29.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule29 unitGood29)
    intro k hk
    simp at hk
  rw [unitPrune29] at u29
  have m650 : Higher.Six.model (C6Projection.ofZ z) d' w' 650 = false := by simpa using C6Projection.satPow u29
  have u30 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule30.val 0x40000000000000000000000000000000400) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule30 unitGood30)
    intro k hk
    change (0x40000000000000000000000000000000400 : Nat).testBit k = true at hk
    rw [show (0x40000000000000000000000000000000400 : Nat) = (2^10) ||| ((2^138)) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl <;> simp [m5,m69]
  rw [unitPrune30] at u30
  have m261 : Higher.Six.model (C6Projection.ofZ z) d' w' 261 = true := by simpa using C6Projection.satPow u30
  have u31 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule31.val 0x4000000000000000000000000000000040000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule31 unitGood31)
    intro k hk
    change (0x4000000000000000000000000000000040000 : Nat).testBit k = true at hk
    rw [show (0x4000000000000000000000000000000040000 : Nat) = (2^18) ||| ((2^146)) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl <;> simp [m9,m73]
  rw [unitPrune31] at u31
  have m265 : Higher.Six.model (C6Projection.ofZ z) d' w' 265 = true := by simpa using C6Projection.satPow u31
  have u32 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule32.val 0x40000000000000000000000000000000400000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule32 unitGood32)
    intro k hk
    change (0x40000000000000000000000000000000400000000 : Nat).testBit k = true at hk
    rw [show (0x40000000000000000000000000000000400000000 : Nat) = (2^34) ||| ((2^162)) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl <;> simp [m17,m81]
  rw [unitPrune32] at u32
  have m273 : Higher.Six.model (C6Projection.ofZ z) d' w' 273 = true := by simpa using C6Projection.satPow u32
  have u33 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule33.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule33 unitGood33)
    intro k hk
    simp at hk
  rw [unitPrune33] at u33
  have m980 : Higher.Six.model (C6Projection.ofZ z) d' w' 980 = false := by simpa using C6Projection.satPow u33
  have u34 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule34.val 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule34 unitGood34)
    intro k hk
    change (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1300) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m650]
  rw [unitPrune34] at u34
  have m640 : Higher.Six.model (C6Projection.ofZ z) d' w' 640 = false := by simpa using C6Projection.satPow u34
  have u35 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule35.val 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule35 unitGood35)
    intro k hk
    change (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1960) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m980]
  rw [unitPrune35] at u35
  have m970 : Higher.Six.model (C6Projection.ofZ z) d' w' 970 = false := by simpa using C6Projection.satPow u35
  have u36 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule36.val 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule36 unitGood36)
    intro k hk
    change (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1280) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m640]
  rw [unitPrune36] at u36
  have m630 : Higher.Six.model (C6Projection.ofZ z) d' w' 630 = false := by simpa using C6Projection.satPow u36
  have u37 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule37.val 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule37 unitGood37)
    intro k hk
    change (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1940) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m970]
  rw [unitPrune37] at u37
  have m960 : Higher.Six.model (C6Projection.ofZ z) d' w' 960 = false := by simpa using C6Projection.satPow u37
  have u38 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule38.val 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule38 unitGood38)
    intro k hk
    change (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1260) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m630]
  rw [unitPrune38] at u38
  have m620 : Higher.Six.model (C6Projection.ofZ z) d' w' 620 = false := by simpa using C6Projection.satPow u38
  have u39 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule39.val 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule39 unitGood39)
    intro k hk
    change (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1920) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m960]
  rw [unitPrune39] at u39
  have m950 : Higher.Six.model (C6Projection.ofZ z) d' w' 950 = false := by simpa using C6Projection.satPow u39
  have u40 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule40.val 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule40 unitGood40)
    intro k hk
    change (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1240) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m620]
  rw [unitPrune40] at u40
  have m610 : Higher.Six.model (C6Projection.ofZ z) d' w' 610 = false := by simpa using C6Projection.satPow u40
  have u41 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule41.val 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule41 unitGood41)
    intro k hk
    change (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1900) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m950]
  rw [unitPrune41] at u41
  have m940 : Higher.Six.model (C6Projection.ofZ z) d' w' 940 = false := by simpa using C6Projection.satPow u41
  have u42 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule42.val 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule42 unitGood42)
    intro k hk
    change (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1220) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m610]
  rw [unitPrune42] at u42
  have m600 : Higher.Six.model (C6Projection.ofZ z) d' w' 600 = false := by simpa using C6Projection.satPow u42
  have u43 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule43.val 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule43 unitGood43)
    intro k hk
    change (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1880) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m940]
  rw [unitPrune43] at u43
  have m930 : Higher.Six.model (C6Projection.ofZ z) d' w' 930 = false := by simpa using C6Projection.satPow u43
  apply C6R7OldProjected.close hs hc sub
  intro k hk
  change (0x1000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000808000000000000140450000000000000000000000000000000000000000000000000000404580024045800000004080604580000000800100004008000040a060408 : Nat).testBit k = true at hk
  rw [show (0x1000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000808000000000000140450000000000000000000000000000000000000000000000000000404580024045800000004080604580000000800100004008000040a060408 : Nat) = (2^3) ||| ((2^10) ||| ((2^17) ||| ((2^18) ||| ((2^25) ||| ((2^27) ||| ((2^34) ||| ((2^55) ||| ((2^66) ||| ((2^84) ||| ((2^99) ||| ((2^131) ||| ((2^132) ||| ((2^134) ||| ((2^138) ||| ((2^145) ||| ((2^146) ||| ((2^155) ||| ((2^162) ||| ((2^195) ||| ((2^196) ||| ((2^198) ||| ((2^202) ||| ((2^210) ||| ((2^213) ||| ((2^227) ||| ((2^228) ||| ((2^230) ||| ((2^234) ||| ((2^242) ||| ((2^452) ||| ((2^454) ||| ((2^458) ||| ((2^466) ||| ((2^468) ||| ((2^523) ||| ((2^531) ||| ((2^547) ||| ((2^1200) ||| ((2^1220) ||| ((2^1240) ||| ((2^1260) ||| ((2^1280) ||| ((2^1300) ||| ((2^1860) ||| ((2^1880) ||| ((2^1900) ||| ((2^1920) ||| ((2^1940) ||| ((2^1960)))))))))))))))))))))))))))))))))))))))))))))))))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [m1,m5,m8,m9,m12,m13,m17,m27,m33,m42,m49,m65,m66,m67,m69,m72,m73,m77,m81,m97,m98,m99,m101,m105,m106,m113,m114,m115,m117,m121,m226,m227,m229,m233,m234,m261,m265,m273,m600,m610,m620,m630,m640,m650,m930,m940,m950,m960,m970,m980]
