import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def rootWords : List Nat := [0x81006,0x7807,0x9c0b807,0xb807,0x13807,0xe80d,0x1680d,0x4680d,0xbc07807,0x13c07807,0xbc0f80f,0x13c1780f,0x4384704e05c07807806,0x4780f,0x87903,0x780d,0x1080f,0x1080d,0x1880d,0x18821,0x1100600800700c,0x50821,0x58831,0x6a0740c815,0x12a0d40c815,0x1141280d00e015,0x720d40c815,0x8a903,0xae07c0c817,0xae0640b807,0x12e15c0c817,0x8b0960ac0780b806,0x8b903,0x720640b815,0x8c0980700800c814,0x8c0980700800c816,0x8c0980700640b014,0x4604c0380400640b014,0x8c0980400640b014,0x8c0380400640b014,0x8c911,0xf81d,0x2d83b,0x11a0b40e80f01c,0x4e81d,0x4f81f,0x5d83b,0x6d85b,0x8d903,0x8d915,0x740a80d,0xf40e815,0x1741e81d,0x2382702e03c0400740a00c,0x7c0b80f,0xfc0f817,0x17c0f817,0x17c1f81f,0x23c2782f03e04007c0b00e,0x840f819,0x1041081f,0x1841081f,0x840e819,0x1041081d,0x1841081d,0x10410819,0x18410819,0x18420821,0x6a0b414825,0x14a0d414825,0x14a0d416825,0x1241480d014025,0x1240680b014025,0x92903,0x5e0a413807,0xce0bc14827,0x14e0bc14827,0xce0a413807,0x1520e414825,0x940a80700c014824,0x940a80700c014826,0x940a80600a413024,0x94911,0x94919,0x1560bc1682b,0xd60ec1782b,0x2582b03603c0600b41200c,0x2582b03603c05a0a81200c,0x2582b03603c0600b41500c,0x2582b03603c0600b415024,0x2582b01e03005a0a81200c,0xfa1b41e82d,0x96929,0x7e0bc1580f,0xde0fc1782b,0x7e0bc1380f,0xde0fc17827,0xde0fc1780f,0x25c2b83703e0600bc1300e,0x25c2b83703e0600bc1500e,0xfe1bc1f82f,0x97919,0xc41782d,0xc417829,0x1041882f,0x1c41882f,0xc416829,0x1041882d,0x1c41882d,0x10418829,0x1c418829,0x1c420831,0x1321641c81d033,0x1320e40e81a033,0x9991b,0x7a0d419825,0x7a0d419815,0xea0f41a833,0x6a0cc12815,0xea0d419825,0x7a0d412815,0xea0f41a825,0xea0f41a815,0x16a0f41a815,0x16a1d41e835,0xea0d412815,0x16a1d41a815,0x2682d03a03c0700d412014,0x2682d03a03c06a0c812014,0x2682d03a03c0700d419014,0x820f41c835,0xf21d41c835,0x820e41a829,0x820e41a819,0xf21041c835,0x720d414819,0xf20e41a829,0xf20e41a819,0x820e414819,0xf21041c829,0xf21041c819,0x1721041c819,0x1721e420839,0xf20e414819,0x1721e41c819,0xfc1e83b,0x1ec1f83b,0x1ec1d833,0x820f41d835,0x820f41a82d,0x820f41a81d,0xfa1041e835,0x17a1041e835,0x820f41681d,0xfa1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0x17a1f41e835,0xfa0f41681d,0x17a1f41e82d,0x1822f42083d,0x820fc1d82f,0xfe1041f83b,0x820fc1781f,0xfe1041f82f,0xfe1041f81f,0x17e1fc2083f,0xfe0fc1781f,0x1822fc2083f,0x1821041f839,0x1821041e839,0x1821041c831,0x280300400410780e018020,0x2803004004107c0e018020,0x2803004004107c0f018020,0x2803004004107c0f01c020,0x2803004004107c0f01c030,0x2803002083e0780e018020,0x2802002083e0780e018020,0xa0911,0xa0919,0xa091d,0xa0929,0xa0935,0x2b84f,0x3384f,0x27807,0x33857,0x2b807,0x33807,0x1460cc15827006,0xa3903,0x1ac2784b,0x14a0d41682704b,0xa5903,0xa591b,0x3685d,0x2e80d,0x3680d,0x6686d,0xa60cc0d81702500c,0x1f43685d,0x13c2580f,0x1bc2f84f,0x17c2780f,0x1bc2780f,0x5386706e0bc13c2500e,0x2a41c82d053,0x15c29817,0x1dc2f857,0x17c2b817,0x35c2f857,0xee17c2b817,0x1dc2b817,0x35c2b817,0x1ae1dc2b817,0x5586b0760bc15c29016,0x17c2e85b,0x1ec2e85b,0x1ec2d853,0x1ec2d84b,0x1842e85b,0xfa1842e85b,0x1f43085d,0x3743085d,0x1f42e81d,0x3743e85d,0x1021f43085d,0xc217c2d857,0xc217c2b84f,0xfe1842f857,0xc217c2b81f,0x1be1842f857,0xfe1842f84f,0x1be1842f84f,0xfe1842f81f,0x1be1fc3085f,0xfe17c2b84f,0x1be1fc2f857,0x1c237c3085f,0x1c21842e821,0xb00e01001842e020,0xb00e01001842f020,0x580700800c21782e020,0x580700800c21782e020,0xb00e00c21782e020,0xb00e01001842f05c,0xb00800c21782e020,0xb0911,0xb0919,0xb091d,0xb091f,0xb0929,0xb092d,0xb092f,0xb0935,0xb0941,0xb094d,0xb094f,0xb0957,0x3986b,0x2c41c835066,0xb1903,0xb1915,0xb1917,0xb191b,0xb1925,0xb1933,0xb1947,0xb1953,0x1dc37867,0x37867,0x3b867,0x1bc3686b,0x1ec3686b,0x1ec3786b,0x1ec3582b,0x1c43686b,0x1f43686b,0xfa1b43582d,0x1f43886d,0xfa1c43682d,0x1c43682d,0x3b43886d,0x1f43682d,0x3b43e86d,0x3b43682d,0x1021f43886d,0x1e23b43886d,0xfe1c43786b,0xe21bc3582f,0xe21bc3382f,0xfe1c43784f,0xfe1c43782f,0x1de1fc3886f,0xe21bc2782f,0x1de1c43784f,0x1de1c43782f,0xfe1bc3584f,0xfe1bc3382f,0xfe1bc2782f,0x1de1fc3782f,0x1021fc3886f,0x1e23bc3886f,0xb80f01001c436030,0xb80f01001c437030,0x5c0780800e21b836030,0xb80f00e21b836030,0xb80f01001c43706c,0xb80800e21b836030,0xb8911,0xb8919,0xb891d,0xb8929,0xb892d,0xb892f,0xb8935,0xb8941,0xb894d,0xb8957,0xb8961,0x1dc3a873,0x1ec3a873,0x1ec39833,0x5c83d0760e81cc29032,0xf21dc3a873,0xfa1e43a873,0xf21d439835,0xfa1d439835,0xfa1e43a835,0x1ea1f43c875,0x1ea1e43a835,0x1ea1f43a835,0xba0f40f81d439034,0xba0f40f01d439034,0x1021f43c875,0xba903,0xba963,0xfe1e43b873,0xf21dc39857,0xfe1e43b867,0xfe1e43b857,0x1ee1fc3c877,0xf21dc33857,0x1ee1e43b857,0xfe1dc33857,0x5d87b07e0ee1c833056,0x1f23dc3c877,0xbb903,0xbb91b,0xbb975,0xf21dc3a839,0x1f21e43a839,0xbc0f81001e43a038,0xbc0f81001e43b038,0xbc0f80f21d83a038,0x5e07c0800f21d83a038,0x5e07c0800f21d83a038,0xbc0f81001e43b074,0xbc0800f21d83a038,0xbc911,0xbc919,0xbc91d,0xbc929,0xbc92f,0xbc935,0xbc941,0xbc961,0xbc971,0xbc973,0xfe1f43d873,0xfe1f43d86b,0xfe1f43d85b,0xfe1f43d83b,0x1f61fc3e87b,0xfa1ec3583b,0x1f61fc3d86b,0x2f43e83f07b0e41a82d03a,0x2f43e83e07b0e41a82d03a,0xbd91b,0xbd933,0xbd963,0xfa1ec3a86d,0xfa1ec3a83d,0xfa1d42e83d,0x1fa1f43a85d,0x2f83f04007d0e81b02e03c,0x2f83f04007d0f41b02e03c,0x2f83f04007d0f41d02e03c,0x2f83f04007d0f41d03603c,0x2f83f04007d0f41d03605c,0xbe919,0xbe929,0xbe92d,0xbe935,0xbe941,0xbe961,0xbe971,0xbe979,0xfe1ec3b86f,0xfe1ec3b85f,0xfe1ec3b83f,0xfe1ec2f83f,0x1fe1fc3b86f,0xfe1dc2f83f,0x1fe1fc3b83f,0x2fc3f84007f0ec1b82f03e,0x2fc3f84007f0f41b82f03e,0x2fc3f84007f0f41d82f03e,0x2fc3f84007f0f41d83703e,0x2fc3f84007f0f41d83705e,0xbf919,0xbf941,0xbf961,0xbf971,0xbf979,0x1021fc3e879,0x1021fc3e871,0x1021fc3e861,0x1021fc3e841,0x1021fc3c871,0x1021fc3c861,0x1021fc3c841,0x1021fc38861,0x1021fc38841,0x1021fc30841,0x1021f43c871,0x1021f43c861,0x1021f43c841,0x1021f438861,0x1021f438841,0x1021f430841,0x1021e438861,0x1021e438841,0x2022043c871,0x1021e430841,0x2022043c861,0x1021c430841,0x20220438861,0x2a44c889,0x2a04c089,0x2b44e88d,0xcc1582704680c,0x2bc4f88f,0x33c4f88f,0x33c5788f,0xce15c2784780e,0x4788d,0x47889,0x5088f,0x5888f,0x6888f,0x46889,0x5088d,0x6888d,0x50889,0x58889,0x68889,0x588a1,0x688a1,0x688b1,0x680b014023846088,0x2744c895,0x2d44c895,0x2644a815,0x2d44e895,0x2d44a815,0xb41382604a814,0x3644c895,0x3d45a895,0x27c4c897,0x1ae27c4c897,0x35c4c897,0x2644b817,0x35c4f897,0x27c4b817,0x35c4b817,0xd613c2604b816,0x2e44c897,0x1722644b895,0x13225c4a819,0x1b22844c897,0x1b22644b819,0x1722644a819,0x3605c0a013225044018,0x3605c0a013225844018,0x3605c09912c25044018,0x3605c0a01322584a018,0x3605009912c25044018,0x2e05009912c25044018,0x3605c0a01322584a088,0x5d89d,0x6d89d,0x5d89f,0x6d8bb,0x1b42e84f09c,0x2844e895,0x2744a88d,0x2f44e895,0x3744e895,0x3745e89d,0x3705e0a013a2504601c,0x37c4f897,0x2fc4f88f,0x37c4f88f,0x37c5f89f,0x3785f0a013e2584701e,0x2844f899,0x3045089f,0x3845089f,0x2844e899,0x3045089d,0x3845089d,0x30450899,0x38450899,0x384608a1,0x16a2b4548a5,0x15a2a452825,0x16a2a452825,0x16a2b452825,0x1682b052824,0x1682a052824,0x2bc548a7,0x2a453827,0x2bc53827,0x15c2a053826,0x1d22a4538a5,0x15229c52829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a05c0b015229852028,0x2e0580a914c29044028,0x3a05c0b015229852088,0x1762bc568ab,0x1762b45582b,0x1742b85582a,0x1742b8560ab,0x17a2b4558a5,0x3b05e0b015a2904602c,0x3b05e0b015a2a84602c,0x3b0580ad1542904602c,0x3b05e0b015a2a85208c,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x2f8580af1542984702e,0x2c4578a9,0x304588af,0x3c4588af,0x2c4568a9,0x304588ad,0x3c4588ad,0x304588a9,0x3c4588a9,0x3c4608b1,0x2ec5a8b3,0x2d459833,0x2ec59833,0x1742d059832,0x2e45a8b3,0x17a2ec5a8b3,0x17a2d459895,0x1ea2f45a8b3,0x16a2cc52895,0x1ea2d4598a5,0x1722d44a835,0x1ea2e45a835,0x17a2d452895,0x1ea2f45a8a5,0x1ea2f45a835,0x3d05e0b816a2904a034,0x3d05c0b51642904a034,0x3d05e0b816a2c84a034,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x1822f45c8b5,0x3dc5c8a7,0x2fc598a7,0x2fc59897,0x2cc53897,0x3dc598a7,0x2fc53897,0x3dc5f8a7,0x3dc5f897,0x3dc53897,0xf617c2c853096,0xf617c2e053096,0xf61702c853096,0xf617c2e059096,0xf617c2e0590a6,0xbe1702c853096,0x3045f8b9,0x3045c8b5,0x2e45a8a9,0x2e45a899,0x3e45c8b5,0x3045c8a9,0x3045c899,0x3e4608b9,0x3045c839,0x2e454899,0x3e45c8a9,0x2e454839,0x3e45c899,0x2e44c839,0x3e45c839,0x1822e45a8a9,0x1822e45a899,0x1f23045c8b5,0x1722d454899,0x1f22e45a8a9,0x1822e454899,0x1f23045c899,0x2fc5e8bb,0x2f45d8b3,0x2f45d8ab,0x3ec5e8bb,0x3ec5f8bb,0x2ec598ab,0x3ec5d8ab,0x3e85f0bc1762c85503a,0x1822f45d8b5,0x1822f45d8ad,0x1fa3045e8bb,0x17a2ec5a8ad,0x1fa2f45d8b5,0x1fa2f45d8ad,0x1822f45a8ad,0x1822f45a89d,0x1fa3045e8b5,0x1822f45a83d,0x1822f45689d,0x1fa3045e8ad,0x1822f45683d,0x1fa3045e89d,0x1fa3045e83d,0x17a2d45689d,0x1fa2f45a8ad,0x1fa2f45a83d,0x1fa2f45689d,0x3f05e8ba1682b04e03c,0x3f0600bd1742b04e03c,0x3f0600bd1742d04e03c,0x3045f8bb,0x1822fc5d8af,0x1fe3045f8bb,0x3045f8af,0x3045f89f,0x3fc608bf,0x3045f83f,0x1822fc5789f,0x1fe3045f8af,0x1fe3045f89f,0x2fc5d8af,0x3fc5f8bb,0x3fc5f8af,0x2fc5783f,0x3fc5f89f,0x3fc5f83f,0x2023fc608bf,0x1822fc5e8a1,0x2023045f8bd,0x1822fc5e841,0x2023045f8a1,0x1822f45c841,0x2023045e8a1,0x2023045c841,0x400608bc1702c050040,0x400608be1702c050040,0x400608be1782c050040,0x400608be1782e050040,0x400608be1782e058040,0x3045f0bc1702c050040,0x400608be1782e0580a0,0x1da3746688d,0xee1bc33c4704e,0x770de1a033c4704e,0xee1a033c4704e,0xde1a033c4704e,0xee1bc3406784e,0x1e23bc688cf,0x1fe3bc6f8cf,0x344678cd,0x384688cf,0x3c4688cf,0x3c4688cd,0x3c4708d1,0x3d46e8d9,0x3746c895,0x3d46c895,0x3d46e895,0x3d06e094,0x3d06c094,0x3706c094,0x3d06e0d8,0x3846e8d9,0x3e47a8d9,0x3f47a8dd,0x1ee37c6c8d7,0x1be3646b897,0x1be3646b857,0x1ee3646b857,0x1b235c4b857,0xf61bc35c4b056,0xf61b035c4b056,0xde1b035c4b056,0xf61bc3606b856,0x1fe3dc6f8d7,0x3846c8d7,0x3e46c8d7,0x3646b899,0x3e4708d9,0x3846c899,0x3e46c899,0x1f23846c899,0xf81c03646b098,0x37c6e8db,0x3ec6e8db,0x3ec6f8db,0xfa1bc3706d85a,0x3846e8db,0x3746d8cd,0x3f46e8db,0x3846e8cd,0x3f4708dd,0x3846e89d,0x3846e85d,0x3f46e8cd,0x3746689d,0x3f46e89d,0x3f0700dd1b43304e05c,0x1c237c6d8d7,0x1c237c6d8cf,0x1fe3846f8db,0x1c237c6b8cf,0x1fe3846f8d7,0x1c237c6b89f,0x1fe3846f8cf,0x1c237c6789f,0x1c237c6785f,0x1fe3846f89f,0x1fe3846f85f,0x1be36c6b8cf,0x1fe37c6d8d7,0x1be36c6b85f,0x1fe37c6d8cf,0x1fe37c6b8cf,0x1fe37c6b89f,0x1fe37c6b85f,0x1fe37c6789f,0x1fe37c6785f,0x3f86f8da1ac3384f05e,0x3f8700df1ac3384f05e,0x3f8700df1b43584f05e,0x3806f8da1ac3384f05e,0x2023846f8dd,0x1c237c6e8a1,0x1c237c6e861,0x1c237c6c861,0x2023846e8a1,0x2023846e861,0x1c237450861,0x400708dc1b034050060,0x400708de1b034050060,0x400708de1b834050060,0x400708de1b836050060,0x3846f0dc1b034050060,0x400708de1b836068060,0x400708de1b8360680a0,0x1f23c4748a9,0x3e0748a8,0x3c0748a8,0x3e0780e9,0x2023e4788e9,0x1fa3c4768ad,0x1fa3c47686d,0x1e23b4668ad,0x1fa3b45686d,0xfc1da3305606c,0xfc1e03b46606c,0x2023f4788ed,0x1fe3c4778cf,0x1fe3c4778af,0x1fe3c47786f,0x1e23bc678af,0x1e23bc6786f,0x1e23bc5786f,0x1fe3bc678af,0x1fe3bc6786f,0x1de33c5786f,0xfe1de3385706e,0xfe1e03bc5706e,0x2023fc788ef,0x1e23bc768e9,0x2023c4778ed,0x2023c4778e9,0x1e23bc74871,0x2023c477871,0x2023c4768e9,0x1e23b474871,0x2023c4748d1,0x2023c474871,0x1e23a458871,0x400788ec1d034058070,0x400788ee1d034058070,0x400788ee1d834058070,0x3c4770ec1d034058070,0x400788ee1d83a058070,0x400788ee1d83a0680b0,0x3f47c8f5,0x1fa3e47a8b5,0x3e47a8b5,0x3e47a875,0x3f47a8b5,0x3f47a875,0x3d45a875,0xfc1f03d45a074,0x1fe3e47b8d7,0x3fc7c8f7,0x3e47b8d7,0x3e47b877,0x3fc7b8d7,0x3fc7b877,0x3dc6b877,0xfe1f03dc6b076,0x1f23dc7a8e9,0x1f23dc7a879,0x2023e47b8d9,0x1f23dc748d9,0x1f23dc74879,0x2023e47a8e9,0x2023e47a8b9,0x2023e47a879,0x1f23d4748b9,0x1f23d474879,0x2023e4748d9,0x2023e46c8b9,0x2023e46c879,0x1f23a46c8b9,0x1f23a46c879,0x4007c8f41d03605c078,0x4007c8f61d03605c078,0x3e47b0f41d03605c078,0x4007c8f61e83605c078,0x4007c8f61e83a05c078,0x4007c8f61e83a06c0b8,0x1fe3f47d8db,0x1fe3f47d8bb,0x1fe3f47d87b,0x1fa3ec6d87b,0x1fa3ec5d87b,0x1fe3ec6d87b,0xfe1f63685d07a,0xfc1f63685d07a,0xfe1f83ec5d07a,0xfe1f83ec6d07a,0x2023fc7e8fb,0x1fa3ec7a8bd,0x1fa3ec6e8bd,0x2023f46e8bd,0x2023f46e87d,0x1fa3d4768bd,0x1fa3d46e87d,0x1fa3d45e87d,0x1fa3b46e8bd,0x1fa3745e87d,0x4007e8f41d83705e07c,0x4007e8fa1d83705e07c,0x4007e8fa1e83705e07c,0x4007e8fa1e83b05e07c,0x1fe3dc6f87f,0x4007f8f61dc3785f07e,0x4007f8fa1dc3785f07e,0x4007f8fa1ec3785f07e,0x4007f8fa1ec3b85f07e,0x4007f8fa1ec3b86f0be,0x2023fc7e8f9,0x2023fc7e8f1,0x2023fc7e8e1,0x2023fc7e8c1,0x2023fc7c8f1,0x2023fc7c8e1,0x2023fc7c8c1,0x2023fc788e1,0x2023fc788c1,0x2023fc708c1,0x2023f47c8f1,0x2023f47c8c1,0x2023f4788e1,0x2023f4788c1,0x2023f478881,0x2023f4708c1,0x2023e4788e1,0x2023e4788c1,0x2023e478881,0x2023e4708c1,0x2023e460881,0x2023c4708c1,0x2023c470881,0x4047f0fc1f038060080,0x4047f0fc1f03c070080,0x1001fe3f87e8fc1f63e87c0f71ec3c0778ee1d639c730e01be3786e0da1b235c6b0d51a834c690cc194,0x1001fe3f87e8fc1f63e87c0f71ec3c0778ee1d639c730e01be3786e0da1b235c6b0d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e03bc770eb1ce398700df1bc3706d0d91ae3586a8d41a6348660cb194,0x1001fe3f87e8fc1f63e87c0f71ec3c0778ee1d639c700df1bc3706d0d91ae3586a8d41a6348660cb194,0x1001fe3f87e8fc1f63e87c0f71ec3c0778ee1d6398700df1bc3706d0d91ae3586a8d41a6348660cb194,0xca814,0xca894,0xcb816,0xcb896,0xcc818,0xcc898,0xd2824,0xd28a4,0xd3826,0xd38a6,0xd4828,0xd582a,0xd58aa,0xd682c,0xd68ac,0xd78ae,0xd9832,0xd98b2,0xda834,0xda8b4,0xdc838,0xdc8b8,0xde83c,0xde8bc,0xdf83e,0xdf8be,0xe0840,0xe08c0,0xe68cc,0xe784e,0xeb856,0xeb8d6,0xee85c,0xee8dc,0xef85e,0xf08e0,0xf686c,0xf68ec,0xf786e,0xf78ee,0xf8870,0xf88f0,0xfa874,0xfa8f4,0xfb876,0xfb8f6,0xfc878,0xfc8f8,0xfd87a,0xfd8fa,0xfe87c,0xfe8fc,0xff87e,0xff8fe,0x100880,0x788e112a1c430815,0x7c8f112a1e438815,0x788c112e1c420817,0x608a913210414819,0x6b8c113215c20819,0x708c113218420819,0x768c11321b420819,0x788c11321c420819,0x7a8c11321d420819,0x7c8c11321e420819,0x7d8c11321ec20819,0x788e11321c430819,0x7c8f11321e438819,0x788c114e1c420827,0x7c8c114e1e420827,0x7a8df14e1d42f827,0x708c115218420829,0x788c11521c420829,0x7d8c11561ec2082b,0x788c11661c420833,0x7c8c11661e420833,0x788c116a1c420835,0x7c8c116a1e420835,0x788c117a1c42083d,0x788e117a1c43083d,0x7c8f117a1e43883d,0x788c117e1c42083f,0x7c8f117e1e43883f,0x788d71821c42b841,0x788dd1821c42e841,0x788df1821c42f841,0x778e11821bc30841,0x788e11821c430841,0x7c8e11821e430841,0x7c8ed1821e436841,0x7c8ef1821e437841,0x7b8f11821dc38841,0x7c8f11821e438841,0x7d8f11821ec38841,0x7d8f91821ec3c841,0xf119e3343884f,0x788e11be1c43085f,0x788ef1c21c437861,0x7a8f11c21d438861,0x7c8f11c21e438861,0x7d8f11c21ec38861,0x7e8f11c21f438861,0x7d8f91e21ec3c871,0x7f8f91e21fc3c871,0x4c018,0x54028,0x5602c,0x1e02b03802c,0x5702e,0x5a034,0x60040,0x6704e,0x6b056,0x70060,0x78070,0x7c078,0x7e07c,0x7f07e,0x1fc3383f04e,0x103006,0x2a0207,0x2ab541,0x2b5557,0x2c056b,0x2ca581,0x8704e01c,0x2d421d,0x16aacaa1d,0x8784f01e,0x2de5a9,0x2df5ab,0x1702d5a1f,0x2e95bd,0x2ea5bf,0x2eb5c1,0x2f35d3,0x2f45d5,0x2f55d7,0x2fd5e7,0x2fe5e9,0x2ff5eb,0x3075fb,0x3085fd,0x3095ff,0x31160f,0x312611,0x313613,0x31b623,0x31c625,0x31d627,0x8e85d03a,0x326639,0x19331ba3b,0x32763b,0x193b1ca3b,0x33064d,0x33164f,0x33a661,0x33b663,0x344675,0x345677,0x34e689,0x34f68b,0x35869d,0x35969f,0x3626b1,0x3636b3,0x36c6c5,0x36d6c7,0x9686d05a,0x3776db,0x1bbb6ca5b,0x3816ef,0x38c703,0x133066,0x396719,0x1cbb8ca67,0x13506a,0x3a172f,0x1d0b96a6b,0x397a6b,0x3ab743,0x139072,0x3aba73]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0xfec2f18950934b1fc429c853f09b623fa4d1c031074201324d0c61d0fd9267e21683e0933b110426b86d0933708bc10649998fde102c3f349978aae1bac2e185f8932b0b1c171826c9327170c3ff48b3926e259a25ec4bd116526264b482951261130e3f383710ffa1fec041835b009e00c44b3896909860b2c211831f081626224c8c7f30aae16a43fe87f90a2a0d5c131826b01a61fb4315895a931f17141f048438c42210a4c6c0830fe1262e00680ac931323b43f449878fee0a5c46e856b11520f8c2038936930b170c3f949839182233c4c0c3e7126d11ce2dc87f2859315a4239896685430b1c15082c892ff14dc4a1853892fb18a42a7404b80620f0c025497b8fe214fc29b84010a1525e606987ec90fb0854106483d8326060c4484837907a20da43cc87910fa21fc43b888304162202032c065006d25de3fe87f90c9e192411e855b0c2919362ad86110c99257636d895c92eb1fec0b582df008a0b2c4b9c0310532159a2a7c54f0712151a4b8c7f30baa25b24b7c7f312db186c2ac854e92d725ac10682e9053a0a8c000496b841e0002421c7f30ab2256a02ac02f052a0a443fe88810b6616944418805101e21fc4038879101221d4405886f101a21b440988691032219440f8861104a217441588591062215441b8851107a21344218849108e212c41f884f1072214c4198857105a216c413885f1042218c40d886b102a219c1ee805510810a6632f82990fdd25a62b4865f12cf1fbc3fd856b0ad215cc14c866092cb01140188568912f017c2e7889692c712f4273854292c315b432e829692bf04d406b815a92bb1834327495b86fa152a4acc7e711ca137406d87e90112027a4abc2eb05da015c030800102fa24424a1c4cb1285255612687ec92a7114422687e70fd2022447e49518a9a1fca4a7c4250fcd25361f489369297021402281f5129117660ed85d90ffd25260e081f0928f08d4131494588461f9a44cc4050f1a16dc44c494387ea0f824a0c1c30b52079249fc7fd0fe2195c32c87ef025e24f60ad893b86320c1a49cc8a9126e15aa28ac5a904661ff201bc033006e0002284c5090a2a0f8249bc031075124d6119834504d924ce32b856892630e843f742978ffa1fec2b688a9052d24be3f887030a7100c61d380310fdd226e3fb85890ad617fc1f3889a8bff17fc1cc85fa925b1fe41af80df0466071c18e82629257100c20383a8925322543fc49278812142c492c6eb0a71248e20487030aba17da331c6630b7e161244cc8e5113124863fd858b0e020d1c26086630ffd247e15682c6919b04441ab88fd04ea098a21ec399119a23fa218c5390daa1b3c2ce88fe815310dc21e80a90861247629b863d086d246e0e7835103cd246623d83ad08f9195630186f90c8d10ee21d84cf086d185e1fe85c90bf10f961f283a88ac71a642b1869289df155c2e185fe898b131432a869886a709341a98264844b098c112826484d3037c1a9816684bf098c12f826887db185c21b437586ea13bc1f649178046064c0dd8057122b01840004913804e0084114822b018d244617382e905d60bb4106821500ad243e00b80b3819a22aa057c0af004a02ca0b1c12f010e0c1c18d81e480b3016403f806a82c305840138162921b16442d385f49217136c27483e09213113437b84f10a85241e14a812f05a20b7c0b148a78aba229a482c2ad0a221ffa481c5890ffa1ffc37b85a90b7e17ea046c40d011a1fa2480c129025a015a209c7e90fde023420948ff87f610041f048fd81ba027a2eec5dd0b86079a47dc3ab07a923e60bf81810001031600b80c491ef028416c82c491eb07d40f348f389be13d41f048f188aa1ba429c48ef86d2021c06d811702cd1af60e081e4838f04bc11981c70d7a0a6c18348ed847604d418343d3819e0f4a475c0fb01ea02b2474c69f07c1130626086570d2d239e20284c90a71239629c84cb0a6d1fae0f681f5008d167e02f859e8c2702e405645878a0e143c1f0423f8b02161c2c142398c2608e411f87ea8a3314dc29c84df0a31238e1c6843691c31834362421d843a083246fc5bb07c123762ae88a491b7052c0ae48d98d961b1426b859b07c1235e17081e68357079c0d582c691ab13ac0a9854291a713ac400c5430a17142c28cc51907c1134e1fa84d30b3a0f822a4c255049a09442a488008a4f14dc293854091a3115c1f048cf89d62302466c5d30a91232e233849c9193183432348a38dee228a37ac6f506c6191a463c44b081610a2462c2910419230e22a86f30a6d230620486f70a6d22fe2888538917b114c30184248b2b101c2ca889e91770f541d583cc91730ed43f248b788321f9a25fc3a1097e0f2a26cc05d09b122d61d984a5079d22ce2738536916314741f046198c92186432648af89560ecc1e648ad811202b2455c00d005122a62b583ad0ad90f4e00b8028877f0f4c1df83ca812b025405048a78dce16fc2fb48a58de2228e2d485f491430ecc44fc37109620f3244ec4a507420f4214bc2970cc1226e2db88998b820f8244bc5a50d3a167a448c8910419225612582649127101c2fa41eb83d60cf419743bd807a0ef2448c20f0001223e17382e9041922360e782ad065d222e08882950589222604281e6910f00b406980dd01be1fb43f387f10a1a105c254843f070a14e2442c2650ff1) (ReplayFast.packedGroup 6 0xec41e6838307ed077613381dd0ffa01640e180870ff2037c0f4828304d10fd6248894e83d307a44f881db064f1fd43338a1884d31fe4119825e84cf1ffc33281dd13621fbc3fe812f00b2021c3fc80df096e1af4101831b04ce10140ad810d038e1a5a133c059010e1ff43ff83170ff2077435e81fb040619944d887ef025e070c06f84b704ce042c4dd815b0d2e1e2c4a9879307e9099e0ee87fd00b2021c1338268862f1fd41d98a0e84d326fc35e42678ffe19940ee89b10fde1ff409780590386021c3fc80df096e0dc41e585650d7a1a5c101831b05062214086829502ce056c18581530f921f4436a41dd80b2070c04387f901be26c43f784b70bd6145451286650cce1ffc3fa89df039e099c14181f080b31fe406f89b10fde1fdc20389c10b5a169c28a87fd025e09a437f86e30ffe278413e831d04fe09d41398281038e15a41d1800b03120164041810b02b506263fe812f06120bb406f87e70212056c0508079122e026c18b40598ffa04bc3ff830905d60ba417382ed01be228444f87f5076a0c9c0af802300f2064c02b831703120ad40c281dd00b10c9e3ff8327064a0162134c7f71382101c4d887ef096e289433286670ffe1fd451388b913621fbc25b89c1144a199c3fa86650ffe042c04187fd025e1fe428a85ad01be24b4131856904fa0c74139803104d2002c0a68179062d22e63fc84b713621fbc4e08a250cca1ffc33386690ffa04bc28a85ad01be098c18e828106120c1c17382e905d627fc02c88b90b2a181a513c7f703be07742fb85570fe501660d087f48017002c02c448f8fde0dc444f83af091e12441f0854309ba1fa4209800d115a10a2512c7fd025e1fe428a85ad01be24b41318697063a0a541834a238aba16ec30048938fee15744494a2186b60da450fc8dd0ff927463f884550a6e0fac2d0892712fe1ffc1a38922939727444e58618943b15640b987f2943705cc4db49cf8112273a46ec7f7080e23743fb4a198b0a1fd250bc23d0fee1574119864a942b23cc4e14a138fea0ecc2c14a1184760c1a507c23f0fe928361b886048a0b10dc21d85048d5b167c312c2ef0d590976312825d0fd9282e4b781ee89931f9420287ef09921bec3fe813b010e115406880db0fda1f9c1b886030846023407f820103821f9c30188430ffa1bec22a821d03d2281c0ea861d0ffd28260ea8950940f08f4119864e843b1f9420287ef09921bec3fe813b08aa164c10e4a0589a2166c3e786aa9407180c3f3421d8fce0dc430183cb13fe108c1d1808d043928063fe830711da08f43f4844f0c8d27fe32c82950d21142e2e4850b07c213742a142fd85ea0bf410649fd849609344db49fb8ffa15743f4823b001a02b430a80890caa1f9a4fcc7f904ca277c0ed818b03dd27de3fc826304d6009c4ef81db03cd20063fc880104c600b406f80d90a4e27d627887e890031b7c3fc8239046608dc3f484f10d8e1a7422688008a1310b43f644d9885a1362263c02d01ba037c06c80d30fce1fc43f487ed098e101427885090a81270e4e186df0a85146636f85188eeb1ddc1778774843b087418349d98ff209ac13189d913bd0c5e3fe89110611087618b80fe834306cc0bc821d034127ce12689df0fda166428449f1839e07ba1d8c7e50762176c0b987f287631fd41d8823e93df1b643f287f9080a132428b89c313de098c11b87e909e211342a149ef8b66169436c828304ea250404389530a31145e37280df13b50f0636e84070ff2145c1318239046e1fa427886c70d3a1a7c28583e11212016c2e483c113db18041c483f68a2f101c06e80d901a61f9c3f487ed098e145c48449eb880e1fe435f823304c600b406e80df0fce1fc4263853693d314243f649db805a276a4f3c7f90ffa08cc18e81c1060d279634883710aca0f2a4f1c31d060d04ee097813d027614dc22687e8931326243fd45ff8fe21fdc20385910ad617fc2fa839f13c5225644a87f893c716ec1cd897e93c31fe428a85e704ce277e125824f13bb153c3f949db81a6239c28b87ec912b225413249d9805a037c4bf49d78aae274a331c6630fe927563fc85151322092c135495b8fee101c2c8836506ae0d2c1b387f10ffa1ffc45185a9073615ac2ff839f0b76172428588f30a7522563fc8895049a093c3f987ed0aae256a4e9c1730fe5274632386490c1a18743f4890f0fd9273e06a809e939b19244e5c61b0fe525be0e9896e939302144e3c1c30bd625bc0f849c5806225a24b7c1cf039a25ba4e1c5a50b66142a4d6c7f10a7214fc20083fb126e23cc2d28566929b15a44a6856c92f316944794547839a26b21fac7f90ffa26f44bc87f905060c6c3fe87f5137a05cc06f87f306fa08cc13583070c5604f42a385270a82074c2cc83f50bc5270632985a90ad926fe3f387f901ba26f63fc82830466098a2eec1e7123607342ee87fe93771e5406f812f02b526e604285690ada00c40e1804f03ea07922eec7f306fa189c2ee8546936f210c3f649b58c361ffa4d9c1e503da0d540e681d312df25bc3ff484390861fca4d8c6570b2626be1d08568935b074c4d4494781aa1fe41ae89468aa71fcc4a885530a9526ae3f8850b134926a63f9854f0c52186c31387f90fda08cc1ae80d304cd0fc63f987f1134a239429b897f07c213ac1f885b50aaa25424d3c3850732))) ((.seq (ReplayFast.packedGroup 6 0x1c943b187190e3a1d4c394870e83a3072c0e880568a8f1fdc3f7825f0ff2131c1318239010e151c20283f902b60f84098869f0d9517c625584b102b61f9c07988fc8a8f1fe42638263046e1fa411c87f7010e1fbc12f866d0712056c0ae813101d61494365869f09e70f8422e83af09310e2627880a284d3016417387f70ff21ff414b898903860e243f88405095609a438483170a2217c42dd85470a8207bc18d85e301b21fa42798233060d17c63fd87f705c60a0c16781a503dd09a63f884ab080a1fe42ab85bb0a72144428687ff0fda034c13445bb8ff200b42268263046a1fa22abc7f1095610143fb87fb05c60a0c16781ef07821fd41d9851887831fc448281cd03a614e43f9839b070e15321c4c7f703861fe406f808703ca0a0c119826285cf1fe402c840705ce1fc425583890b521bdc2b6856b073e145c17189eb078200b406c89f50a6d145e45487ef12c21fc425584070ff60b14167811102261f9c22888a10a7224143fa438985ce1fc402c87fb0ffa0a5c4c483890dd6179c3ff89d505c6284c15682ce87130b9c3f88059052e16ac2d085870b5a1fe43fe8233131212ac20387fb097e14e41c98388897f1fe4131826b1322094c44343898ffa1fc43fd831d05c60c1c162813b0fde12fc276811f0a6e0d7e22887e685cf1fe402c87fb01be0b9c2d488a90ada15ac4b087ef073e04341c486dd0ffe225417182cd123e0abe157835f0fe90e263fd810d0ff2037c2038389010e0b1416f82e304c622544f582390ffe0f040ad815d02621494363869d0d3e0f8402d83af0b9227b21c4c4070ff617ec2fa83890736155c3f9851705c60b1228cc66f0b01145e3fc826304ca225411b825304a21ffc3f487ed0b9216ec28f899f08810f061e088950ffd0b9e3fc80df080e01643fd87fd052e262411985ad04c60c741718307025e1fbc1d082c503d3045c08c87e706e20efa051c44d0b0e150a02cc7f9096e01643f880a30e0209040f487f684830d8c1ae83510ffa1ffc32986650d2d07a63f88701080a26c43f784b713821ff41ab835d068a090409d87ff0bfe276c33281010d2e0e4c228844d0aca1f9c3f483cb0112003408780ad0172254a080c6e5117d028e02c87f109de1fe4051865313821bbc2b687f7038616942d984c702021ffc4f8828304c6099411b89f30fd211344734101896e1fc437784050cca146434d84510c0d028e27781010ffa01643f8840513621fbc25b87f903d21114051856d04661964131831d03820b9c18387ff0dca04ea051c7f909de016408081e9088a26c40e180a2888b1fc420284b7005a037406c80d30fce1fa43f68371082e14342148541086a05cc221837d0fe5028e3fe87f109de0b9c3ff86e501450b9e134828313e1028e3f884050fde12dc3fe813b0ff21ffc332851111ce14f4228844d07d61f9c3f48501128e022411a84cd09a20c741418275119a028c24d86d3060e07bc3d0869683d304043fe80590fe210144d887ef096e1fe411986ff02760b9c2b6865903d2279c28b888704d6093c3ff42e780b21fc420289b10fde12dc3fe86ff02761fe4119810109de16b42d585a70b420b9c13189d90a2e1ffa173c7fd063a09fc1418281060e0c2432c829505261a5c33486650cce1ffc0e782ed05d20bac0f881a100f6020400389168203040402c87f1080a1fdc37f85f109dd09ee069850d0fd9040602c87f10fee1bfc20284b70ff216ac2d08101005a034c4f4853882031fdc2d085ab00b21fc420289b10fde12dc3fe86ff02761fe411984ef04c609dc08085570bee25fc228844d0fce1fa400688ac820305cc3f940598ff2077402c856d0ca61ff44d887ef025e196406f810103d31fe43fe823313ce098a0e2c6e3036f199434941018fee1fe427780df03ba01642b686530cb226c43f787fd025e101c25b856b073e07a42f886ff0cfa1b8c11983a3112a09f418e827b060e0c340db82ed05ce1f2403c87f7080e1fbc09787f9038a015c07281730fe6155c2fe85b90b8a0f8422d8103020204243f38371011a108c1c384450a96093c317445b88b603823e4c15f02b6052c08487ed0fce11141b888848be31fdc2fa855702e61fca277c7f50cce0d7e1d9858083d31fdc3ff86e30cc613bc0b987f283bb0d7c1b687fd13821fda02cc9b10fde01640e181dd0be21f243e886530b4a15a41d187ff010e12dc0f481f503e60a0c12f4885882e109212fc7ff0ff2037c12f47d18ffe1ff404387f901be07a414182688f93077436c87fd00b217c40e180870ff2037c0f282830bc71fe4119826284cf105c21f41dd8f9207743298569074616944e080590386021c3fc80df13621fbc25b81e904ce07d40f9828304bf24a4132825f0fe6093c1c283990a95097e04387f901be097c1a9892904ca1fb43f9824f13be0df42a581db072a178c1e6810b009e001c0c780010052007403680188bc70ecc1d785e28f931ffc133c1dd0ff2016404389410506037c25b86530cca1a5c13182370fd208cc11c8225062e26c43f7810d05c207d41018569074616cc3c589ef04ce056c1c6839707f204c43c9c8d908711e2e027803b02f206b400082d1041e2312133c1dd0ff2016404389410506037c25b86530cca1a5c1318233047226c43f7810d040616cc2d289ef02b6057409885250d961a7c1f0805b075e) (ReplayFast.packedGroup 6 0x1ff42d285b3047208dc0c787e90052000400e80590032045408d810b0fce1fbc060c40b09f611d200cc01b03ea080c023815d0072030c00c40598fd21ff425686ef089a13c41c486cb071a23fc26b843880931fe402c87e5009203043fd836506ae0d8c1a583670fe21ff43fb87ff0b521024288856b127217d41f3839b0a7503060ee87f10e0212b412087f7138210243fe8357068a1ffc33281010a2213041cd8451089a111c29e85f50fd202641f5814109361334280404980b21f9402487f7010a03043fd8281115215ac4b087ef0062044c16282d500890a0602487f700b21f9406087f9010a070c0f2828305021fc414384a107de098c132841d0ffa16942d982390b0e08dc3f4844d0fd21fc427589a50a821b7c1c688ff0ffe10e41268508883b1fe402487f7018201643f28085038607941418281050e178c1f7c7f1094200b406e80d901a61f9c3f487ed082e1434173428792ce0fa414343ed8fde1fec3fe82950cc10a0617081f500921fdc02c87e501821fec0428119058a25a40188044818303042b686530ffa01243fb81c100921fdc02c87e507da1fc43fc80c10ada194c3fe82330ad600c445487ef010a079418d81f50506011413185bb021e034c14087ec87db1fe4060856d0ca61ff4119865911521fbc02487f701be04bc13187fd063a070418343b99196109a140c7e70fe2105c286828086531fc425685370a7e1a4c1c8848d129d030602c80c106520e3e3f884ad0fca194c2d285b30dde25342c389a509d60e5c29e43298ff21ff411987f900921fdc06087f100b21f940e1809505061ff42dd84ad0636098c06e80d901a61f9c3f487ed082e143414082e789ce231c1c8854085031ff43f884ad0fca1fbc4a68659060e04f42a0853f072219f44a742738896102c21b838b084504b632b81c70fdd030602c87e500921fe43fb81c3012a0a0c06f826504c607d404280970ffa194c11c894d0ad2129c0188237008a1fa408a84fb0fce112c2058437071e0e2c1c08429025a105c3f987ed04aa152a04bc7f901be08cc13140958fee02140f2404980b21f943fc8049115215ac49c87ef0062100c04a87fb052e258408982c505aa0b8c02280270106021413188950fe2228c119890313ae1fd204ac7f9009215ac02c87e512720f9c20188a90fde15b44e086590ffa08cc04a87f10dfe12b429b813b073616ec4f385f4812b1ff43fc80df010604bc085826304fa0c740ad8167060e1bfc25681530382150c1cd85f480931fe428a80c10ff60a043f8804913aa12fc035c6eb0ffd012602c85ab01820a1c3fc85150b4e0a043f887fb0fca16a43fe85a10b5a09c4171827f04ea01ac228844d088e1f9c3f487ed023e003416282c7032625a41478031009206b401687e70142025404b8001041e0604106818302fd01ae139831d0fe212842c384090ff61ff449385410ffe139c27684db0fd20c1c184800d12d20a3c17682e905d600c4440884110ee219c441887f10f621cc437886d10d6218c42f885b10ae214c427884b108a20ec41a882f1052208c40e88171022203c03e806a850f22cc3f242818ff21fec02c87e501be020c08c826304ef09c417181cf8ff61f940ddc045138a0b12060c7f90b4e16a43fe85150b4216ac2d680c10fe2102437f8587095a14e429e839b005a114422684470b761f9c3f4831d04fe09dc1408141001a02c405683070612064c11580890cb20a1c0dd87ef0ad2118c48580990936127433486650cce0ee41f787ff0fea17dc0e781a081331fb43f3809908390a7e3fe800b12220c22134c7f50cce16142f3869284a71fd4333819787761602060c0590fca030432b85690062129c3fc85a701be1454131826f04fe09c418e80830b521ff42d085ab0b5a268c02281150232042c3f3800700020a8c129813502721fa4225840b08f60fb422b800f071e0e041f081930052065c3f985c512a1094e1838309050e0a7a060c5a90ffa01643f287ef125a253202cc7f900b21fec060836312b504b63fb87f901be021c0f2828304ca24a412982510ffe1fb428f826681831fe402c82e70fee09a406088a90ad625843f7839f025a1fc420284ab04be0b8417188010ffe27dc4fc802703ce246c10a425f8fe212ac20287fb058a0b3c08881130fce114445087f5055a24143ff86df0a7104b63fb87f90ff6037c043810d058a0b8417181e704c609944fc87ff062e07340e9897d0fe5030613482e70ff201642d285b3098e03043f884050956161c0968263044b08dc3f4844d09e21502096c5a50b661fc42c385730ad20e843f787f703860a0c0f7812d0dbe1ffc4f8821583b6284a096c2750fe212ac20287fb0aae14e40838952818309a42b9856907421fbc1d1876b0b661fe42d284c70b5e1d3417387f703861d5402c87fb0eb61e043b98087021a079439e820303ea0b840f981fb05060b141638263044a09944c48291047208dc10f8779041a1fa410a85f104be0c5c194866d0efa151c35886df0d6e1ddc3a5815b02ba04a409680f301d6149439a81d10eb213cc060844b078723f43f340c18a4a1fa43fc80c1071e0e042a9825304a21fb4216844081831d1c39087430ede1fa4397875f07421cec1d187150ff21d9c21c8437085a135421784150e661fb424c849b0e5609440608255076a0f0c1d984210e9e))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x410781930a2224920c9c7fb0ffe0ab41678299051e159c10689a305d209140d38336830f0a5408982c48247012400c80210fca15bc3fb8085038607940fa81ab0fe2048c3fe85a50b66161c0c2c7e50fee02143f887fb0b2e15f42bd81af009a011c01a84af023e1fbc24c87e709d6115c22888ff0a81048e024801900421f942b787f7010a070c0f281ab00471f940fa87f7010a1fe42cb89bd035e0fbc0268047006a1fba010c04903561fc400c859107561014255821f004e00842b380ab0506008a055c7f10ff2099413182330ffa08dc3f4844d09e2149c2a087ff0a1a2552011c7fb05321fdc3f882e3058a0b3c1568905034a1ffc0f781c10ffa196c36f87ef0a7204441af4021843e009c3fc81ab0fe212ac2028021050626f41128262804301242c887f70386157c10f8081004e008401187f900321fec0d587f1095610140f789f1039a074c3ff87f30a9e1444314862704ca0c74171827f04f205ec0bc81a5059e0b1c08387ef024600040558233046e1ff43f485a50b661b7c22688d281570a8c0c381cd0396070c3f88193030a082c14e80ab0d861ae429e41238fe61fc42d1855512a20e1c1bd890b0a4d02ae3f6820f00c208340e880ab05e2031c0918308843f087c3fc80190ff601240d587f1095610141d585910ace0a6413d82e105060b3c15689050ffe0a4c3fe83ed04660fbc13942938fe2200436f84f50a7909ee3fb87f10ff61fe435e85dd1236079c12a87fd0fda1ffc06986df04ca0f0417182ce843f01242c887f70ff2070c0f281ab0fe212ac202821f046608963fe85a50b66161c112421f85061fe40d587f104e609ec14187f904e600b406e80d30fce1fb420b82928357087c3fc80df009200643fd81ab0fea16342c487e50fee020c08c835304e610660c581e506af07d4170823886a71f943fd827105c608e60228973058906ae00c87fb06ae1f9408c808304721fe411680df08321fdc0d587f904ca09540fa82e106a509563fb85dd04aa079a0d5c27105c60a0c0d58046883300643fd83570fca046404187f901be0d9c13288950ffe05cc3f9840d8b8625f21eec7fd0ace0f74362436784e20b8c02381ad058d0d5e3fc821f047208cc3fe80df009200643fd859107561fdc2b380870532196c3f7810d058a0b8417185dd03ce099412ac7ed039a074c12a89dc847300643fd82390fca0464041821f0ff2037c131827105c60b1414c85670062011211cc21f0ff2037c02480190ff616441d587f70ace021c14c826305c60a0c16286bd021a1ff432d87ee843f1fe406f80190ff601242b787f7010e070c0f281f505c20a0c139822d04721fd42c687e50232099416282c7008e087c1468007112108e63fc80df009215bc3fb808700321fec0e181e5050609cc11682e103ea08e43f2811906a700643fd87f904ca0b1c10f82a9041a083c124c7e5008e00ec00042398ff2037c024856f0fee021c00c81c303ca0a0c139822d05c20d4c3f380190ff201242b787f70ff6021c0e181e505c2037c1418273045a0d4c3048265046e1fa41b884b10896253c2118239082e102c38e87ed0fde046412482c5052205ec44843538ff6045c163817b02f20aa4448423989621cfc3fc80df009215bc3fb808700321fec0e181e5050609cc1ab87fd0b5e08dc3f4844b06e21824132858d0ea61cbc11682390ebe1d342d985a50ef20b8410187550ac21c5c3ad855f0ed61dcc3c087670e52253c2118419082e102c20687250e661fb439d87ef0e420d4c1288255049204343be87ff0e9e1fcc3b182c5058e153c148866d03a6176c106876f0eb20f8410c805d0d3e1474272845b0eee1b543a387430e6a1b7c3a5815d0e1602f439543578ff2037c024856f0fee021c0e189bd03c909ce13187f8803301243fc85930ae21f9400c856704e61fc42568357005a034c1f787ed126e14341f183e70a8109ce02485930fca15c400c85670062163c3fb80850ff2162c3fa836704661ff411c82370fd20f7436286870d121b643ff891b03ea011408a810b0fce09cc3f743dd8fca13ec27f893686cf1fe406f80490b261f942b880190ace00c42c787f70b160d9c3fa43578092164c3f285710032159c018858b0fea163c3fc83570ffa1bbc1ee82390d8a107611b89f487bb1f943fb87f906cf02141318271050601340d381e686af01242c987e50b1e1fdc04289bd0d79006602485930fca163c3fb80850ff2162c3fa85710386079414180190fe212b41ab87fd0b4a16cc377858706ce0e6c2268263046e1fa21cdc7e5134a26b21b3c7e5005a0fbc4d643578ff208cc3f887f9137a00b406e80d30fce1fb420b850d05250d1621383910706150421a844285271fb414187f902e609ac3f9837d0c5610fa140c4ad0cca1b9434c424f908e20fc41c8833105a209c41081f504061f940858045008e056c017803b007204a44078803100a201c404880b101a204c40c881b103e205441283dd105621044188849106d03de0fa82030216011407b815a848304d409c87e9081611d20eec24b049a093c3f987ed082e0df421f4141882e1fb204bc40b09ce11d200ec7fd0fca1fdc04281e503ea0c6c085812f02c6011c1848293007608a444840198ff2037c02485930fca163c3fb80850386079414181f30ac2162c3fa857102e6098c04b826502f6) (ReplayFast.packedGroup 6 0x5cc3f98843132e1fb43ff824d02960ab448f8341065d01fe00187c308121c0c22a80df00321fec2ae856f0b4214540d585f70a8601fc3f282870232242c2e085c50b921fd43f987ff04960ab44ca407f800616a422a84090e0606ac2a18a050286169c3fe87c30aba15bc2fb85150b4216ac3de80df003226243c88307062a0c74136826113fa02ac3ff86150b921b54328890b091e181200cc1a5003212dc256898d0fc900660d280270056000c2c789c10ffa08cc37c855d00fe020c04380190fca17d42fb89b109de16b43f7812f052a0c1c18e817304da1fcc4fe899280ff0694013802b0006163c4e087fd04661be42ae87f108aa24bc29b810103561ffc2b685f513fa19643d981e313c609b200cc1a5004e00ac001858f13821ff411986f90aba020c03f80870fca17d44d88019121a16b42d587ef025e04b413689fd0ffe19940e286970c0618fc3228565038e1f9c1e58313071604243f387ef139e23f43f4808b0a0904b600187fd04fa0c7413f8275025a1a5c34886650c0606243ff41a58b1e27043fe8233034a1fc406f81a9039612ec25b84a70fca1fbc4a6812f127e056c2d6816b0ad600c402241a980061be42c7855d0fb606a4454856b0bea1e1449541a98006163c0d287f101be27043fe82330df216b40e887ef0cae26c42b487e5074e046402281a902d609b40ae826113fa1ee43ff86650cc61b3c0b9898483a304bc08682951279072e0d287f101be163c4e087fd039622a42b587ef025e07443f2810b0062056c0b5804483a3163c0e588a90fde15b40d287f101be000c4e087fd04661be444981d104da27f43ff81c50c061f9c08481c1127d07462778003112625bc1418948839706943f880df0006163c4e087fd04661be40e587ef0cae26c434b86910fca199430187ff0fce27f408a81a904d9072e2d681a50fe2037c001858f13821ff411986f9039609b44fe87ff0cca071434b8603127e073608487e683971fc409780df000609f418e815b025a04245018690834b000c2c786f90aba11542568409034a1f343ed892f035617d20d2c409095a000c22a858f13821ff411986f90aba06944978537020214343ff87ed01a60934136831d035615b42b585f50fb206bc454878307ce0ea20d7c4ad0ffa26c43f7813b03820c1a0d5c5ab0b42161a0d2c0190fca06943f38373022a12b4001845508121be42c7855d0f8617d42d585a10b0e150c2d3892301be27043fe8233035209b405587e9001a0ddc1ce801b07e600a448583e1014a25643f741a98fca0c74138812d12c9069620480030df2163c2ae87c30bea16ac2d0858701be12b422a89c10ffa08cc30181c50d221ffc09681dd033b0c741364019881212b400184550df2163c4d887910fde006408487e706e2180c2ca83bf084a12442b1401993621fbc0018791095a115420486f90b1e15743e185f50b5616842c3854302861ef449180df13821ff4119821d0f4a006413680ab0fd2273c044800d0c2502ae204850b09ba1ffc1f0824b00d717143f9401980061e943f784550b0e150c0a180df0ffa0c7413a830712b223f405080ef07c21e7422e83af0939000e00180190fed012627587ee8007000c02487f906c60db41ae835106de1fec3f887fd0ffe164c2b884ad050214443f2860708a200b629f802189d626b200cc0030ff201242b785890b1e1fd43fd836506c60d2c3f887ff0812265c0b987f280071fe400c81ab0fe21824001802d01ba036406987e70fd21fb425484170a1a0d1421240038006006402480210fea1fe43fd86090b1a1f942c481ab0fe201ac13982370fd211340c284af023e01dc05587e70722108a0c2c7e50fee021420c87fa80ef044c08f899880d7000c00c804900421fd43fd858d0fca16243fb808504e20a0c1a981e702261fbc03587fd0cb6159c4d183bb000e01c401f8041000101ae02480210fea16343f285890fee021414186bc8007012401087f50b1a1f943fc80190ff616243fb808503561fc40e181e503ea0b8400180dd01a60fbc3f387ed0fde12a420b850d0226011c16383bb004719bc24a4003809200843fa87f90b1a1f942c487f7010a070c0f2828303e609cc1328221031e00a40ce800311f1008601087e500d61fdc04287f9009206ac3f880190b2e15f42bd80770046099406e80d30fce1fb42548123882e143424a40238092008400c806b0b2e15e401187fd0fca1fdc04287f903561fc412a89df03ea1ffc44b8511030901de14181a903cd008e01087e500d61fdc04280490356006401186bc80d700843f2812303561fc400c87fb081201ac013808500ee1ff437b819300fa05cc0d2407d8ff60b8c48f89d702e61ffc4c285f880ef00843f2806b00fa01dc04280270ff206ac3f88409024600643fd823304c60cfc17189d702e605ec0bc87f3132e1ffc15682cf051e2444000820f041a091419b85c70a9e25441be862e80d71fe40d587f1081200843f280190ff601ac3fe819306ce05cc0d280dd01b2034c3f387e90fda12a42868908834b1fcc3fc8265112a10343ff41938fe212bc089811f0fde1f9c22888ce80d71fe40d587f1081208cc0c985bb04c609ac06e80d30fce1fb4254850d0a72077403541938ff206ac3f8840900421f9409180190ff60cfc13882e306ce12bc089811f02f605e43f787e708a2))) ((.seq (ReplayFast.packedGroup 6 0x247c3ff82c5050607f40fd82030ac2157c06f800301de03e40e7815b02ba14940e987fd0b4a16cc36d84fd08f2115c1f081730fe6186c2ed86ce83bf0dc40eec173108602620e9c0df02b6257c09c87e908ea102c20883c2839f0acc3ff80df08aa101448286e90a86139c2758a050fd21ff436a82350397187c13640f981be1eb407c815a81df037c00187ef052a1ff42d285b30db603bc0ad815d025604c407587e9020a06de30686ca81d300643fb81c3010e03a43f281b70ff604640f281f505c2073a0dbc0e90fca00643fb81c301be000c04a8283036e046408581150fde1f9c32b86030976000c34886e10dda1ffc3fe89fd046609b20dbc7f703861f9404a81f50406021c06f8045006215a432b85730cb21fbc3fe8163025e01640ad40e980321fdc0e1808701be03a43fd81e504060b840fd81b7023a129416281c78be21fba0dbc0190fee070c04380e90ff6079418d81b7021a046408b87ef0fce0e841b8856912d20f3c2b987fd04660c1c09a81390fd2102c4638487123106de00c87f70386021c00180e90ff607940fe82e10406037c16382c512d20a644c483a1073e1ff43f785a501de056c0ae812b026203ac3f4860d034a1ffc36d81a9820a1b2a0d2c2ad055d0416292866d0d3e13ca077c7ef01be000c22a86f3080a1f2c1c485870fd2150c0958237001a137c05680ef09e503a600180190fee070c04380df136212dc27787ef1416080c074810b021a042408287e706e2180c0d287c90ffe1b840db41a5896e1bec20286910aca0efa074c00300321fdc0e184ef1416080c4d887ef096e021c06f80e9071a0e5c20283ff07f2056c03f812f0f6a04ac3fe87e90ca61bb4306879281d3000c00c87f7038613bc505833d040625bc4d887ef096e021c06f80e90f9a1e6c0ad815d025e1ed409587b90ffa1fa432986ed0b66183436587e1034a1ffc15689fd066d069600186ed0ca619943f181a50d3618e436740e9800600643fb81c314160a0c101808701be01fc22a86fb00b209b413089fd0ffe199428886970daa150c2b98a0480ff000c0ad815d025e1ff432986ed0d2e19943ff814b143501f60b9884280b308cc00182430ffa194c2d285b3046e016200cc003003201fc07487f108aa1c0c20484af09561284254849f0fca1f9c29d80dd025a15bc2c487f5031606a4042807d04da05cc0e341a9800603a43f8845508121c0c03f849f0a76006425584a1025a15bc0c585890fea12a43f380dd095e0d4c1368173038d062e119841d0ff904b614381a281d301fc00c87fb0006157406f811d01d216442b785890fca1fd4041836702e61fcc42181c702f605e43f6826d0466090c3fe86f1045a063c11b80010fd2083c1ee820d05320aa416282d30052006c4a885c30ffe052c0d340e980321fec03f811d01d21f94041812d0ad6258401882c505aa0112096c0e90fca020c00c87fb00fe047406f80030b56168428a8277025a09b41c283970bd217bc1fe826113fa071c1f087ff04a214743f6843f09021b3a096c0e90fca01fc00c85150106037c3fd811d000609dc13689fd0352071c3ff88a702e61fd2074c0190ff601fc08e80df0006157420384b1094a1f9c3f78967079203a42d486f1114a25843008087058a1f5430282d905c20b8c4e781f10fd2113c306818b0ca21f5c136407f80321fec001855d00fe1fc422a8703081224bc29b85110a1a144c0d587ff0fda27f4069812d0fca068c2c487f5120a06f419f834104da0b1c11981930ff906f6446832f03be17e20d3c7e50ffe1fec48f834105aa0cbc0d3804683471f942b583e7127104b603f87f10812000c22a892f0a1a1fb406985110ffe27f40d587030a6e00642c882970a2e13c417187e9046e09b203fc0190ff6000c03f802b0106021c3f2859111ba03a40f4810d126103a63f2859100321ff4119800301be03a413689fd038e1ffc0b9831681d31f943fe89890ff60b8c162407f81be00643fd800300fe04b40de85910b121f943fa811906ce05cc0bd817910861fb40e3826d0466090c3fe86f1045a08dc00087e9041e0f7410682990cb60aa416287ef12ea0b54172815b02ba011c02281310296068c07486c70ffe1a8414541c78fe609844fe89930a9d06f609680190ff622a42b589610fde04340de87e500620b1416a8044837b00643fd812d11521fbc0868003052e1bc44b0856b00fe037c2ae840711260e7c30087df0f321f5416282df06820b84171815b02ba07c409581310fd218340de86c70fba06943ff89fd029a09b419b8901045a0a9c155887c834b16741d888e8825b01fc06f80190ff616b428a85a90ffa07443f7812d0fca046428a85a10b5615bc00c80030aba09dc136826113fa1ffc37381a9034a0e141cb85e907fa25441f082510a3a26743f641a9800627f43ff86e704c216a43fe80190ff617ac4d482510fda147c367866d0cd60b1c3fa82e1138d069600189fd0ffe1b9c00c87fb0aba17dc45385c90b860f843f984570a3a09443f6818909321274336841708360b1c3f382d9014106263fa83bd0fc904b62d485ad0a2a01fc06f80190ff61ff40e887ef0ade000c4c48407074207a416282e304da09844fe87ff062e05cc3f985c30a9d02ae208847c80ff00643fd80030aba1c0c20487c300fe17d42fc85910b121efc3f287f50232) ((.seq (ReplayFast.packedGroup 6 0xb840dac9f1042a07ba06fc4050956144447840af803a1fc420284ab00321fdc0e1800308aa164c37d805911ce0404277850d0ffe282c3f689fd0506034c136401d80321fdc0018087003a02bc06f87e50236046408581150ff61fbc3f386571152180c2b3858b039e1fd43ff896f123627f419e81f5134605cc42181ad0fda03a60a5832e81bf02bc00e80190fee021c06f800301d2164c1d5858d0ff6159c3fa810d053225bc3f781e70cb60b8414187fd059e08cc15482b104da05cc421817b0fda091c000820f041903a63fb88a90ada1fbc08687fb0ca619643fe82330382058a057c01d00321fdc04380df015e1f940da87ef115208043fd80e906ae06fe3fb87e50006021c0f281e712de1fd403987f50ff605ac16a815b02ba0b1c1628303065619bc1118299051a0a7415f82b681d300643fb80af0fca00740da87ef1152021c00182010ff606fc022804700621e1c2b380710cbe03a20dfc0190fee02bc00e81b50fde22a4043800304020d4c3fd80df02d607d416a81e503ce0b1c162896f0f960a641468223037e059c3d883030ffa0a7437982a5057e1b1410682b70c1e091413641bf80061f2c3fb808703ce25bc19582b7057e1af414e41b5800602bc3f2801d00321fdc04380df037e08043fd8069041612a429885350252011402380310f0e01c42b381e705320b8416241298fce1fec00180a705aa273c162888b0fd20a6447087fc80d31fec3fb87e5010e01a410181f505c2056c02280f5058901a63fb87e50006021c0f281e712de1fd40348073808e0eec03840698fea06d43fd816b05aa056c0ae82c7058a01a409480730656088c337829100ae0af415b420b80321fdc05787e5037e0074043800304021fec1058299058a0b54023878711ae01c6001896f000e01c410ec001008200fa105c0030f5a115400c87f7010e007405781bf04021fec3f28567006224dc02283d907b60f8c1f382d5058a0a543fe86f30a861b2428887cf0d5108063fb87e5000615c42c585670fea00c44b788f5008906fe05787e5003a00643fb8087034615b42b5893900620f8c0df87fb12c2078e16281d385aa01120dfc0030fca021c06f86530ffa0114097816b02b6059c22a84ad0df61edc2a140af803a00643fb8087024a22a405787ee824b1fdc0018593075616343fd85670fea0a644b780e991ae0b12057c01d00321fdc0438003015e1fec4b082c505c2079c4b780e1862e284c0ed87fe815f00742b583a3000615b445480190fee021c06f86530cb21ff435e8233025e080c18d8201050609b40b1830d02b6059c08189fd037e1f3c09282290f520a2407082fb05e9007600c87f7010e037c00181c301d2157c05787e503ca0a0c00e811b0232042c08a87fb0fde1f9c2c586030fea05cc4b788430fda073c3ff89fd029609b40f582330cd21ff437684c4839f1b843328698803b02bc3f280190fee070c04380e903ca07ec17081f50406158406f8045008e00740d987ef094612843f3815b014200160338005006d06ce032815b01ea03c407784b3058a1fea032c4ad09521fec16280fb01dd007600c87f7010e02bc3f280e9038607940fa8047008a080c2b080df00ca00740ad8067018503be04f87e68187001c01b401d80ca007400c87f701d202bc3f281c3010e07940fa8047008a158400187870b2e1eec0038001006e0104029803e80cb007403240bd8b4a1ad434f88ff138501963fd80190fee02bc3f281c3010e079417082c5058e07d410180df008a011c07a8223000e059c438880300de015200ec0190fee070c04380e9015e1f940f2828303e607d4101856101be000c2c587f5008a011c0b9803b10861fb400e8065006e00a4033815b02ce0164061826c803b21e4074858b0fea00643fb81c3010e02bc0f2817910e221d400181730fe6156414180df003a16942d9886f10da21a4432886110ba216442a8851109a093c22a805904da09844fe854b0ffe0e141bd8a14803b1fdc04381e50506037c3fe8233003a09b2057c0e90ac2157c00c87f70386021c06f80030b261fec0f2820303fa0a0c07784b90232045c08687e70fde0dc422981b3015e16942d980c10fd208dc006826d017a13f407cc47908ae0f841fc83af07a902f63f487e702be02b4058840f017a050421440af8366000c07485930ff603bc08b87e708a60dc408687ef023212e400c87f70b1a1fd44b781c3010e0794141820903fa0c6c10185610abe037c3fe81b902be03e41ea838507320ffc1fc823304da09844fe87ff0a4a073c32184250846105c205840f0fda1fa405e80ae839f1ffc3f787e7039e074c23c845707c2166c2cc86d083a71ffc28183df08ae134424e86d1082e17943f682510a95073e3ff87ef0fce102c463847708ea118424483e10b361b5207cc7e706e21fbc25c83b501f21fa40e3c40b118e121c23b41b984821fba0d9c00301d2164c3fd80ef022e1f9c2298371021a1fbc08c84b900321fdc0e1808703ca0a0c104831b0b1a15842af80df080a055c04b83d50fd20ed407c85a50b6613ac37985870a8503e600c87f700061fd44b787fd046a09b4183830905820a3c11481b303720682077c0190fee070c04380e903ca07ec17082030b261fec06f82c501de12940e340ef81d216343fa85930ff600643fb81c3010e079417082c70566) (ReplayFast.packedGroup 6 0x13bc0978307063e0b440d287ff0b8605cc3f9418b93621fbc00188dd0ffa061414a810d025e1fdc20385ad0aba0064301837114020f2c18f856505a20ae434d418589de1fdc20380030aba17dc06e89b10fde23743fe812f0b4216ac2d6801901b21f9c06d810902e605ec0bc87f31086170c2e287ed0ffe0f840a5816302c205bc18c833b139e1fa4000844f041e223c198830904ba285a0b1c5a7000611540d580d30a8504863ff87fd05de1aba045c7e70fde022c20a40dd8fee289c2e587fe81b3180c4f2409b81362452069c45512b2137405c89fa80b304bc0dc40278fe2000c20481ab125d00960178910803b1fdc0e185730cb2058c3fe4019800600643fb801d0fe2009402c87fb004e1f9404280d3024212a41a987e701ba03644fe818504d9036600c87f70006009c3f280590ff6009404280d30242041c444896f0fea00743f884a90fce03741a987ff12e206640c2826c81a700643fb80270fca021402c87fb004a00743f8800301b227f40698283020e044c3f783ef04da08cc121818b0ffa1bcc32d86c481a7000c06c89fd004e1f9400c87f7010a00743f884551112076c0ea87f3108615642a6854f0fda0e1400d863b01a614dc35e818b0ffa09b4278826f11561fa206cc0190fee009c3f2808500b21fec0128003003a1fc422a87ff0dd2144429f88f1031603643fa866b033a0a0c08381130fde0fbc26d81ca833b000c3ff89710cd600743f885110dd200643fb80270fca021444481d70da6134435e88ff112e1ff206cc7ff003a1fc40018511004a1154374853f031600643fb80270fca021402c87fb01b225bc4448283020e044c3f784db033a0fbc0e5c1cb086106762bd8596820f0b840fa87e504721fea013c0590ff600643fb80d9004a000c00e87f108aa12ac20280df075616343ff85670fea27f414c82ad059e0d0417082e3111a246c28980270a82062c13640d980b21fec01280190fee22a42b589610fde03643f280850062044c0f140d9800600743f8802500b20a5c37988a90fde258422a84ab080a037c29b825f0ffe062c27882e313fa1fa406c826c80b30094001801d0fe2115400c87f7095a1bec02c85930ae2162c3f285670fea0214018896f03ce0cf40fa8283009a05cc0d688430fda034c05787ff13fa0cbc1368513031614fa057c0030fe615643f884ad08aa040430d83850a950166001801d0fe21bec256802508aa22a42b580590fca068c49b83e30a6d0166012856d0ca61ff41198659000600743f886fb00321fdc20280df09de1ffc22281af13fa0672012c01d0fe200643fb8003038602bc3f28085020e157c2b081e503ea0b840fd828300b21fec110821f13fa009408f81130fce1fbc1f7809704da08dc3f44025800600743f880af00321fdc3f28085038607940fa82e103f601643fd8221043e27f41418207040a011c16382ad05560a9c3fa83bb00e2001c000820f00820604106803f02fe060c036822d033e09b43e98025107908863f28121094212a402287ef0fce0374032421f803a1fc43ff851100061ba402c87fb00321fdc0e180af0fca02140f282e103ea1154478853f0442011c163821f0cda1fd41dd857f0932166426688fe8443000c00e87f10ffe1ba428884550a7e01643fd80190fee070c05787e5010a041c0f282830ac2157c08f81130fce1fbc1f78097134a13ac3f4859b0b321ff411a81cb0da1087e3ff85110ff61f9402382c7007a0acc24c84cd044a23fa02cc0190fee070c05787e5010a041c0f28283000600743f88455095a01642c587f502e61fcc42185590fda034c136826113fa152c3ff83850201041e00180af0fca00643fb8085038600743f881070ff60a1c1f784a103ca07d4170828304421fd410f82cf0cde28642c0859907760edc4d1890b0ad215cc3fe82290ffe27f4119826c84531fc422a86e912f5087e11087f5020e1fec05787e500321fdc04281c303ca07d417081bb023e0a0c19e801d0fe20a1c25083ef000611544b482c107d2268c10f83bb13fa08fc2c1826d0b32076c2c38337134a0bfc37987fc844300643fb81c3015e1f9404281070ff60794170801d0fe20a1c250800308aa088416782ad056624143ff88f10dd210044d582258b3616643694221820e1fec05787e500321fdc04281c303ca07d417081bb023e0a0c19e801d050e0fbc001896905820fa410f89fd04da0884001896f0fe2128422a888d066e144c17f87fd0b4a1bcc4d242218fe2128400184550dd214440b989ab11e21fcc1ef83850c3610f210fc3e90fce1fc4250800308aa1ffc3748511135623c429f859b0b320e4423786d10c72108a0ddc7fb03761f92083c0af0fca00643fb81c3000600743f88455095a1bec02c8095071e0c6c14181070ad225341f483ef04da27f413087ff0cca26ac28883df0861041e3fe801d0fe2016400186fb095a00643fb81c308aa195c32c87ef060e04ec09e83850732100429f85870a2214342cc87ff0fda15240698934815f00643fb81c3000600743f884550956101405787fb01be1ffc4fe820b042a16343fa896f14160ab419e82e10506223419b82cf0a26041c29c87ef0de60fbc3fe82ff04d9085610587fb034a06d417082cf12d2041c49841b5836a1fda105c7fb0fee000c105858d0fea282c170891e84171fec3fb81a5058e))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0xc9c00187e5010601ac2d4855d0386271c10181f5008e011406c803b006202fc0ad80d380ce00da00ec00300fe1f9400781c30106034c0b1809504060c6c0fa80fb0fde2534085819d0ae6196400e8047008a1fa43fe802f089e04bc0ad81610616034406d806f12ae1fb43f387ff0c3a180c5034163801e17ac19385a900061574069807f0fca003c0e18083138e07d407d80d9017e1fba069c07f0fca003c0e1808300d602540fa80fb0fde042c0698253008d03ee3f280830006195c2b48691074e180c02281150fcd034e03f87e5001e070c001808300d602540fa831b0216011c0228039007a00c401785690ae619643fe812f0616255c3ff86650a221a4c24a860303b901ae2f583270b521ff42f5800312de271c19e828302e605ec0bc87f3108626a4000854f0fda1ffc10787c102d9003e03f87e50106000c3fb85ab0b4216a43fe800f023201ac3f786570ad20e9c022816b014e034c4af87e901f61fd433385850d36170430183e10fce138422b80db013e104448c40fb92be1fa43f7865700061fdc2ae80d902b6057409c80fb01de104448c845707c20ff42fb85c502e61fca07dc0030c06062c34d40d981a21fb40b9884281a7000c3fb85a108aa248c20481ab0a86242c2e285c10fe605cc3fa406b80fe1f9400781190fee16a43fe85ad010604bc14a806b01a61fd433186670ffe16041dd804702d60c4416a816106160c9416840d38006157405f80d10fda05cc421406b801e1fdc2d485a10b4e16ac001855d00fe1f9400c8455124610240d5806b0f5e150c3fa894d0b821a141f0864709ba1f1c30a400f80061fdc03f87e50106003c3f786570ad21a4434b83a70c06199c3f387f5022a036c022816b033205740b38455081206ac0a18542801f000c3fb85a90b5a157403f800f00d602fc06887ed02e6210a05fc7e500061ff4097810b010600640ad816b063201141248031041e15a432c893f061623b411e87e902e6113c3f981790c96223c4da406b80fe000c3fb85a90b42169c2d58455124610240d5854300d61f9c06d80030fca1154204854300d61ff4097810b0032034c1f085c502e61fca035c00308aa1ff42ae80190caa08f430a84dd07c205cc035400f8fee16a43fe812f00fe1f9408580030b4216ac2d6808300321fd433182690cce16143ff86030d2e17a42de85c10fce195c3f983e101b6022c0b1815b127e05a40b7823d047602843f4844f0876285c007838104ba18b41e9841b0a3610b4221407f800626c43f780e700fe1be437086fb0c161bb43fb87ff0ffa070c04381b5025e080c3e4407f81ce26c43f784ef0006006406c8083021603ec0e1896f03e2080c18d807f0f2a05740ce81730fd21fcc421844f040a15643f6864b029626d203fc0d9010603ec0e184ef000625bc0f881fb040626c43f7810b01ce01fc202878d02e61fcc2ac81850c061f9c4e787e903c6000c06c80fb0106070c277896f03e2080c4d887ef0216039c03f878d02e61fcc2ac81850c061f9c0fd80a110861fb40f98199017e00740c78028830b000c22a89b10fde006432386910f1e007207dc9b10fde036408584ef0006020c07380190fee23742ae85ad0ffa04bc07d8795052a07440ad822f02d60b7c18c878b140200c4342856881f7000c3fb84ef080e15742fb80dd13621fbc46e87fd025e16b406c810b0106039c00c81850fce087c0ad816f067603bc4e787e9089e03ec50b8173039605ec0bc87f310861ffc00086230fda083c0b6c14b111e0cc207dc0e713621fbc3fe812f0216020c0ad831902da05ac277893f060e1a5c07d8665009e1ffc01c8179053d087e4d887ef0ffa04bc20385a10b56042c073816307c217140b987f2830b000c46e87fd0fee101c2d6855d13621fbc085808301ce0064229860306e219543488693047a159449f83d70f12124445e40e78006034406d87ed0fce105c1b888bc81b326c43f784ef0032000c0c281c312de021c0f882030636036408680e7071a0e5c1cc8405033a1fa410286470c061f9c04580db086e04c40ad42058c1a04120cec0d70256056a082c7fd025e0a5411e830681cf26c43f780d9021a061404381c309de000c4b781f103f60b84101819d0fce036c4e7809f01421fa422782050ffa194c2d285b30c1a0e240ad815d026203cc07386cb05a204140d287fe840b036c3f7810d010e04bc14a88ef02b60b440a985430f3e0ae426e849b0f5611720cec9b10fde13bc001801908a6180c1b8889f0796159434d866909220b440b9842b13fe1fcc20987fd0ab2232206cc185010e070c277800312de07c40fd820313621fbc06c87e701b604244e7807f0fd210140ce81e382ce04bc3fe85a50b660e220cec4050006115427781530a860fac26e81990aca0efc1e8839507060ebc0b983e10b3225420ccc0030d2e062e33281730ffe210c0f140d993621fbc00c800308a6180c06c8691073217cc2b98647003a08f43fe418593621fbc277800300321fdc46e855d0b5a16ac2d084070ffa17dc09780dd030a04340c587e70116036c0cc823d04761fa42278a170c8e19ec0ce850507160f341d983af03961ffc2ef81a50c42241c0f1c14b0fd9072e2e181730fe506763f380db13621fbc08687fd025e101c2d085ab0356058c1f084f3075e1eac24c419993621fbc3fe8295021a) (ReplayFast.packedGroup 6 0xe840c581e90333000c04a800f042a1ffc0b9819787320e143f9861b0a95062e3f283a112d20b143fd413192be1fa2075c00f0ff60434001806b0fee02543f28a0b03e60b8418d8203010e006416282c7042a25a44c487ff07420fa43fe85a501d604c40ce87e9089e257430d89d28263000c22a80ab072a272a075c7fd0b4a003c3fd8299021a1f9404a8003141a03a4055819d02b605743f4813101d608140d440ab8006115405540e981a21fb40b9884281571f9420285870a8622ec1d788f280d7003c3fd80030fca025400c855d0b56169c2d085a9080e1ff44c4806b12ce07a41df83d107260dc450683af0c8e1f9c1f0823d01b6115c30a82c509c20c7c16c8105015603ba035c7fd001e1fec3f280950032000c1d083a30fde043409782c5063e0b741858a01060e040c1138a0d0512049c45d83af07c2116c10c81790419003e04a800f00d602ce25b87e5094e19fc344894c812b16b40e187f680d7003c25b87e5095a1fc425987e701b6020c25387ef097601ac2b787f703ca080c0fa82e103f606cc022406b801e12b43f884b30fce036c25b87e50106129c3f784bb0032000c4a685730cb21a0c3fe812f02b6080c18c80950aba2802007c0e90fde003c2c9806b00061fc437d856f0fee070c2c587f5141607cc3f28085031e05cc00187f108aa1fdc3fa896f03861fcc42185590fda062c29b83eb09ce0fc43f485990a9a006c059418b83161fca0c7c173015d03a6074800f0abe164c03580030fe21bec2b787f70b161fd43f28085021e044c3f386030d32073c33481730ffe000c3f884550fee1fd44b781c300321fcc2ac864904ba07ac289853903170e144d385990a9903a6007855f0ade1fdc0e185930fca0214001858b0fea25bc505833d03ea01ac3f886fb01b2011c01d87fd000605cc0bc81ad108602bc00087ed0ffe083c44780c881b3000c3f884550b4a16cc2c3839a80d7000c007856f0fee070c2c587f5141607d410185930fca02142b0855f01d21a2c37086fb0dda19dc3ff87fd01b2045408587e70372061403587ec830b03440a5815e81b31ff43f287f5008e011401d803d030a036409b803681b303640ad81610a42036c24a84170fcd06163fa87e50006011c01e87fd025e03640b9884281d3000c007856f0fee070c2c587f5141607d410185930fca02142b080e90d1e046402380450076061400c800302e61fcc42180370ab21fb403380d102b6059c22a814b136a19220c2c58b0fea164c3f280030ade1fdc0e18a0b03ea021408c8047008a0b8401d8803007205e40d6887100aa0b42074c003001e15bc3fb81c30b161fd450581fb03ea0cf4101896f0b261f9404285610abe03a20b6c7ef09d6161c23c854308ae23fa078c0030fce114c3ff823d140e191c12e83950ab2253c20b862c81d3000c3f2801902e605ec3f988430ab21fb4078816d022a1f9c22986030d32073c32486690ffe0974074416d8fca011c022803d01a60362078c7ed01a2000c3f280190216011c022803d01b204bc09580f10ffa1fa4077860d089e180c32340d98fda0344001815b02ce054c0a587ff0cca073c24a8603013100be3f28047008a092401c802f00c203b2067c7e7029e052c3f68417077101fe390870c806b26c43f780e700061b8437d86ed0ffe1f2409787fc801f000c00787f108aa009c3fb81c300fe1f94042809503ea033c3fa86670b020eec023804d006a00c449987ee819f003c00187f108aa009c3fb81c300fe1f9404a82e103ea0cf418d838f0ffa021437d80cf01b21fbc32b8569074e011408f82c30fce180c34d866502c605a62ac89d282c71ffc3fe80030fe2115400c86490c8e097411e888d060e144c276853e81b31f940898295008e06b416840cf801e000c3f88455004e1fdc4b781c300fe1f9404a81fb03ea0cf418d8085071e1bec06c87ff019e1fbc32b84c10ad219a44d1803b02e605e442187ed02c6032619980c9066d058e3fe888f027b083c00040cf80061f9406c87ff0ffa1fc437d84550032033c08787e700d6180c4ff8329027a0c1c11e8a070c8e15440a3c25d0c59033e3ff87fd00061f9437d8455008e01141248039007a00c401780610ad2196406786930cd203b4187833701f7097450340ed85da0bac02b40cf8cae000c301867302e61f9c42187ed0132033c24a849701de141c076845c81b305cc057407f801e000c3f88455004e1fdc0e186fb09de037c20288e712de282c3ff853711ca1434289850f067a0fac3f683e10b4a16643fe801d06620cbc15a888f041e05ec000401d84ba096c4ee400f800601fc3f28083001e1be43fb81c3012a07d400e86810232259205fc3a70089007603f87e50006003c37c87f7038602540fa860b010600743fa86670d2a160432b83bb0fde042c023401d80fe1f94001800f0df21fdc0e1809503ea0c6c10186ed0ffa1b843ff860b0df6020c00c896f003a1fbc32b85690d2a0fa41d38669008a04543f3845300d61fb4068814b02be07ac09a825d04b61fa432687f30b6a16642a7406b800605cc421401d8ffa1f94041810b025e0924023804502c2018401c8031005e051c2b480570cb20bac185400f80fe1f94041800f0386007408c806b012a07d41708047008a00c42b486590cea0b4405f81970fe902fe3f281ad008d01ae3f281190bd6))) ((.seq (ReplayFast.packedGroup 6 0x1ac2b787f7010e02544b781ef03ea046402382e1058e06c42cb40a3882e106c05087e6803f028c035856f0ac2157c05e801f070a0e640ab859902e625420abc06b0ade157c2b0800f0ff6028c05e801f07f20ffc1e2858d0fee0254001896f03de0b8418d820307c2055c3f7845708f2132c24c82b30ce205cc0cb41578fee021c00787fb012a000c086819d04160b143f487ff052a081405887fc817b1fdc0438095000625bc0f781fb05c207d4101800f0ff604640b9820b058a0b1c3f98843035a1ffc2ac87ed009e186c068854b0a9e056c1bd859901ea056200fc0a300d615bc00787fb012a1fdc001896f03de07f42b0855f0e3a055c3f780bd022e1ca43f3837107aa0ed41d781c703be114c00f41df8fd2035c3f783df07b616943fe80590a0608ec0068475081e02b200fc7ef00d615842af801f0ffa16cc1f084e308ae11e200fc06b0ade02543fb800312de07bc0fe85610abe077c1f583e109961b0c00f41df80b21fbc23a840b081e1fa406b8220803f1dec03585610abe01643a083710fde1ce4051874b0b1a15bc3fb8087012a000c4b781ef03fa080c00c83eb07c216d422b84e109a2133c2ad84770e621fa43bb872d081e035c39081df082e107c3f6864712ee061411e85450ffe02b41ce861b003e0dfa0efc7370e8e1c643a9806b0ade003c3fd80950fee000c4b781ef05061d642b087170abe1dac3ad873f0ee61d5400c87650f021c9c24d82b30ce21db40b9874f0fe6210c4d4861b0e661b343b1864b0efa08f43ae8710817b055c051806b0ade1fdc043800f0ff60254001896f03de0a0c0fd82e1040615842af820b058e1ffc15980bd02b216942cc87fd02e626a205ec0bd000505663f7813108f211d422b83e10b661ff44af87e9081610443f380db013d04c61f583e109c6138409887fc82af028c035856f0fee021c00787fb012a000c4b781ef05c20c6c10185610abe04340ce820b058a0b1c3f487ff052a0acc10287fd0b4a16cc05883e1017b0ebc29181de81631a7c27286ca81471014001845500d615bc00787fb012a1fdc4b781ef05c2028c08c83c702e6082c16387f30ffe0acc482861b0a86126436a84cd0b361e5c05e86aa81471014001845500d615bc00787fb012a1fdc4b781ef03fa15842af80b101461fbc0f5811702ae05643f38371012e0f5421187e9043e103c27587fd044308ec4c541eb880a01ac2b7800f0ff602543fb800312de07bc1708561058e07ac1598905075e077a051c40500061154035856f001e1fec04a87f712de07bc1708561021a028c16383af0a1e0acc0efc3d503be1252058c40500061154035858d0ade003c3fd80950fee25bc0f7820903fa0b8418d85610abe283430283d5076a0ebc05187ef012e1fa406b81eb02ae087c275890b0ffa017c476823b001a0b041478309016208ac0d0421f8a86121423c41eb880a000c22a806b0ade003c3fd80950fee25bc0f782e104160b1c3ff82b3120a150c112890a81471fec08682c5058e0a5448287fd12f2150a035c00f012a000c03580a30fe2115401387f7010a079419e81a9050e05cc075c0030fe211543f988430ab21fb40758385080225442cc81c38b0e2692075c0030fe2115401387f7001e1fec29b853907d61444289858701d61ffa0d4c0030fe2115401387f7001e1fec06f84050ffe14dc29c83eb0a1a144c0d4858681bb119424c40a381ba003c3fd806b0232020c04a800303ba028c0d9c9b30fed028e001855d01460e142f4817312a1028e00c800f01ba0a1c0d981eb00d6020c00187fb023207744e380a30b521ff42d085ab00061fec041811902e6210c3f680d10386072a0f5c5a90ffa169c001855d08aa06ac20486470a8608f42738614836701ac0418003001e1fec08c80dd03ba271c0d941e385be0b540ad8047008a04dc01d8031006d07760fa82e1037506ce0d98003001e1fec03580830232037407480a30b521ff42d085ab050e07740e58397038507760d980a30b521ff42d085ab0006003c06e82870ff601ac08c808301d2072c0b582d512be056c0ae82c7123e1fa409c82b30ffe14940e1838d0bd20ff436986cf07c2135c31984388387000c2ae81c30bed072e3fd8119010606ec023804505be00ec018815b026e00da0e1c7fb000605ac16a815d058e247c15987ff114e1724292818907c2115c24c41b38b42000c00780dd050e11540d584091246150c48585c502e61fca051c5a90ffa16842d5800301ba003c3fd806b0232020c04a8295025e0b1416f831f05aa23b402287e901d200c40ad82c90812028a0a4c55902e61fca06ec003001e1fec0358119012a03743fb8a0b05c20b141638299035a26e206ec003001e1fec03581190106025400c855d0b5616842d484070ffa262416282df063e0d0417088ed13921fa42fb844f01ba06cc0e181d10c8e1924500823d026e0c3c0b981cb0fe6210c0bc87ff0c461fb448882ad02920cba0e8c7ef07421fec4c482c505b20b7c0018a0d01d20f5c0ad83af02720f8422b847d0822102c07741c38ffa0464041812f01d2056a0d9c407014605cc26e898f0fe501ae00787fb012a000c3f2806b0fe2037c22a84050ffe009c29b8539036a1fdc1f5850d0a26161c19e81a98fda03ae4468599003901ae00787fb00061f9404a806b0fee282c17080eb0fde) ((.seq (ReplayFast.packedGroup 6 0x3c3fd816f12820b840ac82c482df1ff401c87f1003e1fd400787fb012a19ac03c87f7010e079417082c502b3003c3fd801f000602543fa866b00f21fdc01c87f1010e079417081f5040625c414c8295051e1fbc25182a1020a158402c817702c2088c196800105760ada082c01f001e0c5c0dd40f9803e1fd400787e50b1a062a03cc7f50ade16fc50c406b81a206e40a58166808316044b4866f059500e6001801f0fea00bc00787fb0952025401c856f0abe15842c687f7010a079419e81f505c2081c0f98047008a0b1416383bb00e20a14337800704460004091857f041e01040c082bb0fda083401f817f056e243c00b825b0306014c03787e9033e00dc2ea818706621ff417986f309e206da01cc01f0fea00bc00784a90006114c04a8039050e00ec3fb808503ba079201dc7f50006168438184090356150c48583b70b82160a01cc00f0ff6007c3fa84a90006114c04a8371080a0c5c50983b30ffe16641eb8215034a0e841f485a90e0606ac01385c1058e1fbc3fe854307c20c7c14a88ed09ba1fa2017c7e50b1a1014450401f801e1fec04a8003003e00bc2b787f700d625bc19e803900761f9c08f81170fca1fc406f86f30ffe1ff41568173108605ec0bc87ed0192223c1078000807700e425a802f0ac2157c2b7801f001e1fec01d87f1023204343f287ef06e201e438385a50b661adc07c4079805e157c01d87f1007212d400787fb021a158400f80030c62046408b856f0fee021c04a806b03e601e406887e506e21fbc001817302921fcc0cb854b07aa006c0e38029001a1fa203cc0030fda05cc421403b807212d40018095001e1fec017856f00d60824170833d0fee158400f86e90de61ffc3fe82ad059e0a3c01d811900f21fb40bc8104827b1fa4066800d0159026e31b859702e615e44ee4079800605cc421403b8ffe000c4b787e50b1a0dc420283d5076a05cc42187ed01920ba417581a08073000c04a800f005e15bc03581f501361f943fb8085008a04f410187f102b21f9c06d815b00ce011c01d880300720b842b080790185056609e809b0fca000c04a800f005e15bc03581f50fee0214023803b100600e402282e1040615842af801f02de01e425187ee827b000c04a800f0ff600bc2b7806b05c2007c37487ff055a0b1a04dc003012a003c3fd802f0ade01ac0fd82e104061fdc2b0855f003e04f43f88087033205cc48f809b0fe61ffc3f785590c36152c2a784a506f616640ac41998fe2021c258816f80061fc43fd891f0ffe1b6c3fe805901d2056a09ec02f00060254007856f003e1ba410587fe820b000c3f886e90ffe01ac19e87f712de032400186e90ffe1bcc08287fc823b120c2134105911e083c0bd800081a70054488402f803e000c00787fb012a034c3f28287005e1fc438186e90de61fdc03587ff0ffa25bc042833d03ea0b840b982ad10860b3c3f68969051e03244d1803b02f203be174813d041900be04a8003001e1fec06987e50232020c0ee81b30b52007c37387ff0ffa0ab4150831f05aa01140188969005e1c0c0b987e50006210c3f680d1039500be3fe87e5010604bc017830a81a7007c00780950006034c3f880df0e0608543ff40d38006003c3fd809501a61fbc1d0896901de01ac17082c5033207a2077c0d30fde0e842b485730ffa003c4b484a5003e000c3fd80950aba16ac2d08703080e1b9c2f381e90ffe0b1415682df063e0b5447687e9089e03bc1e583d701060ed40e8804f0986036c0bd815b026e00da077c38302e62542069c01f0006003c3fd8095021a034c105806b0ffe0b8436d82c513121ff2069c00f0ff6043400f80030b521c0c37387fd0ffe04bc48f82df02c2052c3f681731085028e16f815a80d71fdc4b781ee803f003c04a801f00d61fc425584af09421f943f782870ade1fdc04281e503ea0b840238045007200ec40180798ff60b141638055056221c2035c01f00d61fbc25187e701b612943f280830006128400787fb023a025403c856f0ac206cc10181f502b6011c022803b01a501e600f806b0fde12943f280830006003c3fd811d012a07740d9855d00f20e142f4817312a101e600787fb003e0474001806b0fde12943f2808303ba128c3f380db08be12842ae85a9138e1ff42fb81e30fce036c3f2808300061fec16381bb05660ab40b580a70ffe057445385250b92062424980a3013101ae00787fb003e0474001806b00f203ac2b780e900d103ae143846b08da15a203cc01f00d6003c3fd811d000612c404d80eb0fd2113c03c40eb8fce000c06d87fb139e04ac0b782d902b6222c0438a1e81371f9c06d87fb012a15bc3fb80870136079203cc01f09621f9c06d806b001e1fec08e809500f21fdc04381e50137080c17081fb02b60b1407980ee80f3007c252800f12ce0e8c25887e70006036c03587fb023a025400c855d0b521ff44c4812f111623dc16f831f05ae056c082830b001601e432580eb0ffe03b404d891081d7186c0b987f280d7003c3fd811d012a12ac25084a90fca0a1c3f380830ade036c3fb81e503ea0b840fd80650089007e035855f003e15bc00787fb012a1fdc001896f03de0cf40d480d90ffa1f9417081870fde05cc07541b183861fc20abc00308aa003c3fd8095020a16cc3608543017b16942c3401f803e1f94001800f0ff6) (ReplayFast.packedGroup 6 0xc5c457859907a21ffc1ca8a0d07d208542c385a70b521c0c2e087fd0a86191c1f0823d09ba1852004c01f0fea003c3fd800308a6004c25a80230fde00cc08c87f1004e002404287f680671f942c68371074222d2004c00f0ff6007c3fa801300461fbc25a8003005e046401c80090ae61bcc06c4009803e1fd4017807f00621c5c00480670026010c00787fb00461fbc276804f0fda1ff40018453096a046404a80270fee07940f9804b008207e4170833d063600fc03582c105560a9c1db803700660044108806300ea266c187407586460c9403a80ec80ff0024027801f0fea000c2298013096a003c3fd80230fde00bc08c8095004e1fdc0f281f3009600e417081f5067a0c6c38a804d077601ae38d800f0ff6007c3fa801300461fbc27687430fda1ccc0018453096a00bc08c80410ffa1dd43bd877f00721c7c01387f70eb61d2408f87290e721cfc3a88773012a1d5400c87650f0200fc33782c10ede15fc2c087690b32076c2af85610eb2025c23c84750e621fa422b8459081e02dc21988ff0e6a1c843ae830f0e5a150419083250b0e120c3b087450b621c9c3a68712807f1fec00182cf060203240ed81d5003a1fcc19a85590a9a144c1c285408013013c399801f0fea000c2298013096a003c3fd80230fde00bc08c80410ffa1dd43bd8095004e1fdc0f281f300961dfc01c871f06361d6c3a4811f0e521ce439f87510ee61d5400c87650f021d0401f804300621c6438b806b0cde0b0415582a70ede1da4183830b047a0c8c1768321064a223c3af87590ec21d14107821704320004071817700121cd40c8823b0e9e1c943a6872f012201fa035c01f0fea00bc01f8013009e1fb40018453096a003c3fd8119012a009c3fb81e503fa0b8418d801f0fea00bc01887fd0006114c00984b5001e1fec01187ef0232010408f8095059e0a6404b87e900d61ff411d830880d71fbc17f813d081e023c10b8093111e05f4000403f8ffa007c3fa800308a6004c25a800f0ff6008c3f7802f0232010401c8095004e1fdc0f281f50636013401f82c105560c2c003888f041e000201fc01f0fea004c25a800f0ff6008c3f78039000600bc04a84530232009c3fb81e503ea013402787ed0ffa07cc02580410fee0794170833d0ff60b3c1478007007e01ac06081d901920cbc12c888f043605fa060c00701e901ae0a880f4807f001c3fb81e5067a075412d8175065e054401f404f801e1fec00f87f5012a004c25a800308a600bc08c80270fee07940f9811f00461fbc421850d082e0b9c3f4804f09da14fc2a083850722253c31b890f087d013e0018843001e1fec00f87f5002600bc08f84b5082e02542298119004e1fdc0f280230fde14340ba817705ce1fa43fe804105c20c6c02782c100020c2c107888e809f1ff400787fb003e1fd40098023012a05dc167817505320a3c000820f12d608341188308807f1fd41dd87f703aa079419e80ef007e0cdc10982570419012e00186e90a2219ac4b8853f134a139c2cd85990fd21b5c48789a08083000c3ff86e90a2219ac11289a4807316341b88405076603aa011c10d022600bc3f84013803e1fd400180390fe2012c3ff804f004616a42b987f71282080c0fa81f300b21fb442180410fde128c02a87e5008a00c406087e901ae22ac0ad8013026600da02ac58d135d010601185a90fee012c3ff800300721fc400f87f5009e003c3fd8941040601643f6884305c207d402087e5008a01ac02a82c481eb1fd41dd821c80ab0aac43887f101ea05840bb814d00aa200a035c01f0fea00e43f8804f001e1fec01185a90fee250417082c680b3034446d4041803e1fd400780230b52012c3ff80950b1a0852012c0d10fd9008e00f87f500721fc4027804b0ffe003c3fd80950ffa00943f784a302621fdc0f2820303ea0b8407c8159008a011c01883bb0082157c02c806b02c21fb40a7841700460a82020c01f0fea003c02087fa82b3007c3fa800f0ff616344c481a5059504c600f87f500721fc402780250fde128c3fe800f0ff615bc2d585a102b205bc0c18047008a0eec01885810b0625a433785c105960f8416f845712be04c43f4840b1231060e2d085ab0ade007c3fa80390fe2013c01287ef09461ff400787fb02d60b544af87e908160a843378a190b820f840988457123105be25183710766101c075c3a107ad013e01580830fca16344504025812a003c3fd80390fe2012c3ff87fd009e0094037c1e50fed0096007856f004a12c4075404f825e0a54101831b05c2058418583250595009600787fb0ffa0a5400f87f50ade0564027802502d60b7c02382cb07761462012c56f001e013c001801f0fea05643fe80390fe204bc3fd829500961ffc04a8161030a05343f68843030e0c7c16a817506160094022404f803e1fd42b781590b4216ac3fe80390fe204bc00787fb052a012c3ff809506e2284c1d98407034a0f5c2e082cb074200c41f082df063e0b5416b82dd009e040c005805d02c20c2c03780e58512116c07280ec82b31f9420388a0809700e43f8801f0fea000c335816f00f215cc2d285b30fee021c4a0820303ea05640c083e10a3a02c43f4819d0fde128c0988457093211e41dd83b300961f92058c6db0c1a02c20c0c7f50cd60edc2eb857e82b300e43f8801f0fea19ac03c87f7010e))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x1fa406a800d139e029c16c80b9008a23ac162403f8012007c01d840900061c0c22a8005007e16243fa80410a7214dc4c1850f0ace23cc35980370b3d010601f85890fea002400f803b005e1fec00184090e06157422a80050082235432d84eb0ace150c1d383a50a22143448280450b0e1ffc3f68339006e00740de4041807e16243fa8009003e00ec01787fb00061024381855d08aa001400c87ef00821ffc15689750086150c0a9850d0fda03440b3812b0fd21834325825d034d010e004801f0076001401787fb000616243fa82ad12ea050c27887e901ae059c0a5807d0fd9010601f85890fea002400f803b00061024381855d08aa001400c85110a8613d449b85670d76192c30d89d2807f002400f803b005e1fec002856b12c200c402282d5058900ee20480030e06157422a80050956164446e856b0c021e341cf897f113200dc3fa402f8b1e270200fc00300121c0c002801f0b1e164401784a109521fbc1f680230ace00c40948044805f007c2c487f50b1e16443fe80090812000c3818455000a00bc29c853711ca1444287802300731ffc48586ad006f16e40b987f2805f007c2c487f50b1e16443fe800308121c0c2ae8005005e17e4019c00312de00140838948805f007c2c787fb0b121fd401787ff055a0b1c004801f0b1e16443fd85890fea00bc3ff82ad006619c4002800312ea1ff420487030aba11541a082d5008a011c018803d0ace00dc2a181530a1a06f43f680d104b6059c3f98135026e16e43f483750b0d00de29680dc80671fec3fe80050fde0fb414a8567059600c40e9402f803e16243fa85910b1e1ff4001800908121c0c2ae8455000a14442a1802309d2136c01785ed000a0d4c0b989a8805f17e430b88de80470fb44c08566803f1ff4001800908121c0c2ae8455000a15ac30085f5052e00c40f084ad12960e7c3c684ef12fe16e40b987f28013102400187030aba00143f284ab0b2222a42b6856b0c0217d43f7839f03c20024329865d0ff6007c3ff81a505960b6417081f100461f9c4e780390fd21674278860d03821b1a011c7e50956000c381802f06e21fd4055817308e5007e00187030aba102430084550a22172451188f30a8500263f280050812000c381855d0b2218042b5839f0956115414b84ef001225fc009c5b902e61fca004c409000a1f942c888a90fde12ac00187030ffa04ec2b6829b052e15742fa860103c215ac1d180e70f8a0024005c7fd038207c4101831b03ee059c185800b029a255a007c7c50fca164425580030e061154301859506e21e8c1fa8692801316442b5839f00061c0c2ae84090c0212ac22a87ff0cca14442e48a23038a150c1f08603099a134424d86d50c3a0262002c0130fe200dc04180050ffa008c01b800f0ff600243f380130fe2045c041801f0fea00143fe80330ffe00ec020845f01b615bc2d585a10242010c0ad815d12be016409c814f029a1fa43f6803f009d010e01d80050082129400987f1006e020c00787fb00121f9c08b816b05be06ea01fc03f0fe1001601d80130fe200dc04180090fce036c00787fb022e007c3fa85a90ae61fdc02a8941040607d40fd80f703ba056c022804701421584002404180261fc401b80830ffa008c00787fb003e1fd400487e700261fc408b80db006e1ff4020808300661ffc01d856f0b561684021804b058a0b7c16c815b02ba257c02c809f0272053c0a687e90fda104448c8457009f0f841fe83b70b820de41fb404b931202fc4b440438b4216ac2b7800f0ff6007c3fa80090fce004c3f8811701b600dc3fe80410076020c0b580a705aa056c4af809f058e04e43f4866f0822160448c83b711a10106041812f0146061a01fc15d00b2053c26c87ec8077004c3f88037010600243f380db001e1fec08b87ef00761ff42d487f71282080c17081fb02b60b14079809e80771fbc00987f1006e020c00487e701b6003c3fd8117025e056c16f888a806f003c3fd80090fce004c3f88117003e1fd404a87e50b1a284c1d983170b3216043ff866f041616ac2d484070b821ff444e83e113121fbc4b3805d059a04bc1d182df063e0b5c16e81610616040c005814d01c9004e007800308aa004c01b802b010602143fb856f0e0606ac013853b095612840964037801e1fec00487e70026047c0018455003200dc3fe85a90b4a16cc37987f70b0e25040fa82e103f600ec25584a1008a1fbc4e780650c0a1fa406d84f10c1a14ec1cc86468077003c3fd80090fce004c08f80370ffa007c3fa85a90fee250417082c503f607d400186f30b6616942b98455007201540ee80450ac203f40b6403980061bcc22a87e70fde022c4e787e909e218344718388806f004c007803709561284143856f004500de009801f006e00e4011c00f0ff600243f3811f003e00cc3ff8095041601bc0ee81f505c2158402280471116030c00380228073000c22a856f007500de00780130ff600243f3811f00661ffc3f78187063e0b843f7800f0006115404a806f0ade1c0c2048027050e055c007801f000611543fa8009012a00642c681b50aba1c0c30286468067003c3fd801f0fea19ac03c87f7012a000c4b881e505c207d400487e7020a222c2b0858d008a011c0bb80c30047014c07a40138006115400f87f5001e025400c87e50b1a101450983b30956) (ReplayFast.packedGroup 6 0x3c3f2800900761fec08f87e702261fbc08c8005052e000c00587fd095e115402181f303fe00fc2b3807900e60e4420081b107be01542cf807d0aea17342bb81230fe61fb40488529011e025e08f87e702261fbc03b8093918e120c23e409181ba14fa03ec0050b2e0a5a039c7ff0fce0a5c00184550a6e14e447284bd09d2119428685130b0e01543f487ed0b3e03342cb85750b9a15dc03940798fce000c22a85110a7214fc1c8819709ce11c43f48429082e243c3f6403f80160014007803b052e165c00484af000a002c007803b052e1f943fd811f0232044c3f787fd0006010c0ff81f5134600fc3ff8455074a06c41ef80550b3e01e41c883ad03e61f9c1dd85750b9a048c3f987ed00fa14a403f808f921e1fa203fc11f0fce044c3f78077118e120c23d407d8a7e118c24c4079800611541d281b10fce14dc29c84bd08c6143428987e90fda03342cb80758fda0eec2ba85cd00e7125c3f988b700df096c06240558ffe18943fe403f800611541d281b10a2214e40cb859702e60eec2e7866b0afd00ee001800f0fca001400587f700121ff4257845500321bec01d82c30226047c08c87ef0fce010c454860306360cf42c587f5007e05a40e081628077000c37d800f0fca001400587f700121ff42578455003200ec021833d03ea07f402a838507220e6420083fb127215c42c585670fea0624018893712de063c02681b10ffe01ac34c86470c9219a411e825d065e0cdc28982ef0a7e167c27384ed08c611bc2f087e9093a251431080d50132003404e80ac80d71ffc2c587f50006180c33c81730fe6210c0d6854b0132097424a8513065d015600186fb0fca11540028019020214dc29c87ff03461434289850f0ae2162c0c485670fea0f9c4b7893709ce118c02a869912ee19a4032c25d065d015600186030cf2026424b403b80061bec00787e5000a002c3fb80090ffa12bc22a80190216055408a87ef0fce22a432b86030b161a640e787f50cd21ffc35e896f067a00e6197825d0c9225dc1ca840b1289003e001800500161fdc004804f03ce0c6c170800f0ff60a5c2c683ab0fea159c14c80390dd21ffc15682ce807312bc01c87fb000a0a5c1d58567053216343fa84050006115429c8905059d00e63fd8005052e0eac2b3829907da16343fa8405022e00e415682ce80731f9c3fe800308aa1ffc28889630fd2004e0e088ec801f002c3fb80050012000c02781e7063610143fe84af00321bec2c989b10ada1fbc32c800f0d0a043408880df01e206ba007c9b10fde00142c9856b080a002400787ff080a1ff400484af00061bec4d887ef027600142c9856d0cb213bc00587f7009e079c18d81c100760c2a007c0030df612bc22a86650202158c0848a0280171ff400484af0006115400287030812002c3fd82970b2216243f287f5022604643f7892f0a6e2394288850f0071002e00480050b1e002c45487ef0812000c38184af08aa1f940d1810b0a6d002e002858f11521fbc20480030e0615742fa856b00120e7c277800f0f1a002a007c409001212bc0018703000a163c2ae860108aa004c4bf400b801e0732004c003000a00243fb800b0de601543f280630ff6019425084a90fde041c0f380670532159c0188937008a0f9c094406580121fdc00580550fca018c3fd8003000a019432d8567074e01140fa81e712de1fd42ec806f05aa014427586f308aa0b1418286c50c1a1fa4006806b0a2214343ff87ed03aa03343f980290ab2006c2a6406b8a860e642a1853f070a035c4a8819b0051019600580550fca002403180050fee01940358107111101c63f687ff0fce0e542ac84230fe6104c12d860d0c5a193a035c00b000a159c32e80550012018c3fb8067800625bc3fa87fb0fca0b1416a807280cb1fbc00580550fca002400186f3000a1fdc22a8031126e01141f283d907b60f8c1f3816b019607d4461854303ce054c288850d0ffe1fb402081db03aa034400e87f302ce15642a6812b00361fa4063860d0d8e10e43d386a880c7001432982010ad901761d0865b0acd015600487f7000a013c0f382e100160494029c00500961fec4b082c4809f000c4b787f50b1a0382025c5930ca615b200bc0170fe5007e3f383950ab225143f9840b121e1fa2005c0090016007c3fe8005020e010e35e87f680831af43fb40258fee0014083807103cd007e0058003003e1ff40048455000a12b437d8201115215ac0d189390fde00c41f1813b008a14dc2a1816b02a61434012816680170024002800b024a0a5a005c00900161ff43fb859309de1af418d80050ada26c43f7829b080a12ac00186fb0276037c0d787ff032a00ec185400b8956039c005401f801200143f2801f024a0a5a01fc16902e6273200fc0030fca12ac4d887ef0ffa00243fb859309de1af4002856d0536101437d813b0636007c06f81af0ffe0654185803b82f605e4000820f111d007e00187e513621fbc3fe80090fee164c002856d053615ac1d184c90017000c37d840509561ff44d887ef027600243fb859309de1af4002856d053615ac1d1831b12de007c00587fe803f26c43f787fd000a164c2b6829b09de000c37d840508aa00640b981af0fe608f42ac861b0c9500260018455003215743818009003e00bc3fd803b007e128425487ef0fce1814323860d0c1e))) ((.seq (ReplayFast.packedGroup 6 0x80408a87e70c06114c2c587f50ae2159c018896f03ce07d4026803d02161fbc19e80190d32073c33487ff019e00e201bc0030fca00043f88005115215ac49c87ef00620f8c0858015129625bc3fa86670bb2286200fc00500021fc400e87fb0ffa006400184b70b2626c427780e70ada224c3f7896f0cb204bc00787e70c061a4c33287ff0f9203c40e0893a801f1fc43f7812f0212056c10181c103e10006002801900061154000802b001e1bcc00f803b0fca020c04287f70aba00dc01fc4a9093e14ec00386050ace1aec3234037800a000c000800f003e00ec3f28085130e1fdc2c487f500561bcc2ae85f901061154461853909ea00dc4a1403b800a0004007801f0ff600ac00184ab0046021c461803f010a00ea01fc03f00061154000802b001e1bcc2558023010e14e446184f50b0e143c28980df0ffe013c002801f0ff60064021858d07561fd42b382ad0cba1aec35982cb0b3e0d042f0832f0ab20974325404380061154000802b001e1bcc2558023010e14e446184f50b0e017c28687ed09d61fbc28980df0ffe13dc027808100f6001400f87fb0ada15ac4b081a500a61afc35983a306820b6c16e833302060a24093891300ae0be417b403f80061154000802b001e1bcc2558023010e14e446184f50b0e00142ae85910c0216dc01b87f48047000c3fb859111b9007e00186f30056115425686530096002429b80070acd003e0008003000a003c00f86fb0e061ba414b87f70ffe02143f2858d0756013c3fa8567055a0a6416787f70ffa0b840e081ee803f0004015800308aa001400e801f095a12ac250849f0fca008c29d401f800a000400e802b0006115429c88e50a6e143c00f87e5010a1fdc00a889b0aba008c3fa85f9006e242a00fc00308aa00040158005003a14e429b800f003e0a5c2c8858d07561fdc3fa8567120a0fb414c84e709da1fa416787fd063e010a00fc00308aa00040158005003a14e428887ff11ca0154289800f0ffa00542c984ef0ada15ac32c8685073e161c2cf80370382282c18d833d035e03ec446401d8106021c00487e50fee164414b400f800200ac00180050ff61bec00a8085001d005600187f70aba163c2fa400f80061154000802b0ff61bec2568005001214e408088e500aa1ffc3fe87e50b2626c4277856d0ad6224c3f78659073e01ec040813b0b0e167c0e0803714160c6c4ab830a8013000c04180870fca164c4494001800611540028009095e0004379800f002a007c28385110a1a144c3f6803f0226047c08c87ef0fce064c454865b09d6159c29b83a100620e141c8839911fe01fc3f480cd00b6165c00180050fee1fb43ff804903ce0cf40fa81ff009a01d400e859f0d460cc202dc48308ce10a2024c5d1141100fe00186f3095e11543f28405007614dc086805d0fdd00ee3f284050006115425786f3003e13ac27887ef082604443f383710852122c47d889e803f007c20287e5022604643f784eb0a7d007e29c8543021a012200ac00f000600043798009095e115400280190ca600bc025856d0ace1fdc3f2858b0d1e001c08c87f5118614fc4b783990a22144c0f386190ffe0cf412e888c801f000c00086f3001212bc22a80050ff6194c017804b0ada159c3fb87e50b1600c43fa896f03ce0cf40fa804d007a001c00785110a1a144c0088115118605241c2806b001500463f687fb005e1fdc00286530ada000c2c587f512de079c0f9833d00321f9c301800b003e01c2007c001000a1fec02586530ace001c01787f70ada000c2c587f512de079c19e87e50de6002425784550a8614fc1cc815500160454501400b8ff600bc3fb8003000a194c2b6858b0fea25bc00c8699039e19a43ff80650c31001e3f284eb09ea24da000c009095e000c22a80050ffa002c3fb800f0fca00ec3fd8113023e1fbc3f3803f0dd21ffc020831b05c207cc0038567053201b40088385071a0e4429780150fd2016c212841700021fb202dc0030c6e01f403c4015823e1f9c08987ef023212bc001845500ee0b9c02d847c8023000c0028009095e002c3fb800f0fca00ec3fd81130fde00fc3fe86e90ffe010418d80070ace0a6403681f3023211542a085070a1a1fb403987e9000303343fe81c1008608ec455813f061e005400880ed00c2000203ec0cd0ff61ff416782ab0382010c11d88ab027e034c18740738fda047c3f381130fde000c03b809708fa0e2c24180a90c7a109a036c7fd09ce13b43f4804383822842003c003000a002c3fe8009007e01040f981f5001e1f9401d87fb023e1f9c08987ef052e12bc22a83ad1346010c1c2838d07220e64299852f0b2e0eec03987e9000e10944a2841708ce1fb424c8575121e2542003c0030c6e026c00380f500da22ac066807984ce1fb2039c11f0fce044c3f78119095e000c22a807705ce11ec02dc945082e115c31e80a90fd9010e004800f0fca00ec3fd81130fde000c002800b0ffa00fc374804103ea268c1d283ad03e6046408f8297095e010c1dd805b0a0e1434295858700aa1fb42cf85cd0fe601cc48787e880e714343f6811f0fce044c3f78119000612bc22a807700fe243c23d838b123a047202dc0030dd21f9c22a854109b6139c23180550fd2126424e8575082e167c3f6890b019a016c1fb801b1155010e007803b000a002c2cb8296807f) ((.seq (ReplayFast.packedGroup 6 0x7cc0fe8047007a004c25684b3094e1a343f387ef01b60054224844f0fda1fa4095800d011222ac0b280bb016900560018a1d1395004e3fd8665000200243fb83610ffa194c008858b0fea000c37e86990c0605cc3f988430c3602642a784950bb622c2008c00100061fec37e80050fca1a5c253894c801f000c2ae80050fca17d4201893880131fec2c78663000605cc01d40058002000c00487f7001e0d341b480050ffd003e00487f70002000c3fd84b70dfa003c3ff8355068e1fc43fe8455080a012c46184f5017a14e2007c00100061fec37e8593096e00243fb86650d2e194c3fe83610009002600080030e0a16440048a210fe2115425580df004e1ffc1a688928013101c2c887fb096e002c00487fe801700bc3fe800100061c141a4834713a20052004c7fb0b2213bc00181730075001606f87f08003003c3ff800b0fca00243fd80110fee000c00280010fe204640418107003a222406881d5136d003e001800f0db6002c3f280090ff600443fb8003000a003c00087f10232020c083801d11121af406b80670fd20a6430683dc8023004c3fa85890021004e00487fb00021fc400587e50232020c001800500261fdc4b7810703cd004e00180090ff600043f8800b0fca0464041800500261ffc156897500b21fb40b988428027000c0b9803a802300243fd80010fe2002c3f28119010600142b589610062011416a82c4801700243fd80010fe200443f7810d00150046007800500b9002e0078023000a00043f88087001604940078023009e00243fd800500021fc4043800b03ce0b844b082c48017003c011804f00121fec001800500021fc404380190aba1bc42c88407115215ac4b086010fde0e7c086800b0fea0c5c2db85c10ffe0f840d282cb05be0d04170819d03e21fa4227860d09ca070432586c704ba1a9419b400b80021fc400487fb000a164445487ef021a000c00789610046021c00587ff034a0b2c16f80590fda05cc421400b800605cc01d4009801e00043f880050006194c01786ed009615b42b387f700121f94031858b0062046c08c810b022a1fd43f787e712de114c30181e7039e0cf40fa87ff009a00f406780110016105c1ca88bc801f001401987f7003e003c01280010fe2004c3f2811901061ff408386bc8067007c002800f004a0a5c00087f100261f9408c808300061b9c2c487ff0fea0ab44ba80590fda05cc42140258d021a2c2b64013801e007c3fe80010fe200140018035052e16442c683ab0fee1c1c3fa8567010e18c435e83ed053200e418d8283094a045c3f3845306e2010c4a286410c7a004c0b987e90fe626a42a585db0ba60e0421b843b09f20f8200ec069037d003e00f80050ffa00043f8801d001e1f9408c8037052e010402380330fea16241dd80248067007c00087f1001e1f9408c8005003a1ff401b8033000a1ff400087f1003a003c00f87e5023200dc14b87f70b121fd400180490ffe0ab44ba80590fda05cc4214049803e00043f8800f0fca0464002801d0ffa00dc14b80030fee16243fa81730075010600f80050ffa00043f8801d001e1f9408c8037052e000c0fa82d50082070435e81f10b1225bc3fa40418fee16243fa80030082247c3ff40418fee05cc01dc7f30b8625b201bc005006e163c100400f800a00043f8801d003e1ff4001800f052e16442c683ab0fee1fd42b383ed05321af4252820306360b8401c8117021a1f9c22983710086251416782ad0ffe010408c803a80871ff420580130fd101063f387f10a4a147c3f680d102be04d409c87e90816024a01dc01f000a003c14b858d0fea00043f8801d0ffa16443fb80030d7a0b841d5856705320b3c1598039022e1f9c1b88453021a0fb4252803b0082107c23e848707aa05cc0cb4041893611a4214403b803e001400782970b1a1fd400087f1003a1ff42c887f700061af417083ab0ace0a6416782a905660ac401c81170fce0dc4229831b04060fb4252813908e211942148499082e0ebc3f680d102be051401d80130fd100ee3fe84f909c207041f0830b060e017c353822f05f900e600282970b220492007c00500021fc400e801f0ffa000c25b8593136213bc073856d0ad6224c3f7896f0cb21a141d1810d025e003c0ad87e702e2114c1b880ff011a251200fc7fd00021fc400280030ff6007c30580b30df21b843fb87ff010e00d43f280390b1615c433b820100821fd42b3810b022a080c0fa80310fde1f9c0268453007a00ec02180490906105c48c87ed0816061409a87e88093125c233842680871fc409c8463030a050424b403b800a1fec3fe8003003e1be437087ff006a00e42b885670c1600043f8858b0fea1f943fb8087006201040fa804d007a080408a80b302161fbc3f38453019e1d1438d871512de1d64394873903fe080c33b876f0ed61d4c38f87750efe1d6c39f87710ef61d2c3ab80190eca1e0424c849508ae11642318467116e105c39a87430e46251439287330fda0e2c0c280d1026a1cbc3f480a9047a18d4308875d0ec61d34386806f0e9d00e63f280050fee00043f88087115215ac3f78031021601140fa8040806b000c37c87f700021fc404380b30c1600d41018040803f1fec3fe80010fe2001400e801f0fca00dc2c782010236000c3fd801f0fca00043f88005003a1ff401b858f0fee) (ReplayFast.packedGroup 6 0x2c0008009001a1fdc1b487f1001e12a43f384a10fde12bc1a687ff0a22000c22a83590ffa0dac1b180050fca0214003853b002a0e644e780a51395001e00580030012000400687f706b21ff400883690fe2003c25487e709421fbc2578455069a1ffc1b58363000a1f94042800709e2159c3f486bb01aa273c37a864f014a156430e801280170024000800d0fee0da43f8800f0952002c30240158012000400687f7069a1ffc1b487f10a220dac00184550a760e3400784a10952022c1ac87fd0fd2183421b40139156005c3f640118002002400687f706d21fc400784a90fce12843f784af069a1ffc288800308aa0d643fe836b06c600143f2808500221fa4009853b073200544e580a5139d00560008009001a1fdc1b5801306b21ff42b9834d0ffe16941b487f10a22000c22a853b11fe1a7c365819700221fa404a800f09521f9c25087ef095e00143f280850c66273c36881fb03ae07b2009c0110fd200343fb800900020d643fe800506d21fc400784a10b4a025425487e70fde12bc001834d0ffe1f9404288f3030225bc0f681fb139d00460048001001a1fdc1ac87fd0b4a15cc1a687ff06d21fc4288800308aa0dac05884f111fe14ea007c009000200343fb834d0ffe0da43f88511000611541ac87fd06d6001400585390a7e0fec27588f3025a225c2cb400d80160024002800100061574382800d0ffe0d3c1a1834b0fe21ff422a84090b5200fc0048001001a1ffc1a683430ffa16a4001855d0e0a0d3c3f884090bf211541a580050fca260c29c88c10ace143428786bb11e6192c2dc8146801b000400187050016001401d800d0fe2115428884090a7623c423f812d0b1205cc3fa400d800600ec000870500120da41ad87fd0b52003c2c481730fe9002e00480050fca000400186fd00161fdc1a6836906b21ffc3f887fd08aa12b428886530059002e00080030dfa0024017858f0ffa0d641ad8343001e1fc43ff85ab0b42115425689268013000c00280010ff61bf400487ff001a1fc422a84ad00161fdc1a387fd0ca603642b685670b16001c3fa853f0a6e1b241c283990802134c0b9895080171fec00687f1095a00243ff858f0812002a006c0090ffe1fec000835506921fdc01787fc8013000400187fb0dfa00143f280090fe2115425685110a7e00343fe86530041003600187fb00021bf400487f1095a004430187e708aa040420487f7005602bc00287e5039200340b9810f0fea24843f740118cca1a4c2b881ce801b19940b987f50b161fd43fb80050fca283c50c83bb0bb21faa004c7fb0cca000400186fd000a1f9400487f706c21ff4329800d097604545018698801b00243fb80030ff6199400083610ffa194c008858b0fea25bc00287e5010600342b38031008a01440fa81ed000a1f94041800302e603a40b487f3031a186c014801b0a9500363fd8665000200243fb83610ffa194c008858b0fea0db400287e50106000c37e80950b4a16cc0d9820303ea))))))))))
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
def cut : Nat := 0x10000100001000010000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800008000020000200000800008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000080008082000000100011405500040000000000000000000000000010000000000000000000004045800240558008000040806045800000118011122a40040000408060518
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
private def unitRule10 : DonorSeed.Rule := (.up 65 [67, 97, 1])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood10 : DonorSeed.Rule.good C6Projection.root unitRule10 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune10 : C6Projection.prune unitRule10.val 0x8000000000000000800000000000000000000000000000008 = 2^135 := by decide +kernel
private def unitRule11 : DonorSeed.Rule := (.up 65 [69, 97, 1])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood11 : DonorSeed.Rule.good C6Projection.root unitRule11 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune11 : C6Projection.prune unitRule11.val 0x8000000000000000800000000000000000000000000000008 = 2^139 := by decide +kernel
private def unitRule12 : DonorSeed.Rule := (.up 65 [73, 97, 1])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood12 : DonorSeed.Rule.good C6Projection.root unitRule12 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune12 : C6Projection.prune unitRule12.val 0x8000000000000000800000000000000000000000000000008 = 2^147 := by decide +kernel
private def unitRule13 : DonorSeed.Rule := (.up 65 [81, 97, 1])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood13 : DonorSeed.Rule.good C6Projection.root unitRule13 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune13 : C6Projection.prune unitRule13.val 0x8000000000000000800000000000000000000000000000008 = 2^163 := by decide +kernel
private def unitRule14 : DonorSeed.Rule := (.up 97 [98, 113, 65])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood14 : DonorSeed.Rule.good C6Projection.root unitRule14 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune14 : C6Projection.prune unitRule14.val 0x800000008000000000000000800000000000000000000000000000000 = 2^197 := by decide +kernel
private def unitRule15 : DonorSeed.Rule := (.up 97 [99, 113, 65])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood15 : DonorSeed.Rule.good C6Projection.root unitRule15 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune15 : C6Projection.prune unitRule15.val 0x800000008000000000000000800000000000000000000000000000000 = 2^199 := by decide +kernel
private def unitRule16 : DonorSeed.Rule := (.up 97 [101, 113, 65])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood16 : DonorSeed.Rule.good C6Projection.root unitRule16 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune16 : C6Projection.prune unitRule16.val 0x800000008000000000000000800000000000000000000000000000000 = 2^203 := by decide +kernel
private def unitRule17 : DonorSeed.Rule := (.up 97 [105, 113, 65])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood17 : DonorSeed.Rule.good C6Projection.root unitRule17 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune17 : C6Projection.prune unitRule17.val 0x800000008000000000000000800000000000000000000000000000000 = 2^211 := by decide +kernel
private def unitRule18 : DonorSeed.Rule := (.up 113 [114, 97, 49])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood18 : DonorSeed.Rule.good C6Projection.root unitRule18 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune18 : C6Projection.prune unitRule18.val 0x800000008000000000000000000000008000000000000000000000000 = 2^229 := by decide +kernel
private def unitRule19 : DonorSeed.Rule := (.up 113 [115, 97, 49])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood19 : DonorSeed.Rule.good C6Projection.root unitRule19 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune19 : C6Projection.prune unitRule19.val 0x800000008000000000000000000000008000000000000000000000000 = 2^231 := by decide +kernel
private def unitRule20 : DonorSeed.Rule := (.up 113 [117, 97, 49])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood20 : DonorSeed.Rule.good C6Projection.root unitRule20 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune20 : C6Projection.prune unitRule20.val 0x800000008000000000000000000000008000000000000000000000000 = 2^235 := by decide +kernel
private def unitRule21 : DonorSeed.Rule := (.up 113 [121, 97, 49])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood21 : DonorSeed.Rule.good C6Projection.root unitRule21 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune21 : C6Projection.prune unitRule21.val 0x800000008000000000000000000000008000000000000000000000000 = 2^243 := by decide +kernel
private def unitRule22 : DonorSeed.Rule := (.dbl 26 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood22 : DonorSeed.Rule.good C6Projection.root unitRule22 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune22 : C6Projection.prune unitRule22.val 0x40000000000000 = 2^439 := by decide +kernel
private def unitRule23 : DonorSeed.Rule := (.dbl 33 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood23 : DonorSeed.Rule.good C6Projection.root unitRule23 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune23 : C6Projection.prune unitRule23.val 0x10000000000000000000000000000000000000000000000000 = 2^453 := by decide +kernel
private def unitRule24 : DonorSeed.Rule := (.dbl 34 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood24 : DonorSeed.Rule.good C6Projection.root unitRule24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune24 : C6Projection.prune unitRule24.val 0x40000000000000000000000000000000000000000000000000 = 2^455 := by decide +kernel
private def unitRule25 : DonorSeed.Rule := (.dbl 35 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood25 : DonorSeed.Rule.good C6Projection.root unitRule25 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune25 : C6Projection.prune unitRule25.val 0x100000000000000000000000000000000000000000000000000 = 2^457 := by decide +kernel
private def unitRule26 : DonorSeed.Rule := (.dbl 36 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood26 : DonorSeed.Rule.good C6Projection.root unitRule26 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune26 : C6Projection.prune unitRule26.val 0x400000000000000000000000000000000000000000000000000 = 2^459 := by decide +kernel
private def unitRule27 : DonorSeed.Rule := (.dbl 40 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood27 : DonorSeed.Rule.good C6Projection.root unitRule27 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune27 : C6Projection.prune unitRule27.val 0x40000000000000000000000000000000000000000000000000000 = 2^467 := by decide +kernel
private def unitRule28 : DonorSeed.Rule := (.dbl 43 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood28 : DonorSeed.Rule.good C6Projection.root unitRule28 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune28 : C6Projection.prune unitRule28.val 0x10000000000000000000000 = 2^473 := by decide +kernel
private def unitRule29 : DonorSeed.Rule := (.dbl 51 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood29 : DonorSeed.Rule.good C6Projection.root unitRule29 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune29 : C6Projection.prune unitRule29.val 0x100000000000000000000000000 = 2^489 := by decide +kernel
private def unitRule30 : DonorSeed.Rule := (.pair 4 0 32 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood30 : DonorSeed.Rule.good C6Projection.root unitRule30 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune30 : C6Projection.prune unitRule30.val 0x8000000000000000000000000000000000000000000000000 = 2^11 := by decide +kernel
private def unitRule31 : DonorSeed.Rule := (.pair 8 0 32 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood31 : DonorSeed.Rule.good C6Projection.root unitRule31 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune31 : C6Projection.prune unitRule31.val 0x8000000000000000000000000000000000000000000000000 = 2^19 := by decide +kernel
private def unitRule32 : DonorSeed.Rule := (.pair 16 0 32 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood32 : DonorSeed.Rule.good C6Projection.root unitRule32 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune32 : C6Projection.prune unitRule32.val 0x8000000000000000000000000000000000000000000000000 = 2^35 := by decide +kernel
private def unitRule33 : DonorSeed.Rule := (.pair 26 0 32 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood33 : DonorSeed.Rule.good C6Projection.root unitRule33 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune33 : C6Projection.prune unitRule33.val 0x8000000000000000000000000000000000040000000000000 = 2^182 := by decide +kernel
private def unitRule34 : DonorSeed.Rule := (.pair 32 1 35 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood34 : DonorSeed.Rule.good C6Projection.root unitRule34 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune34 : C6Projection.prune unitRule34.val 0x108000000000000000000000000000000000000000000000000 = 2^72 := by decide +kernel
private def unitRule35 : DonorSeed.Rule := (.hole 4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood35 : DonorSeed.Rule.good C6Projection.root unitRule35 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune35 : C6Projection.prune unitRule35.val 0x40000000000000000000000000000000400 = 2^522 := by decide +kernel
private def unitRule36 : DonorSeed.Rule := (.hole 8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood36 : DonorSeed.Rule.good C6Projection.root unitRule36 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune36 : C6Projection.prune unitRule36.val 0x4000000000000000000000000000000040000 = 2^530 := by decide +kernel
private def unitRule37 : DonorSeed.Rule := (.hole 16)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood37 : DonorSeed.Rule.good C6Projection.root unitRule37 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune37 : C6Projection.prune unitRule37.val 0x40000000000000000000000000000000400000000 = 2^546 := by decide +kernel
private def unitRule38 : DonorSeed.Rule := (.capc true)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood38 : DonorSeed.Rule.good C6Projection.root unitRule38 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune38 : C6Projection.prune unitRule38.val 0x0 = 2^1961 := by decide +kernel
private def unitRule39 : DonorSeed.Rule := (.up 40 [38, 36, 8])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood39 : DonorSeed.Rule.good C6Projection.root unitRule39 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune39 : C6Projection.prune unitRule39.val 0x22000000000000020000 = 2^81 := by decide +kernel
private def unitRule40 : DonorSeed.Rule := (.stayc true 31 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood40 : DonorSeed.Rule.good C6Projection.root unitRule40 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune40 : C6Projection.prune unitRule40.val 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1941 := by decide +kernel
private def unitRule41 : DonorSeed.Rule := (.low 36 [34, 40, 44, 52, 4, 100])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood41 : DonorSeed.Rule.good C6Projection.root unitRule41 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune41 : C6Projection.prune unitRule41.val 0x10000000000000000000000000000000100000000000000000000000100010102000000000000000100 = 2^68 := by decide +kernel
private def unitRule42 : DonorSeed.Rule := (.low 36 [35, 40, 44, 52, 4, 100])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood42 : DonorSeed.Rule.good C6Projection.root unitRule42 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune42 : C6Projection.prune unitRule42.val 0x10000000000000000000000000000000100000000000000000000000100010102000000000000000100 = 2^70 := by decide +kernel
private def unitRule43 : DonorSeed.Rule := (.stayc true 30 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood43 : DonorSeed.Rule.good C6Projection.root unitRule43 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune43 : C6Projection.prune unitRule43.val 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1921 := by decide +kernel
private def unitRule44 : DonorSeed.Rule := (.up 34 [36, 38, 42])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood44 : DonorSeed.Rule.good C6Projection.root unitRule44 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune44 : C6Projection.prune unitRule44.val 0x22200000000000000000 = 2^85 := by decide +kernel
private def unitRule45 : DonorSeed.Rule := (.up 34 [36, 38, 50])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood45 : DonorSeed.Rule.good C6Projection.root unitRule45 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune45 : C6Projection.prune unitRule45.val 0x22200000000000000000 = 2^101 := by decide +kernel
private def unitRule46 : DonorSeed.Rule := (.up 34 [36, 38, 2])
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood46 : DonorSeed.Rule.good C6Projection.root unitRule46 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune46 : C6Projection.prune unitRule46.val 0x22200000000000000000 = 2^5 := by decide +kernel
private def unitRule47 : DonorSeed.Rule := (.dbl 41 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood47 : DonorSeed.Rule.good C6Projection.root unitRule47 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune47 : C6Projection.prune unitRule47.val 0x1000000000000000000000 = 2^469 := by decide +kernel
private def unitRule48 : DonorSeed.Rule := (.pair 32 1 41 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood48 : DonorSeed.Rule.good C6Projection.root unitRule48 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune48 : C6Projection.prune unitRule48.val 0x8000000000000000000000000001000000000000000000000 = 2^212 := by decide +kernel
private def unitRule49 : DonorSeed.Rule := (.hole 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood49 : DonorSeed.Rule.good C6Projection.root unitRule49 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune49 : C6Projection.prune unitRule49.val 0x1000000000000000000000000000000010 = 2^516 := by decide +kernel
private def unitRule50 : DonorSeed.Rule := (.firstc true 0 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood50 : DonorSeed.Rule.good C6Projection.root unitRule50 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune50 : C6Projection.prune unitRule50.val 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1322 := by decide +kernel
private def unitRule51 : DonorSeed.Rule := (.stayc true 1 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood51 : DonorSeed.Rule.good C6Projection.root unitRule51 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune51 : C6Projection.prune unitRule51.val 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1342 := by decide +kernel
private def unitRule52 : DonorSeed.Rule := (.incc true 2 2 4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood52 : DonorSeed.Rule.good C6Projection.root unitRule52 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune52 : C6Projection.prune unitRule52.val 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1364 := by decide +kernel
private def unitRule53 : DonorSeed.Rule := (.stayc true 3 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood53 : DonorSeed.Rule.good C6Projection.root unitRule53 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune53 : C6Projection.prune unitRule53.val 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1384 := by decide +kernel
private def unitRule54 : DonorSeed.Rule := (.incc true 4 3 8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood54 : DonorSeed.Rule.good C6Projection.root unitRule54 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune54 : C6Projection.prune unitRule54.val 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1406 := by decide +kernel
private def unitRule55 : DonorSeed.Rule := (.stayc true 5 3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood55 : DonorSeed.Rule.good C6Projection.root unitRule55 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune55 : C6Projection.prune unitRule55.val 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1426 := by decide +kernel
private def unitRule56 : DonorSeed.Rule := (.hole 49)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood56 : DonorSeed.Rule.good C6Projection.root unitRule56 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune56 : C6Projection.prune unitRule56.val 0x1000000000000000000000000000000010000000000000000000000000 = 2^612 := by decide +kernel
private def unitRule57 : DonorSeed.Rule := (.stayc true 29 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood57 : DonorSeed.Rule.good C6Projection.root unitRule57 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune57 : C6Projection.prune unitRule57.val 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1901 := by decide +kernel
private def unitRule58 : DonorSeed.Rule := (.stayc true 28 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood58 : DonorSeed.Rule.good C6Projection.root unitRule58 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune58 : C6Projection.prune unitRule58.val 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1881 := by decide +kernel
private def unitRule59 : DonorSeed.Rule := (.stayc true 27 10)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitGood59 : DonorSeed.Rule.good C6Projection.root unitRule59 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem unitPrune59 : C6Projection.prune unitRule59.val 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = 2^1861 := by decide +kernel
private def rows0 : List C6Projection.Row := [((.low 1 [2, 3, 5, 9, 17, 33]), 0x81006),
((.up 3 [1, 7, 35]), 0x7807),
((.up 3 [1, 11, 19]), 0x9c0b807),
((.up 3 [1, 11, 35]), 0xb807),
((.up 3 [1, 19, 35]), 0x13807),
((.up 6 [8, 14, 38]), 0xe80d),
((.up 6 [8, 22, 38]), 0x1680d),
((.cycle [6, 8, 70, 72]), 0x4680d),
((.up 7 [8, 3, 23]), 0xbc07807),
((.up 7 [8, 3, 39]), 0x13c07807),
((.up 7 [8, 15, 23]), 0xbc0f80f),
((.up 7 [8, 23, 39]), 0x13c1780f),
((.low 7 [5, 3, 15, 23, 39, 71]), 0x4384704e05c07807806),
((.cycle [7, 8, 71, 72]), 0x4780f),
((.endpt 6 0), 0x87903),
((.up 8 [7, 6, 72]), 0x780d),
((.up 8 [7, 16, 72]), 0x1080f),
((.up 8 [6, 16, 72]), 0x1080d),
((.up 8 [6, 24, 72]), 0x1880d),
((.up 8 [16, 24, 72]), 0x18821),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x1100600800700c),
((.cycle [8, 16, 72, 80]), 0x50821),
((.cycle [8, 24, 72, 88]), 0x58831),
((.up 10 [12, 14, 26]), 0x6a0740c815),
((.up 10 [12, 26, 74]), 0x12a0d40c815),
((.low 10 [9, 14, 2, 26, 42, 74]), 0x1141280d00e015),
((.cycle [10, 12, 26, 28]), 0x720d40c815),
((.endpt 9 0), 0x8a903),
((.up 11 [12, 15, 43]), 0xae07c0c817),
((.up 11 [12, 3, 43]), 0xae0640b807),
((.up 11 [12, 43, 75]), 0x12e15c0c817),
((.low 11 [9, 15, 3, 27, 43, 75]), 0x8b0960ac0780b806)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.endpt 10 0), 0x8b903),
((.up 12 [11, 10, 28]), 0x720640b815),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x8c0980700800c814),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x8c0980700800c816),
((.low 12 [11, 10, 4, 28, 44, 76]), 0x8c0980700640b014),
((.low 12 [11, 10, 16, 28, 44, 76]), 0x4604c0380400640b014),
((.low 12 [11, 10, 16, 4, 44, 76]), 0x8c0980400640b014),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x8c0380400640b014),
((.endpt 11 7), 0x8c911),
((.up 13 [14, 15, 77]), 0xf81d),
((.up 13 [29, 45, 77]), 0x2d83b),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x11a0b40e80f01c),
((.cycle [13, 14, 77, 78]), 0x4e81d),
((.cycle [13, 15, 77, 79]), 0x4f81f),
((.cycle [13, 29, 77, 93]), 0x5d83b),
((.cycle [13, 45, 77, 109]), 0x6d85b),
((.endpt 12 0), 0x8d903),
((.endpt 12 9), 0x8d915),
((.up 14 [13, 10, 6]), 0x740a80d),
((.up 14 [13, 10, 30]), 0xf40e815),
((.up 14 [13, 30, 46]), 0x1741e81d),
((.low 14 [16, 10, 6, 30, 46, 78]), 0x2382702e03c0400740a00c),
((.up 15 [13, 11, 7]), 0x7c0b80f),
((.up 15 [13, 11, 31]), 0xfc0f817),
((.up 15 [13, 11, 47]), 0x17c0f817),
((.up 15 [13, 31, 47]), 0x17c1f81f),
((.low 15 [16, 11, 7, 31, 47, 79]), 0x23c2782f03e04007c0b00e),
((.up 16 [15, 12, 8]), 0x840f819),
((.up 16 [15, 8, 32]), 0x1041081f),
((.up 16 [15, 8, 48]), 0x1841081f),
((.up 16 [14, 12, 8]), 0x840e819),
((.up 16 [14, 8, 32]), 0x1041081d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 16 [14, 8, 48]), 0x1841081d),
((.up 16 [12, 8, 32]), 0x10410819),
((.up 16 [12, 8, 48]), 0x18410819),
((.up 16 [8, 32, 48]), 0x18420821),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 26, 82]), 0x14a0d414825),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.low 18 [17, 20, 26, 2, 50, 82]), 0x1241480d014025),
((.low 18 [17, 20, 22, 26, 2, 50]), 0x1240680b014025),
((.endpt 17 0), 0x92903),
((.up 19 [20, 23, 3]), 0x5e0a413807),
((.up 19 [20, 23, 51]), 0xce0bc14827),
((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 3, 51]), 0xce0a413807),
((.up 20 [18, 28, 84]), 0x1520e414825),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x940a80700c014824),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x940a80700c014826),
((.low 20 [19, 18, 24, 4, 52, 84]), 0x940a80600a413024),
((.endpt 19 7), 0x94911),
((.endpt 19 11), 0x94919),
((.up 21 [22, 23, 85]), 0x1560bc1682b),
((.up 21 [23, 29, 53]), 0xd60ec1782b),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 18, 30, 6, 54, 86]), 0x2582b03603c05a0a81200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.low 22 [21, 24, 18, 30, 54, 86]), 0x2582b03603c0600b415024),
((.low 22 [21, 24, 18, 30, 6, 86]), 0x2582b01e03005a0a81200c),
((.cycle [22, 30, 54, 62]), 0xfa1b41e82d),
((.endpt 21 19), 0x96929),
((.up 23 [21, 31, 7]), 0x7e0bc1580f),
((.up 23 [21, 31, 55]), 0xde0fc1782b),
((.up 23 [19, 31, 7]), 0x7e0bc1380f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.up 23 [19, 31, 55]), 0xde0fc17827),
((.up 23 [31, 7, 55]), 0xde0fc1780f),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 31, 7, 55, 87]), 0x25c2b83703e0600bc1500e),
((.cycle [23, 31, 55, 63]), 0xfe1bc1f82f),
((.endpt 22 11), 0x97919),
((.up 24 [23, 22, 8]), 0xc41782d),
((.up 24 [23, 20, 8]), 0xc417829),
((.up 24 [23, 32, 8]), 0x1041882f),
((.up 24 [23, 8, 56]), 0x1c41882f),
((.up 24 [22, 20, 8]), 0xc416829),
((.up 24 [22, 32, 8]), 0x1041882d),
((.up 24 [22, 8, 56]), 0x1c41882d),
((.up 24 [20, 32, 8]), 0x10418829),
((.up 24 [20, 8, 56]), 0x1c418829),
((.up 24 [32, 8, 56]), 0x1c420831),
((.low 25 [27, 29, 17, 9, 57, 89]), 0x1321641c81d033),
((.low 25 [26, 27, 29, 17, 9, 57]), 0x1320e40e81a033),
((.endpt 24 12), 0x9991b),
((.up 26 [25, 30, 18]), 0x7a0d419825),
((.up 26 [25, 30, 10]), 0x7a0d419815),
((.up 26 [25, 30, 58]), 0xea0f41a833),
((.up 26 [25, 18, 10]), 0x6a0cc12815),
((.up 26 [25, 18, 58]), 0xea0d419825),
((.up 26 [30, 18, 10]), 0x7a0d412815),
((.up 26 [30, 18, 58]), 0xea0f41a825),
((.up 26 [30, 10, 58]), 0xea0f41a815),
((.up 26 [30, 10, 90]), 0x16a0f41a815),
((.up 26 [30, 58, 90]), 0x16a1d41e835),
((.up 26 [18, 10, 58]), 0xea0d412815),
((.up 26 [10, 58, 90]), 0x16a1d41a815),
((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.low 26 [25, 30, 18, 10, 58, 90]), 0x2682d03a03c06a0c812014),
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014),
((.cycle [26, 28, 30, 32]), 0x820f41c835),
((.cycle [26, 28, 58, 60]), 0xf21d41c835),
((.up 28 [26, 32, 20]), 0x820e41a829),
((.up 28 [26, 32, 12]), 0x820e41a819),
((.up 28 [26, 32, 60]), 0xf21041c835),
((.up 28 [26, 20, 12]), 0x720d414819),
((.up 28 [26, 20, 60]), 0xf20e41a829),
((.up 28 [26, 12, 60]), 0xf20e41a819),
((.up 28 [32, 20, 12]), 0x820e414819),
((.up 28 [32, 20, 60]), 0xf21041c829),
((.up 28 [32, 12, 60]), 0xf21041c819),
((.up 28 [32, 12, 92]), 0x1721041c819),
((.up 28 [32, 60, 92]), 0x1721e420839),
((.up 28 [20, 12, 60]), 0xf20e414819),
((.up 28 [12, 60, 92]), 0x1721e41c819),
((.up 29 [30, 31, 13]), 0xfc1e83b),
((.up 29 [31, 13, 61]), 0x1ec1f83b),
((.up 29 [25, 13, 61]), 0x1ec1d833),
((.up 30 [29, 32, 26]), 0x820f41d835),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 14]), 0x820f41a81d),
((.up 30 [32, 26, 62]), 0xfa1041e835),
((.up 30 [32, 26, 94]), 0x17a1041e835),
((.up 30 [32, 22, 14]), 0x820f41681d),
((.up 30 [32, 22, 62]), 0xfa1041e82d),
((.up 30 [32, 14, 62]), 0xfa1041e81d),
((.up 30 [32, 62, 94]), 0x17a1f42083d),
((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [26, 62, 94]), 0x17a1f41e835),
((.up 30 [22, 14, 62]), 0xfa0f41681d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.up 30 [22, 62, 94]), 0x17a1f41e82d),
((.cycle [30, 32, 94, 96]), 0x1822f42083d),
((.up 31 [32, 29, 23]), 0x820fc1d82f),
((.up 31 [32, 29, 63]), 0xfe1041f83b),
((.up 31 [32, 23, 15]), 0x820fc1781f),
((.up 31 [32, 23, 63]), 0xfe1041f82f),
((.up 31 [32, 15, 63]), 0xfe1041f81f),
((.up 31 [32, 63, 95]), 0x17e1fc2083f),
((.up 31 [23, 15, 63]), 0xfe0fc1781f),
((.cycle [31, 32, 95, 96]), 0x1822fc2083f),
((.up 32 [31, 28, 96]), 0x1821041f839),
((.up 32 [30, 28, 96]), 0x1821041e839),
((.up 32 [28, 24, 96]), 0x1821041c831),
((.low 32 [30, 28, 24, 16, 64, 96]), 0x280300400410780e018020),
((.low 32 [31, 28, 24, 16, 64, 96]), 0x2803004004107c0e018020),
((.low 32 [31, 30, 24, 16, 64, 96]), 0x2803004004107c0f018020),
((.low 32 [31, 30, 28, 16, 64, 96]), 0x2803004004107c0f01c020),
((.low 32 [31, 30, 28, 24, 64, 96]), 0x2803004004107c0f01c030),
((.low 32 [31, 30, 28, 24, 16, 96]), 0x2803002083e0780e018020),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x2802002083e0780e018020),
((.endpt 31 7), 0xa0911),
((.endpt 31 11), 0xa0919),
((.endpt 31 13), 0xa091d),
((.endpt 31 19), 0xa0929),
((.endpt 31 25), 0xa0935),
((.up 35 [36, 39, 43]), 0x2b84f),
((.up 35 [36, 39, 51]), 0x3384f),
((.up 35 [36, 39, 3]), 0x27807),
((.up 35 [36, 43, 51]), 0x33857),
((.up 35 [36, 43, 3]), 0x2b807),
((.up 35 [36, 51, 3]), 0x33807),
((.low 35 [33, 39, 43, 51, 3, 99]), 0x1460cc15827006)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.endpt 34 0), 0xa3903),
((.up 37 [38, 39, 53]), 0x1ac2784b),
((.low 37 [39, 33, 45, 53, 5, 101]), 0x14a0d41682704b),
((.endpt 36 0), 0xa5903),
((.endpt 36 12), 0xa591b),
((.up 38 [34, 46, 54]), 0x3685d),
((.up 38 [34, 46, 6]), 0x2e80d),
((.up 38 [34, 54, 6]), 0x3680d),
((.up 38 [34, 54, 102]), 0x6686d),
((.low 38 [37, 40, 46, 54, 6, 102]), 0xa60cc0d81702500c),
((.cycle [38, 46, 54, 62]), 0x1f43685d),
((.up 39 [37, 35, 7]), 0x13c2580f),
((.up 39 [35, 47, 55]), 0x1bc2f84f),
((.up 39 [35, 47, 7]), 0x17c2780f),
((.up 39 [35, 55, 7]), 0x1bc2780f),
((.low 39 [40, 37, 47, 55, 7, 103]), 0x5386706e0bc13c2500e),
((.low 41 [42, 45, 33, 57, 9, 105]), 0x2a41c82d053),
((.up 43 [41, 35, 11]), 0x15c29817),
((.up 43 [47, 35, 59]), 0x1dc2f857),
((.up 43 [47, 35, 11]), 0x17c2b817),
((.up 43 [47, 35, 107]), 0x35c2f857),
((.up 43 [47, 59, 11]), 0xee17c2b817),
((.up 43 [35, 59, 11]), 0x1dc2b817),
((.up 43 [35, 11, 107]), 0x35c2b817),
((.up 43 [59, 11, 107]), 0x1ae1dc2b817),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x5586b0760bc15c29016),
((.up 45 [46, 47, 13]), 0x17c2e85b),
((.up 45 [46, 61, 13]), 0x1ec2e85b),
((.up 45 [41, 61, 13]), 0x1ec2d853),
((.up 45 [37, 61, 13]), 0x1ec2d84b),
((.up 46 [45, 48, 38]), 0x1842e85b),
((.up 46 [45, 48, 62]), 0xfa1842e85b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.up 46 [48, 38, 62]), 0x1f43085d),
((.up 46 [48, 38, 110]), 0x3743085d),
((.up 46 [38, 62, 14]), 0x1f42e81d),
((.up 46 [38, 62, 110]), 0x3743e85d),
((.cycle [46, 48, 62, 64]), 0x1021f43085d),
((.up 47 [48, 45, 43]), 0xc217c2d857),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 63]), 0xfe1842f857),
((.up 47 [48, 43, 15]), 0xc217c2b81f),
((.up 47 [48, 43, 111]), 0x1be1842f857),
((.up 47 [48, 39, 63]), 0xfe1842f84f),
((.up 47 [48, 39, 111]), 0x1be1842f84f),
((.up 47 [48, 63, 15]), 0xfe1842f81f),
((.up 47 [48, 63, 111]), 0x1be1fc3085f),
((.up 47 [43, 39, 63]), 0xfe17c2b84f),
((.up 47 [43, 63, 111]), 0x1be1fc2f857),
((.cycle [47, 48, 111, 112]), 0x1c237c3085f),
((.up 48 [46, 16, 112]), 0x1c21842e821),
((.low 48 [46, 44, 40, 64, 16, 112]), 0xb00e01001842e020),
((.low 48 [47, 44, 40, 64, 16, 112]), 0xb00e01001842f020),
((.low 48 [47, 46, 40, 64, 16, 112]), 0x580700800c21782e020),
((.low 48 [47, 46, 44, 64, 16, 112]), 0x580700800c21782e020),
((.low 48 [47, 46, 44, 40, 16, 112]), 0xb00e00c21782e020),
((.low 48 [47, 46, 44, 40, 64, 112]), 0xb00e01001842f05c),
((.low 48 [47, 46, 44, 40, 64, 16]), 0xb00800c21782e020),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919),
((.endpt 47 13), 0xb091d),
((.endpt 47 14), 0xb091f),
((.endpt 47 19), 0xb0929),
((.endpt 47 21), 0xb092d),
((.endpt 47 22), 0xb092f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.endpt 47 25), 0xb0935),
((.endpt 47 31), 0xb0941),
((.endpt 47 37), 0xb094d),
((.endpt 47 38), 0xb094f),
((.endpt 47 42), 0xb0957),
((.up 49 [53, 57, 113]), 0x3986b),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c835066),
((.endpt 48 0), 0xb1903),
((.endpt 48 9), 0xb1915),
((.endpt 48 10), 0xb1917),
((.endpt 48 12), 0xb191b),
((.endpt 48 17), 0xb1925),
((.endpt 48 24), 0xb1933),
((.endpt 48 34), 0xb1947),
((.endpt 48 40), 0xb1953),
((.up 51 [49, 55, 59]), 0x1dc37867),
((.up 51 [49, 55, 35]), 0x37867),
((.up 51 [49, 59, 35]), 0x3b867),
((.up 53 [54, 55, 49]), 0x1bc3686b),
((.up 53 [54, 49, 61]), 0x1ec3686b),
((.up 53 [55, 49, 61]), 0x1ec3786b),
((.up 53 [49, 61, 21]), 0x1ec3582b),
((.up 54 [53, 56, 38]), 0x1c43686b),
((.up 54 [53, 62, 38]), 0x1f43686b),
((.up 54 [53, 62, 22]), 0xfa1b43582d),
((.up 54 [56, 62, 38]), 0x1f43886d),
((.up 54 [56, 62, 22]), 0xfa1c43682d),
((.up 54 [56, 38, 22]), 0x1c43682d),
((.up 54 [56, 38, 118]), 0x3b43886d),
((.up 54 [62, 38, 22]), 0x1f43682d),
((.up 54 [62, 38, 118]), 0x3b43e86d),
((.up 54 [38, 22, 118]), 0x3b43682d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.cycle [54, 56, 62, 64]), 0x1021f43886d),
((.cycle [54, 56, 118, 120]), 0x1e23b43886d),
((.up 55 [56, 53, 63]), 0xfe1c43786b),
((.up 55 [56, 53, 23]), 0xe21bc3582f),
((.up 55 [56, 51, 23]), 0xe21bc3382f),
((.up 55 [56, 63, 39]), 0xfe1c43784f),
((.up 55 [56, 63, 23]), 0xfe1c43782f),
((.up 55 [56, 63, 119]), 0x1de1fc3886f),
((.up 55 [56, 39, 23]), 0xe21bc2782f),
((.up 55 [56, 39, 119]), 0x1de1c43784f),
((.up 55 [56, 23, 119]), 0x1de1c43782f),
((.up 55 [53, 63, 39]), 0xfe1bc3584f),
((.up 55 [51, 63, 23]), 0xfe1bc3382f),
((.up 55 [63, 39, 23]), 0xfe1bc2782f),
((.up 55 [63, 23, 119]), 0x1de1fc3782f),
((.cycle [55, 56, 63, 64]), 0x1021fc3886f),
((.cycle [55, 56, 119, 120]), 0x1e23bc3886f),
((.low 56 [54, 52, 64, 40, 24, 120]), 0xb80f01001c436030),
((.low 56 [55, 52, 64, 40, 24, 120]), 0xb80f01001c437030),
((.low 56 [55, 54, 64, 40, 24, 120]), 0x5c0780800e21b836030),
((.low 56 [55, 54, 52, 40, 24, 120]), 0xb80f00e21b836030),
((.low 56 [55, 54, 52, 64, 40, 120]), 0xb80f01001c43706c),
((.low 56 [55, 54, 52, 64, 40, 24]), 0xb80800e21b836030),
((.endpt 55 7), 0xb8911),
((.endpt 55 11), 0xb8919),
((.endpt 55 13), 0xb891d),
((.endpt 55 19), 0xb8929),
((.endpt 55 21), 0xb892d),
((.endpt 55 22), 0xb892f),
((.endpt 55 25), 0xb8935),
((.endpt 55 31), 0xb8941),
((.endpt 55 37), 0xb894d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.endpt 55 42), 0xb8957),
((.endpt 55 47), 0xb8961),
((.up 57 [58, 59, 49]), 0x1dc3a873),
((.up 57 [58, 61, 49]), 0x1ec3a873),
((.up 57 [61, 49, 25]), 0x1ec39833),
((.low 57 [58, 59, 61, 41, 25, 121]), 0x5c83d0760e81cc29032),
((.cycle [57, 58, 59, 60]), 0xf21dc3a873),
((.up 58 [57, 60, 62]), 0xfa1e43a873),
((.up 58 [57, 60, 26]), 0xf21d439835),
((.up 58 [57, 62, 26]), 0xfa1d439835),
((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 62, 122]), 0x1ea1f43c875),
((.up 58 [60, 26, 122]), 0x1ea1e43a835),
((.up 58 [62, 26, 122]), 0x1ea1f43a835),
((.low 58 [57, 62, 50, 42, 26, 122]), 0xba0f40f81d439034),
((.low 58 [57, 60, 50, 42, 26, 122]), 0xba0f40f01d439034),
((.cycle [58, 60, 62, 64]), 0x1021f43c875),
((.endpt 57 0), 0xba903),
((.endpt 57 48), 0xba963),
((.up 59 [60, 57, 63]), 0xfe1e43b873),
((.up 59 [60, 57, 43]), 0xf21dc39857),
((.up 59 [60, 63, 51]), 0xfe1e43b867),
((.up 59 [60, 63, 43]), 0xfe1e43b857),
((.up 59 [60, 63, 123]), 0x1ee1fc3c877),
((.up 59 [60, 51, 43]), 0xf21dc33857),
((.up 59 [60, 43, 123]), 0x1ee1e43b857),
((.up 59 [63, 51, 43]), 0xfe1dc33857),
((.low 59 [57, 63, 51, 43, 27, 123]), 0x5d87b07e0ee1c833056),
((.cycle [59, 60, 123, 124]), 0x1f23dc3c877),
((.endpt 58 0), 0xbb903),
((.endpt 58 12), 0xbb91b),
((.endpt 58 57), 0xbb975)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.up 60 [59, 58, 28]), 0xf21dc3a839),
((.up 60 [58, 28, 124]), 0x1f21e43a839),
((.low 60 [58, 64, 52, 44, 28, 124]), 0xbc0f81001e43a038),
((.low 60 [59, 64, 52, 44, 28, 124]), 0xbc0f81001e43b038),
((.low 60 [59, 58, 52, 44, 28, 124]), 0xbc0f80f21d83a038),
((.low 60 [59, 58, 64, 44, 28, 124]), 0x5e07c0800f21d83a038),
((.low 60 [59, 58, 64, 52, 28, 124]), 0x5e07c0800f21d83a038),
((.low 60 [59, 58, 64, 52, 44, 124]), 0xbc0f81001e43b074),
((.low 60 [59, 58, 64, 52, 44, 28]), 0xbc0800f21d83a038),
((.endpt 59 7), 0xbc911),
((.endpt 59 11), 0xbc919),
((.endpt 59 13), 0xbc91d),
((.endpt 59 19), 0xbc929),
((.endpt 59 22), 0xbc92f),
((.endpt 59 25), 0xbc935),
((.endpt 59 31), 0xbc941),
((.endpt 59 47), 0xbc961),
((.endpt 59 55), 0xbc971),
((.endpt 59 56), 0xbc973),
((.up 61 [62, 63, 57]), 0xfe1f43d873),
((.up 61 [62, 63, 53]), 0xfe1f43d86b),
((.up 61 [62, 63, 45]), 0xfe1f43d85b),
((.up 61 [62, 63, 29]), 0xfe1f43d83b),
((.up 61 [62, 63, 125]), 0x1f61fc3e87b),
((.up 61 [62, 53, 29]), 0xfa1ec3583b),
((.up 61 [63, 53, 125]), 0x1f61fc3d86b),
((.low 61 [63, 57, 53, 45, 29, 125]), 0x2f43e83f07b0e41a82d03a),
((.low 61 [62, 57, 53, 45, 29, 125]), 0x2f43e83e07b0e41a82d03a),
((.endpt 60 12), 0xbd91b),
((.endpt 60 24), 0xbd933),
((.endpt 60 48), 0xbd963),
((.up 62 [61, 58, 54]), 0xfa1ec3a86d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.up 62 [61, 58, 30]), 0xfa1ec3a83d),
((.up 62 [58, 46, 30]), 0xfa1d42e83d),
((.up 62 [58, 46, 126]), 0x1fa1f43a85d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x2f83f04007d0e81b02e03c),
((.low 62 [61, 64, 54, 46, 30, 126]), 0x2f83f04007d0f41b02e03c),
((.low 62 [61, 64, 58, 46, 30, 126]), 0x2f83f04007d0f41d02e03c),
((.low 62 [61, 64, 58, 54, 30, 126]), 0x2f83f04007d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x2f83f04007d0f41d03605c),
((.endpt 61 11), 0xbe919),
((.endpt 61 19), 0xbe929),
((.endpt 61 21), 0xbe92d),
((.endpt 61 25), 0xbe935),
((.endpt 61 31), 0xbe941),
((.endpt 61 47), 0xbe961),
((.endpt 61 55), 0xbe971),
((.endpt 61 59), 0xbe979),
((.up 63 [61, 59, 55]), 0xfe1ec3b86f),
((.up 63 [61, 59, 47]), 0xfe1ec3b85f),
((.up 63 [61, 59, 31]), 0xfe1ec3b83f),
((.up 63 [61, 47, 31]), 0xfe1ec2f83f),
((.up 63 [59, 55, 127]), 0x1fe1fc3b86f),
((.up 63 [59, 47, 31]), 0xfe1dc2f83f),
((.up 63 [59, 31, 127]), 0x1fe1fc3b83f),
((.low 63 [64, 59, 55, 47, 31, 127]), 0x2fc3f84007f0ec1b82f03e),
((.low 63 [64, 61, 55, 47, 31, 127]), 0x2fc3f84007f0f41b82f03e),
((.low 63 [64, 61, 59, 47, 31, 127]), 0x2fc3f84007f0f41d82f03e),
((.low 63 [64, 61, 59, 55, 31, 127]), 0x2fc3f84007f0f41d83703e),
((.low 63 [64, 61, 59, 55, 47, 127]), 0x2fc3f84007f0f41d83705e),
((.endpt 62 11), 0xbf919),
((.endpt 62 31), 0xbf941),
((.endpt 62 47), 0xbf961),
((.endpt 62 55), 0xbf971)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.endpt 62 59), 0xbf979),
((.up 64 [63, 62, 60]), 0x1021fc3e879),
((.up 64 [63, 62, 56]), 0x1021fc3e871),
((.up 64 [63, 62, 48]), 0x1021fc3e861),
((.up 64 [63, 62, 32]), 0x1021fc3e841),
((.up 64 [63, 60, 56]), 0x1021fc3c871),
((.up 64 [63, 60, 48]), 0x1021fc3c861),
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
((.up 64 [60, 56, 48]), 0x1021e438861),
((.up 64 [60, 56, 32]), 0x1021e438841),
((.up 64 [60, 56, 128]), 0x2022043c871),
((.up 64 [60, 48, 32]), 0x1021e430841),
((.up 64 [60, 48, 128]), 0x2022043c861),
((.up 64 [56, 48, 32]), 0x1021c430841),
((.up 64 [56, 48, 128]), 0x20220438861),
((.up 68 [72, 76, 84]), 0x2a44c889),
((.low 68 [67, 66, 76, 84, 100, 4]), 0x2a04c089),
((.up 70 [72, 78, 86]), 0x2b44e88d),
((.low 70 [69, 66, 78, 86, 102, 6]), 0xcc1582704680c),
((.up 71 [72, 79, 87]), 0x2bc4f88f),
((.up 71 [72, 79, 103]), 0x33c4f88f),
((.up 71 [72, 87, 103]), 0x33c5788f),
((.low 71 [69, 67, 79, 87, 103, 7]), 0xce15c2784780e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.up 72 [71, 70, 8]), 0x4788d),
((.up 72 [71, 68, 8]), 0x47889),
((.up 72 [71, 80, 8]), 0x5088f),
((.up 72 [71, 88, 8]), 0x5888f),
((.up 72 [71, 104, 8]), 0x6888f),
((.up 72 [70, 68, 8]), 0x46889),
((.up 72 [70, 80, 8]), 0x5088d),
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
((.up 74 [76, 106, 10]), 0x2644a815),
((.up 74 [78, 90, 106]), 0x2d44e895),
((.up 74 [90, 106, 10]), 0x2d44a815),
((.low 74 [73, 76, 78, 66, 90, 10]), 0xb41382604a814),
((.cycle [74, 76, 106, 108]), 0x3644c895),
((.cycle [74, 90, 106, 122]), 0x3d45a895),
((.up 75 [76, 79, 91]), 0x27c4c897),
((.up 75 [76, 79, 107]), 0x1ae27c4c897),
((.up 75 [76, 91, 107]), 0x35c4c897),
((.up 75 [76, 91, 11]), 0x2644b817),
((.up 75 [79, 91, 107]), 0x35c4f897),
((.up 75 [79, 91, 11]), 0x27c4b817),
((.up 75 [91, 107, 11]), 0x35c4b817),
((.low 75 [76, 73, 79, 67, 107, 11]), 0xd613c2604b816),
((.cycle [75, 76, 91, 92]), 0x2e44c897)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.up 76 [75, 74, 92]), 0x1722644b895),
((.up 76 [75, 74, 12]), 0x13225c4a819),
((.up 76 [75, 80, 108]), 0x1b22844c897),
((.up 76 [75, 108, 12]), 0x1b22644b819),
((.up 76 [74, 92, 12]), 0x1722644a819),
((.low 76 [74, 80, 68, 92, 108, 12]), 0x3605c0a013225044018),
((.low 76 [75, 80, 68, 92, 108, 12]), 0x3605c0a013225844018),
((.low 76 [75, 74, 68, 92, 108, 12]), 0x3605c09912c25044018),
((.low 76 [75, 74, 80, 92, 108, 12]), 0x3605c0a01322584a018),
((.low 76 [75, 74, 80, 68, 108, 12]), 0x3605009912c25044018),
((.low 76 [75, 74, 80, 68, 92, 12]), 0x2e05009912c25044018),
((.low 76 [75, 74, 80, 68, 92, 108]), 0x3605c0a01322584a088),
((.up 77 [78, 93, 13]), 0x5d89d),
((.up 77 [78, 109, 13]), 0x6d89d),
((.up 77 [79, 93, 13]), 0x5d89f),
((.up 77 [93, 109, 13]), 0x6d8bb),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x1b42e84f09c),
((.up 78 [77, 80, 74]), 0x2844e895),
((.up 78 [77, 74, 70]), 0x2744a88d),
((.up 78 [77, 74, 94]), 0x2f44e895),
((.up 78 [77, 74, 110]), 0x3744e895),
((.up 78 [77, 94, 110]), 0x3745e89d),
((.low 78 [80, 74, 70, 94, 110, 14]), 0x3705e0a013a2504601c),
((.up 79 [77, 75, 111]), 0x37c4f897),
((.up 79 [77, 71, 95]), 0x2fc4f88f),
((.up 79 [77, 71, 111]), 0x37c4f88f),
((.up 79 [77, 95, 111]), 0x37c5f89f),
((.low 79 [80, 75, 71, 95, 111, 15]), 0x3785f0a013e2584701e),
((.up 80 [79, 76, 72]), 0x2844f899),
((.up 80 [79, 72, 96]), 0x3045089f),
((.up 80 [79, 72, 112]), 0x3845089f),
((.up 80 [78, 76, 72]), 0x2844e899)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.up 80 [78, 72, 96]), 0x3045089d),
((.up 80 [78, 72, 112]), 0x3845089d),
((.up 80 [76, 72, 96]), 0x30450899),
((.up 80 [76, 72, 112]), 0x38450899),
((.up 80 [72, 96, 112]), 0x384608a1),
((.up 82 [84, 86, 90]), 0x16a2b4548a5),
((.up 82 [84, 86, 18]), 0x15a2a452825),
((.up 82 [84, 90, 18]), 0x16a2a452825),
((.up 82 [86, 90, 18]), 0x16a2b452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x1682b052824),
((.low 82 [81, 84, 90, 66, 114, 18]), 0x1682a052824),
((.up 83 [84, 87, 91]), 0x2bc548a7),
((.up 83 [84, 91, 19]), 0x2a453827),
((.up 83 [87, 91, 19]), 0x2bc53827),
((.low 83 [84, 81, 87, 67, 115, 19]), 0x15c2a053826),
((.up 84 [83, 82, 116]), 0x1d22a4538a5),
((.up 84 [83, 82, 20]), 0x15229c52829),
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 88, 92, 116, 20]), 0x3a05c0b015229852028),
((.low 84 [83, 82, 88, 92, 68, 20]), 0x2e0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 116]), 0x3a05c0b015229852088),
((.up 85 [86, 87, 93]), 0x1762bc568ab),
((.up 85 [86, 93, 21]), 0x1762b45582b),
((.low 85 [87, 81, 93, 69, 117, 21]), 0x1742b85582a),
((.low 85 [86, 87, 81, 93, 69, 117]), 0x1742b8560ab),
((.up 86 [85, 82, 94]), 0x17a2b4558a5),
((.low 86 [88, 82, 94, 70, 118, 22]), 0x3b05e0b015a2904602c),
((.low 86 [85, 88, 94, 70, 118, 22]), 0x3b05e0b015a2a84602c),
((.low 86 [85, 88, 82, 70, 118, 22]), 0x3b0580ad1542904602c),
((.low 86 [85, 88, 82, 94, 70, 118]), 0x3b05e0b015a2a85208c),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x3b85f0b015e2984702e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e),
((.low 87 [88, 85, 83, 95, 71, 23]), 0x2f8580af1542984702e),
((.up 88 [87, 84, 72]), 0x2c4578a9),
((.up 88 [87, 96, 72]), 0x304588af),
((.up 88 [87, 72, 120]), 0x3c4588af),
((.up 88 [86, 84, 72]), 0x2c4568a9),
((.up 88 [86, 96, 72]), 0x304588ad),
((.up 88 [86, 72, 120]), 0x3c4588ad),
((.up 88 [84, 96, 72]), 0x304588a9),
((.up 88 [84, 72, 120]), 0x3c4588a9),
((.up 88 [96, 72, 120]), 0x3c4608b1),
((.up 89 [90, 91, 93]), 0x2ec5a8b3),
((.up 89 [90, 91, 25]), 0x2d459833),
((.up 89 [91, 93, 25]), 0x2ec59833),
((.low 89 [90, 93, 81, 73, 121, 25]), 0x1742d059832),
((.cycle [89, 90, 91, 92]), 0x2e45a8b3),
((.cycle [89, 90, 93, 94]), 0x17a2ec5a8b3),
((.up 90 [89, 94, 74]), 0x17a2d459895),
((.up 90 [89, 94, 122]), 0x1ea2f45a8b3),
((.up 90 [89, 82, 74]), 0x16a2cc52895),
((.up 90 [89, 82, 122]), 0x1ea2d4598a5),
((.up 90 [92, 74, 26]), 0x1722d44a835),
((.up 90 [92, 122, 26]), 0x1ea2e45a835),
((.up 90 [94, 82, 74]), 0x17a2d452895),
((.up 90 [94, 82, 122]), 0x1ea2f45a8a5),
((.up 90 [94, 122, 26]), 0x1ea2f45a835),
((.low 90 [92, 94, 82, 74, 122, 26]), 0x3d05e0b816a2904a034),
((.low 90 [89, 92, 82, 74, 122, 26]), 0x3d05c0b51642904a034),
((.low 90 [89, 92, 94, 74, 122, 26]), 0x3d05e0b816a2c84a034),
((.low 90 [89, 92, 94, 82, 122, 26]), 0x3d05e0b816a2c852034),
((.low 90 [89, 92, 94, 82, 74, 26]), 0x2f05c0b51642904a034),
((.cycle [90, 92, 94, 96]), 0x1822f45c8b5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.up 91 [92, 83, 123]), 0x3dc5c8a7),
((.up 91 [89, 95, 83]), 0x2fc598a7),
((.up 91 [89, 95, 75]), 0x2fc59897),
((.up 91 [89, 83, 75]), 0x2cc53897),
((.up 91 [89, 83, 123]), 0x3dc598a7),
((.up 91 [95, 83, 75]), 0x2fc53897),
((.up 91 [95, 83, 123]), 0x3dc5f8a7),
((.up 91 [95, 75, 123]), 0x3dc5f897),
((.up 91 [83, 75, 123]), 0x3dc53897),
((.low 91 [89, 95, 83, 75, 123, 27]), 0xf617c2c853096),
((.low 91 [92, 95, 83, 75, 123, 27]), 0xf617c2e053096),
((.low 91 [92, 89, 83, 75, 123, 27]), 0xf61702c853096),
((.low 91 [92, 89, 95, 75, 123, 27]), 0xf617c2e059096),
((.low 91 [92, 89, 95, 83, 123, 27]), 0xf617c2e0590a6),
((.low 91 [92, 89, 95, 83, 75, 27]), 0xbe1702c853096),
((.cycle [91, 92, 95, 96]), 0x3045f8b9),
((.up 92 [91, 90, 96]), 0x3045c8b5),
((.up 92 [91, 90, 84]), 0x2e45a8a9),
((.up 92 [91, 90, 76]), 0x2e45a899),
((.up 92 [91, 90, 124]), 0x3e45c8b5),
((.up 92 [91, 96, 84]), 0x3045c8a9),
((.up 92 [91, 96, 76]), 0x3045c899),
((.up 92 [91, 96, 124]), 0x3e4608b9),
((.up 92 [91, 96, 28]), 0x3045c839),
((.up 92 [91, 84, 76]), 0x2e454899),
((.up 92 [91, 84, 124]), 0x3e45c8a9),
((.up 92 [91, 84, 28]), 0x2e454839),
((.up 92 [91, 76, 124]), 0x3e45c899),
((.up 92 [91, 76, 28]), 0x2e44c839),
((.up 92 [91, 124, 28]), 0x3e45c839),
((.up 92 [90, 96, 84]), 0x1822e45a8a9),
((.up 92 [90, 96, 76]), 0x1822e45a899)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.up 92 [90, 96, 124]), 0x1f23045c8b5),
((.up 92 [90, 84, 76]), 0x1722d454899),
((.up 92 [90, 84, 124]), 0x1f22e45a8a9),
((.up 92 [96, 84, 76]), 0x1822e454899),
((.up 92 [96, 76, 124]), 0x1f23045c899),
((.up 93 [94, 95, 77]), 0x2fc5e8bb),
((.up 93 [94, 89, 77]), 0x2f45d8b3),
((.up 93 [94, 85, 77]), 0x2f45d8ab),
((.up 93 [94, 77, 125]), 0x3ec5e8bb),
((.up 93 [95, 77, 125]), 0x3ec5f8bb),
((.up 93 [89, 85, 77]), 0x2ec598ab),
((.up 93 [85, 77, 125]), 0x3ec5d8ab),
((.low 93 [94, 95, 89, 85, 125, 29]), 0x3e85f0bc1762c85503a),
((.up 94 [93, 96, 90]), 0x1822f45d8b5),
((.up 94 [93, 96, 86]), 0x1822f45d8ad),
((.up 94 [93, 96, 126]), 0x1fa3045e8bb),
((.up 94 [93, 90, 86]), 0x17a2ec5a8ad),
((.up 94 [93, 90, 126]), 0x1fa2f45d8b5),
((.up 94 [93, 86, 126]), 0x1fa2f45d8ad),
((.up 94 [96, 90, 86]), 0x1822f45a8ad),
((.up 94 [96, 90, 78]), 0x1822f45a89d),
((.up 94 [96, 90, 126]), 0x1fa3045e8b5),
((.up 94 [96, 90, 30]), 0x1822f45a83d),
((.up 94 [96, 86, 78]), 0x1822f45689d),
((.up 94 [96, 86, 126]), 0x1fa3045e8ad),
((.up 94 [96, 86, 30]), 0x1822f45683d),
((.up 94 [96, 78, 126]), 0x1fa3045e89d),
((.up 94 [96, 126, 30]), 0x1fa3045e83d),
((.up 94 [90, 86, 78]), 0x17a2d45689d),
((.up 94 [90, 86, 126]), 0x1fa2f45a8ad),
((.up 94 [90, 126, 30]), 0x1fa2f45a83d),
((.up 94 [86, 78, 126]), 0x1fa2f45689d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.low 94 [93, 90, 86, 78, 126, 30]), 0x3f05e8ba1682b04e03c),
((.low 94 [93, 96, 86, 78, 126, 30]), 0x3f0600bd1742b04e03c),
((.low 94 [93, 96, 90, 78, 126, 30]), 0x3f0600bd1742d04e03c),
((.up 95 [96, 93, 91]), 0x3045f8bb),
((.up 95 [96, 93, 87]), 0x1822fc5d8af),
((.up 95 [96, 93, 127]), 0x1fe3045f8bb),
((.up 95 [96, 91, 87]), 0x3045f8af),
((.up 95 [96, 91, 79]), 0x3045f89f),
((.up 95 [96, 91, 127]), 0x3fc608bf),
((.up 95 [96, 91, 31]), 0x3045f83f),
((.up 95 [96, 87, 79]), 0x1822fc5789f),
((.up 95 [96, 87, 127]), 0x1fe3045f8af),
((.up 95 [96, 79, 127]), 0x1fe3045f89f),
((.up 95 [93, 91, 87]), 0x2fc5d8af),
((.up 95 [93, 91, 127]), 0x3fc5f8bb),
((.up 95 [91, 87, 127]), 0x3fc5f8af),
((.up 95 [91, 87, 31]), 0x2fc5783f),
((.up 95 [91, 79, 127]), 0x3fc5f89f),
((.up 95 [91, 127, 31]), 0x3fc5f83f),
((.cycle [95, 96, 127, 128]), 0x2023fc608bf),
((.up 96 [95, 94, 80]), 0x1822fc5e8a1),
((.up 96 [95, 94, 128]), 0x2023045f8bd),
((.up 96 [95, 94, 32]), 0x1822fc5e841),
((.up 96 [95, 80, 128]), 0x2023045f8a1),
((.up 96 [94, 92, 32]), 0x1822f45c841),
((.up 96 [94, 80, 128]), 0x2023045e8a1),
((.up 96 [92, 128, 32]), 0x2023045c841),
((.low 96 [94, 92, 88, 80, 128, 32]), 0x400608bc1702c050040),
((.low 96 [95, 92, 88, 80, 128, 32]), 0x400608be1702c050040),
((.low 96 [95, 94, 88, 80, 128, 32]), 0x400608be1782c050040),
((.low 96 [95, 94, 92, 80, 128, 32]), 0x400608be1782e050040),
((.low 96 [95, 94, 92, 88, 128, 32]), 0x400608be1782e058040)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.low 96 [95, 94, 92, 88, 80, 32]), 0x3045f0bc1702c050040),
((.low 96 [95, 94, 92, 88, 80, 128]), 0x400608be1782e0580a0),
((.up 102 [110, 118, 70]), 0x1da3746688d),
((.low 103 [101, 99, 111, 119, 71, 39]), 0xee1bc33c4704e),
((.low 103 [104, 99, 111, 119, 71, 39]), 0x770de1a033c4704e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0xee1a033c4704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0xde1a033c4704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0xee1bc3406784e),
((.cycle [103, 104, 119, 120]), 0x1e23bc688cf),
((.cycle [103, 111, 119, 127]), 0x1fe3bc6f8cf),
((.up 104 [103, 102, 72]), 0x344678cd),
((.up 104 [103, 112, 72]), 0x384688cf),
((.up 104 [103, 120, 72]), 0x3c4688cf),
((.up 104 [102, 120, 72]), 0x3c4688cd),
((.up 104 [112, 120, 72]), 0x3c4708d1),
((.up 106 [108, 110, 122]), 0x3d46e8d9),
((.up 106 [108, 110, 74]), 0x3746c895),
((.up 106 [108, 122, 74]), 0x3d46c895),
((.up 106 [110, 122, 74]), 0x3d46e895),
((.low 106 [105, 110, 98, 122, 74, 42]), 0x3d06e094),
((.low 106 [105, 108, 98, 122, 74, 42]), 0x3d06c094),
((.low 106 [105, 108, 110, 98, 74, 42]), 0x3706c094),
((.low 106 [105, 108, 110, 98, 122, 42]), 0x3d06e0d8),
((.cycle [106, 108, 110, 112]), 0x3846e8d9),
((.cycle [106, 108, 122, 124]), 0x3e47a8d9),
((.cycle [106, 110, 122, 126]), 0x3f47a8dd),
((.up 107 [108, 111, 123]), 0x1ee37c6c8d7),
((.up 107 [108, 111, 75]), 0x1be3646b897),
((.up 107 [108, 111, 43]), 0x1be3646b857),
((.up 107 [108, 123, 43]), 0x1ee3646b857),
((.up 107 [108, 75, 43]), 0x1b235c4b857),
((.low 107 [105, 111, 99, 123, 75, 43]), 0xf61bc35c4b056)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.low 107 [108, 105, 99, 123, 75, 43]), 0xf61b035c4b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0xde1b035c4b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0xf61bc3606b856),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 112]), 0x3846c8d7),
((.up 108 [107, 106, 124]), 0x3e46c8d7),
((.up 108 [107, 106, 76]), 0x3646b899),
((.up 108 [106, 112, 124]), 0x3e4708d9),
((.up 108 [106, 112, 76]), 0x3846c899),
((.up 108 [106, 124, 76]), 0x3e46c899),
((.up 108 [112, 124, 76]), 0x1f23846c899),
((.low 108 [107, 112, 100, 124, 76, 44]), 0xf81c03646b098),
((.up 109 [110, 111, 77]), 0x37c6e8db),
((.up 109 [110, 125, 77]), 0x3ec6e8db),
((.up 109 [111, 125, 77]), 0x3ec6f8db),
((.low 109 [110, 111, 105, 101, 125, 45]), 0xfa1bc3706d85a),
((.up 110 [109, 112, 106]), 0x3846e8db),
((.up 110 [109, 106, 102]), 0x3746d8cd),
((.up 110 [109, 106, 126]), 0x3f46e8db),
((.up 110 [112, 106, 102]), 0x3846e8cd),
((.up 110 [112, 106, 126]), 0x3f4708dd),
((.up 110 [112, 106, 78]), 0x3846e89d),
((.up 110 [112, 106, 46]), 0x3846e85d),
((.up 110 [106, 102, 126]), 0x3f46e8cd),
((.up 110 [106, 102, 78]), 0x3746689d),
((.up 110 [106, 126, 78]), 0x3f46e89d),
((.low 110 [109, 112, 102, 126, 78, 46]), 0x3f0700dd1b43304e05c),
((.up 111 [112, 109, 107]), 0x1c237c6d8d7),
((.up 111 [112, 109, 103]), 0x1c237c6d8cf),
((.up 111 [112, 109, 127]), 0x1fe3846f8db),
((.up 111 [112, 107, 103]), 0x1c237c6b8cf),
((.up 111 [112, 107, 127]), 0x1fe3846f8d7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.up 111 [112, 107, 79]), 0x1c237c6b89f),
((.up 111 [112, 103, 127]), 0x1fe3846f8cf),
((.up 111 [112, 103, 79]), 0x1c237c6789f),
((.up 111 [112, 103, 47]), 0x1c237c6785f),
((.up 111 [112, 127, 79]), 0x1fe3846f89f),
((.up 111 [112, 127, 47]), 0x1fe3846f85f),
((.up 111 [109, 107, 103]), 0x1be36c6b8cf),
((.up 111 [109, 107, 127]), 0x1fe37c6d8d7),
((.up 111 [109, 107, 47]), 0x1be36c6b85f),
((.up 111 [109, 103, 127]), 0x1fe37c6d8cf),
((.up 111 [107, 103, 127]), 0x1fe37c6b8cf),
((.up 111 [107, 127, 79]), 0x1fe37c6b89f),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f),
((.up 111 [103, 127, 79]), 0x1fe37c6789f),
((.up 111 [103, 127, 47]), 0x1fe37c6785f),
((.low 111 [109, 107, 103, 127, 79, 47]), 0x3f86f8da1ac3384f05e),
((.low 111 [112, 107, 103, 127, 79, 47]), 0x3f8700df1ac3384f05e),
((.low 111 [112, 109, 107, 127, 79, 47]), 0x3f8700df1b43584f05e),
((.low 111 [112, 109, 107, 103, 79, 47]), 0x3806f8da1ac3384f05e),
((.up 112 [111, 110, 128]), 0x2023846f8dd),
((.up 112 [111, 110, 80]), 0x1c237c6e8a1),
((.up 112 [111, 110, 48]), 0x1c237c6e861),
((.up 112 [111, 108, 48]), 0x1c237c6c861),
((.up 112 [110, 128, 80]), 0x2023846e8a1),
((.up 112 [110, 128, 48]), 0x2023846e861),
((.up 112 [110, 80, 48]), 0x1c237450861),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x400708dc1b034050060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x400708de1b034050060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x400708de1b834050060),
((.low 112 [111, 110, 108, 128, 80, 48]), 0x400708de1b836050060),
((.low 112 [111, 110, 108, 104, 80, 48]), 0x3846f0dc1b034050060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x400708de1b836068060)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.low 112 [111, 110, 108, 104, 128, 80]), 0x400708de1b8360680a0),
((.up 116 [120, 124, 84]), 0x1f23c4748a9),
((.low 116 [115, 114, 124, 100, 84, 52]), 0x3e0748a8),
((.low 116 [115, 114, 120, 100, 84, 52]), 0x3c0748a8),
((.low 116 [115, 114, 120, 124, 100, 52]), 0x3e0780e9),
((.cycle [116, 120, 124, 128]), 0x2023e4788e9),
((.up 118 [120, 126, 86]), 0x1fa3c4768ad),
((.up 118 [120, 126, 54]), 0x1fa3c47686d),
((.up 118 [120, 102, 86]), 0x1e23b4668ad),
((.up 118 [126, 86, 54]), 0x1fa3b45686d),
((.low 118 [117, 114, 126, 102, 86, 54]), 0xfc1da3305606c),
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
((.up 119 [103, 87, 55]), 0x1de33c5786f),
((.low 119 [117, 115, 127, 103, 87, 55]), 0xfe1de3385706e),
((.low 119 [120, 117, 115, 127, 87, 55]), 0xfe1e03bc5706e),
((.cycle [119, 120, 127, 128]), 0x2023fc788ef),
((.up 120 [119, 118, 116]), 0x1e23bc768e9),
((.up 120 [119, 118, 128]), 0x2023c4778ed),
((.up 120 [119, 116, 128]), 0x2023c4778e9),
((.up 120 [119, 116, 56]), 0x1e23bc74871),
((.up 120 [119, 128, 56]), 0x2023c477871),
((.up 120 [118, 116, 128]), 0x2023c4768e9),
((.up 120 [118, 116, 56]), 0x1e23b474871)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.up 120 [116, 128, 104]), 0x2023c4748d1),
((.up 120 [116, 128, 56]), 0x2023c474871),
((.up 120 [116, 88, 56]), 0x1e23a458871),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x400788ec1d034058070),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x400788ee1d034058070),
((.low 120 [119, 118, 128, 104, 88, 56]), 0x400788ee1d834058070),
((.low 120 [119, 118, 116, 104, 88, 56]), 0x3c4770ec1d034058070),
((.low 120 [119, 118, 116, 128, 88, 56]), 0x400788ee1d83a058070),
((.low 120 [119, 118, 116, 128, 104, 88]), 0x400788ee1d83a0680b0),
((.up 122 [124, 126, 106]), 0x3f47c8f5),
((.up 122 [124, 126, 90]), 0x1fa3e47a8b5),
((.up 122 [124, 106, 90]), 0x3e47a8b5),
((.up 122 [124, 106, 58]), 0x3e47a875),
((.up 122 [126, 106, 90]), 0x3f47a8b5),
((.up 122 [126, 106, 58]), 0x3f47a875),
((.up 122 [106, 90, 58]), 0x3d45a875),
((.low 122 [121, 124, 126, 114, 90, 58]), 0xfc1f03d45a074),
((.up 123 [124, 127, 107]), 0x1fe3e47b8d7),
((.up 123 [124, 127, 91]), 0x3fc7c8f7),
((.up 123 [124, 107, 91]), 0x3e47b8d7),
((.up 123 [124, 91, 59]), 0x3e47b877),
((.up 123 [127, 107, 91]), 0x3fc7b8d7),
((.up 123 [127, 91, 59]), 0x3fc7b877),
((.up 123 [107, 91, 59]), 0x3dc6b877),
((.low 123 [124, 121, 127, 115, 107, 59]), 0xfe1f03dc6b076),
((.up 124 [123, 122, 116]), 0x1f23dc7a8e9),
((.up 124 [123, 122, 60]), 0x1f23dc7a879),
((.up 124 [123, 128, 108]), 0x2023e47b8d9),
((.up 124 [123, 116, 108]), 0x1f23dc748d9),
((.up 124 [123, 116, 60]), 0x1f23dc74879),
((.up 124 [122, 128, 116]), 0x2023e47a8e9),
((.up 124 [122, 128, 92]), 0x2023e47a8b9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.up 124 [122, 128, 60]), 0x2023e47a879),
((.up 124 [122, 116, 92]), 0x1f23d4748b9),
((.up 124 [122, 116, 60]), 0x1f23d474879),
((.up 124 [128, 116, 108]), 0x2023e4748d9),
((.up 124 [128, 108, 92]), 0x2023e46c8b9),
((.up 124 [128, 108, 60]), 0x2023e46c879),
((.up 124 [116, 108, 92]), 0x1f23a46c8b9),
((.up 124 [116, 108, 60]), 0x1f23a46c879),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x4007c8f41d03605c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x4007c8f61d03605c078),
((.low 124 [123, 122, 116, 108, 92, 60]), 0x3e47b0f41d03605c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x4007c8f61e83605c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x4007c8f61e83a05c078),
((.low 124 [123, 122, 128, 116, 108, 92]), 0x4007c8f61e83a06c0b8),
((.up 125 [126, 127, 109]), 0x1fe3f47d8db),
((.up 125 [126, 127, 93]), 0x1fe3f47d8bb),
((.up 125 [126, 127, 61]), 0x1fe3f47d87b),
((.up 125 [126, 109, 61]), 0x1fa3ec6d87b),
((.up 125 [126, 93, 61]), 0x1fa3ec5d87b),
((.up 125 [127, 109, 61]), 0x1fe3ec6d87b),
((.low 125 [127, 121, 117, 109, 93, 61]), 0xfe1f63685d07a),
((.low 125 [126, 121, 117, 109, 93, 61]), 0xfc1f63685d07a),
((.low 125 [126, 127, 121, 117, 93, 61]), 0xfe1f83ec5d07a),
((.low 125 [126, 127, 121, 117, 109, 61]), 0xfe1f83ec6d07a),
((.cycle [125, 126, 127, 128]), 0x2023fc7e8fb),
((.up 126 [125, 122, 94]), 0x1fa3ec7a8bd),
((.up 126 [125, 110, 94]), 0x1fa3ec6e8bd),
((.up 126 [128, 110, 94]), 0x2023f46e8bd),
((.up 126 [128, 110, 62]), 0x2023f46e87d),
((.up 126 [122, 118, 94]), 0x1fa3d4768bd),
((.up 126 [122, 110, 62]), 0x1fa3d46e87d),
((.up 126 [122, 94, 62]), 0x1fa3d45e87d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.up 126 [118, 110, 94]), 0x1fa3b46e8bd),
((.up 126 [110, 94, 62]), 0x1fa3745e87d),
((.low 126 [128, 122, 118, 110, 94, 62]), 0x4007e8f41d83705e07c),
((.low 126 [125, 128, 118, 110, 94, 62]), 0x4007e8fa1d83705e07c),
((.low 126 [125, 128, 122, 110, 94, 62]), 0x4007e8fa1e83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0x4007e8fa1e83b05e07c),
((.up 127 [123, 111, 63]), 0x1fe3dc6f87f),
((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e),
((.low 127 [128, 125, 119, 111, 95, 63]), 0x4007f8fa1dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e),
((.low 127 [128, 125, 123, 119, 95, 63]), 0x4007f8fa1ec3b85f07e),
((.low 127 [128, 125, 123, 119, 111, 95]), 0x4007f8fa1ec3b86f0be),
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
((.up 128 [126, 120, 64]), 0x2023f478881),
((.up 128 [126, 112, 96]), 0x2023f4708c1),
((.up 128 [124, 120, 112]), 0x2023e4788e1),
((.up 128 [124, 120, 96]), 0x2023e4788c1),
((.up 128 [124, 120, 64]), 0x2023e478881),
((.up 128 [124, 112, 96]), 0x2023e4708c1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.up 128 [124, 96, 64]), 0x2023e460881),
((.up 128 [120, 112, 96]), 0x2023c4708c1),
((.up 128 [120, 112, 64]), 0x2023c470881),
((.low 128 [127, 126, 124, 112, 96, 64]), 0x4047f0fc1f038060080),
((.low 128 [127, 126, 124, 120, 112, 64]), 0x4047f0fc1f03c070080),
((.extra 10 [9, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x1001fe3f87e8fc1f63e87c0f71ec3c0778ee1d639c730e01be3786e0da1b235c6b0d51a834c690cc194),
((.extra 20 [9, 10, 11, 17, 18, 19, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x1001fe3f87e8fc1f63e87c0f71ec3c0778ee1d639c730e01be3786e0da1b235c6b0d41a6348660cb194),
((.extra 35 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e03bc770eb1ce398700df1bc3706d0d91ae3586a8d41a6348660cb194),
((.extra 37 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x1001fe3f87e8fc1f63e87c0f71ec3c0778ee1d639c700df1bc3706d0d91ae3586a8d41a6348660cb194),
((.extra 38 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x1001fe3f87e8fc1f63e87c0f71ec3c0778ee1d6398700df1bc3706d0d91ae3586a8d41a6348660cb194),
((.dbl 9 0), 0xca814),
((.dbl 9 1), 0xca894),
((.dbl 10 0), 0xcb816),
((.dbl 10 1), 0xcb896),
((.dbl 11 0), 0xcc818),
((.dbl 11 1), 0xcc898),
((.dbl 17 0), 0xd2824),
((.dbl 17 1), 0xd28a4),
((.dbl 18 0), 0xd3826),
((.dbl 18 1), 0xd38a6),
((.dbl 19 0), 0xd4828),
((.dbl 20 0), 0xd582a),
((.dbl 20 1), 0xd58aa),
((.dbl 21 0), 0xd682c),
((.dbl 21 1), 0xd68ac),
((.dbl 22 1), 0xd78ae),
((.dbl 24 0), 0xd9832),
((.dbl 24 1), 0xd98b2),
((.dbl 25 0), 0xda834),
((.dbl 25 1), 0xda8b4),
((.dbl 27 0), 0xdc838),
((.dbl 27 1), 0xdc8b8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.dbl 29 0), 0xde83c),
((.dbl 29 1), 0xde8bc),
((.dbl 30 0), 0xdf83e),
((.dbl 30 1), 0xdf8be),
((.dbl 31 0), 0xe0840),
((.dbl 31 1), 0xe08c0),
((.dbl 37 1), 0xe68cc),
((.dbl 38 0), 0xe784e),
((.dbl 42 0), 0xeb856),
((.dbl 42 1), 0xeb8d6),
((.dbl 45 0), 0xee85c),
((.dbl 45 1), 0xee8dc),
((.dbl 46 0), 0xef85e),
((.dbl 47 1), 0xf08e0),
((.dbl 53 0), 0xf686c),
((.dbl 53 1), 0xf68ec),
((.dbl 54 0), 0xf786e),
((.dbl 54 1), 0xf78ee),
((.dbl 55 0), 0xf8870),
((.dbl 55 1), 0xf88f0),
((.dbl 57 0), 0xfa874),
((.dbl 57 1), 0xfa8f4),
((.dbl 58 0), 0xfb876),
((.dbl 58 1), 0xfb8f6),
((.dbl 59 0), 0xfc878),
((.dbl 59 1), 0xfc8f8),
((.dbl 60 0), 0xfd87a),
((.dbl 60 1), 0xfd8fa),
((.dbl 61 0), 0xfe87c),
((.dbl 61 1), 0xfe8fc),
((.dbl 62 0), 0xff87e),
((.dbl 62 1), 0xff8fe)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.dbl 63 0), 0x100880),
((.nth 9 47 55), 0x788e112a1c430815),
((.nth 9 55 59), 0x7c8f112a1e438815),
((.nth 10 31 55), 0x788c112e1c420817),
((.nth 11 19 31), 0x608a913210414819),
((.nth 11 31 42), 0x6b8c113215c20819),
((.nth 11 31 47), 0x708c113218420819),
((.nth 11 31 53), 0x768c11321b420819),
((.nth 11 31 55), 0x788c11321c420819),
((.nth 11 31 57), 0x7a8c11321d420819),
((.nth 11 31 59), 0x7c8c11321e420819),
((.nth 11 31 60), 0x7d8c11321ec20819),
((.nth 11 47 55), 0x788e11321c430819),
((.nth 11 55 59), 0x7c8f11321e438819),
((.nth 18 31 55), 0x788c114e1c420827),
((.nth 18 31 59), 0x7c8c114e1e420827),
((.nth 18 46 57), 0x7a8df14e1d42f827),
((.nth 19 31 47), 0x708c115218420829),
((.nth 19 31 55), 0x788c11521c420829),
((.nth 20 31 60), 0x7d8c11561ec2082b),
((.nth 24 31 55), 0x788c11661c420833),
((.nth 24 31 59), 0x7c8c11661e420833),
((.nth 25 31 55), 0x788c116a1c420835),
((.nth 25 31 59), 0x7c8c116a1e420835),
((.nth 29 31 55), 0x788c117a1c42083d),
((.nth 29 47 55), 0x788e117a1c43083d),
((.nth 29 55 59), 0x7c8f117a1e43883d),
((.nth 30 31 55), 0x788c117e1c42083f),
((.nth 30 55 59), 0x7c8f117e1e43883f),
((.nth 31 42 55), 0x788d71821c42b841),
((.nth 31 45 55), 0x788dd1821c42e841),
((.nth 31 46 55), 0x788df1821c42f841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.nth 31 47 54), 0x778e11821bc30841),
((.nth 31 47 55), 0x788e11821c430841),
((.nth 31 47 59), 0x7c8e11821e430841),
((.nth 31 53 59), 0x7c8ed1821e436841),
((.nth 31 54 59), 0x7c8ef1821e437841),
((.nth 31 55 58), 0x7b8f11821dc38841),
((.nth 31 55 59), 0x7c8f11821e438841),
((.nth 31 55 60), 0x7d8f11821ec38841),
((.nth 31 59 60), 0x7d8f91821ec3c841),
((.nth 37 38 55), 0xf119e3343884f),
((.nth 46 47 55), 0x788e11be1c43085f),
((.nth 47 54 55), 0x788ef1c21c437861),
((.nth 47 55 57), 0x7a8f11c21d438861),
((.nth 47 55 59), 0x7c8f11c21e438861),
((.nth 47 55 60), 0x7d8f11c21ec38861),
((.nth 47 55 61), 0x7e8f11c21f438861),
((.nth 55 59 60), 0x7d8f91e21ec3c871),
((.nth 55 59 62), 0x7f8f91e21fc3c871),
((.pair 11 0 32 1), 0x4c018),
((.pair 19 0 32 1), 0x54028),
((.pair 21 0 32 1), 0x5602c),
((.pair 21 0 55 0), 0x1e02b03802c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 31 0 32 1), 0x60040),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 47 0), 0x70060),
((.pair 32 1 55 0), 0x78070),
((.pair 32 1 59 0), 0x7c078),
((.pair 32 1 61 0), 0x7e07c),
((.pair 32 1 62 0), 0x7f07e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows32 : List C6Projection.Row := [((.pair 38 0 62 0), 0x1fc3383f04e),
((.hole 2), 0x103006),
((.incc true 1 2 2), 0x2a0207),
((.incc true 2 3 4), 0x2ab541),
((.stayc true 3 3), 0x2b5557),
((.incc true 4 4 8), 0x2c056b),
((.stayc true 5 4), 0x2ca581),
((.hole 13), 0x8704e01c),
((.incc true 6 4 13), 0x2d421d),
((.incc true 6 5 13), 0x16aacaa1d),
((.hole 14), 0x8784f01e),
((.stayc true 7 4), 0x2de5a9),
((.stayc true 7 5), 0x2df5ab),
((.incc true 7 6 14), 0x1702d5a1f),
((.incc true 8 5 16), 0x2e95bd),
((.incc true 8 6 16), 0x2ea5bf),
((.incc true 8 7 16), 0x2eb5c1),
((.stayc true 9 5), 0x2f35d3),
((.stayc true 9 6), 0x2f45d5),
((.stayc true 9 7), 0x2f55d7),
((.stayc true 10 5), 0x2fd5e7),
((.stayc true 10 6), 0x2fe5e9),
((.stayc true 10 7), 0x2ff5eb),
((.stayc true 11 5), 0x3075fb),
((.stayc true 11 6), 0x3085fd),
((.stayc true 11 7), 0x3095ff),
((.stayc true 12 5), 0x31160f),
((.stayc true 12 6), 0x312611),
((.stayc true 12 7), 0x313613),
((.stayc true 13 5), 0x31b623),
((.stayc true 13 6), 0x31c625),
((.stayc true 13 7), 0x31d627)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows32OK : C6Projection.checkRows cut rows32 = true := by decide +kernel
private def rows33 : List C6Projection.Row := [((.hole 28), 0x8e85d03a),
((.stayc true 14 6), 0x326639),
((.incc true 14 6 28), 0x19331ba3b),
((.stayc true 14 7), 0x32763b),
((.incc true 14 7 28), 0x193b1ca3b),
((.stayc true 15 6), 0x33064d),
((.stayc true 15 7), 0x33164f),
((.stayc true 16 6), 0x33a661),
((.stayc true 16 7), 0x33b663),
((.stayc true 17 6), 0x344675),
((.stayc true 17 7), 0x345677),
((.stayc true 18 6), 0x34e689),
((.stayc true 18 7), 0x34f68b),
((.stayc true 19 6), 0x35869d),
((.stayc true 19 7), 0x35969f),
((.stayc true 20 6), 0x3626b1),
((.stayc true 20 7), 0x3636b3),
((.stayc true 21 6), 0x36c6c5),
((.stayc true 21 7), 0x36d6c7),
((.hole 44), 0x9686d05a),
((.stayc true 22 7), 0x3776db),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 7), 0x3816ef),
((.incc true 24 8 49), 0x38c703),
((.hole 50), 0x133066),
((.stayc true 25 8), 0x396719),
((.incc true 25 9 50), 0x1cbb8ca67),
((.hole 52), 0x13506a),
((.stayc true 26 9), 0x3a172f),
((.incc true 26 9 52), 0x1d0b96a6b),
((.incc true 26 10 52), 0x397a6b),
((.stayc true 27 9), 0x3ab743)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows33OK : C6Projection.checkRows cut rows33 = true := by decide +kernel
private def rows34 : List C6Projection.Row := [((.hole 56), 0x139072),
((.incc true 28 10 56), 0x3aba73)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rows34OK : C6Projection.checkRows cut rows34 = true := by decide +kernel
private def rows : List C6Projection.Row := (((((rows0 ++ rows1) ++ (rows2 ++ rows3)) ++ ((rows4 ++ rows5) ++ (rows6 ++ rows7))) ++ (((rows8 ++ rows9) ++ (rows10 ++ rows11)) ++ ((rows12 ++ rows13) ++ (rows14 ++ (rows15 ++ rows16))))) ++ ((((rows17 ++ rows18) ++ (rows19 ++ rows20)) ++ ((rows21 ++ rows22) ++ (rows23 ++ (rows24 ++ rows25)))) ++ (((rows26 ++ rows27) ++ (rows28 ++ rows29)) ++ ((rows30 ++ rows31) ++ (rows32 ++ (rows33 ++ rows34))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((((rows0 ++ rows1) ++ (rows2 ++ rows3)) ++ ((rows4 ++ rows5) ++ (rows6 ++ rows7))) ++ (((rows8 ++ rows9) ++ (rows10 ++ rows11)) ++ ((rows12 ++ rows13) ++ (rows14 ++ (rows15 ++ rows16))))) ((((rows17 ++ rows18) ++ (rows19 ++ rows20)) ++ ((rows21 ++ rows22) ++ (rows23 ++ (rows24 ++ rows25)))) ++ (((rows26 ++ rows27) ++ (rows28 ++ rows29)) ++ ((rows30 ++ rows31) ++ (rows32 ++ (rows33 ++ rows34))))) (C6Projection.checkJoin cut (((rows0 ++ rows1) ++ (rows2 ++ rows3)) ++ ((rows4 ++ rows5) ++ (rows6 ++ rows7))) (((rows8 ++ rows9) ++ (rows10 ++ rows11)) ++ ((rows12 ++ rows13) ++ (rows14 ++ (rows15 ++ rows16)))) (C6Projection.checkJoin cut ((rows0 ++ rows1) ++ (rows2 ++ rows3)) ((rows4 ++ rows5) ++ (rows6 ++ rows7)) (C6Projection.checkJoin cut (rows0 ++ rows1) (rows2 ++ rows3) (C6Projection.checkJoin cut rows0 rows1 rows0OK rows1OK) (C6Projection.checkJoin cut rows2 rows3 rows2OK rows3OK)) (C6Projection.checkJoin cut (rows4 ++ rows5) (rows6 ++ rows7) (C6Projection.checkJoin cut rows4 rows5 rows4OK rows5OK) (C6Projection.checkJoin cut rows6 rows7 rows6OK rows7OK))) (C6Projection.checkJoin cut ((rows8 ++ rows9) ++ (rows10 ++ rows11)) ((rows12 ++ rows13) ++ (rows14 ++ (rows15 ++ rows16))) (C6Projection.checkJoin cut (rows8 ++ rows9) (rows10 ++ rows11) (C6Projection.checkJoin cut rows8 rows9 rows8OK rows9OK) (C6Projection.checkJoin cut rows10 rows11 rows10OK rows11OK)) (C6Projection.checkJoin cut (rows12 ++ rows13) (rows14 ++ (rows15 ++ rows16)) (C6Projection.checkJoin cut rows12 rows13 rows12OK rows13OK) (C6Projection.checkJoin cut rows14 (rows15 ++ rows16) rows14OK (C6Projection.checkJoin cut rows15 rows16 rows15OK rows16OK))))) (C6Projection.checkJoin cut (((rows17 ++ rows18) ++ (rows19 ++ rows20)) ++ ((rows21 ++ rows22) ++ (rows23 ++ (rows24 ++ rows25)))) (((rows26 ++ rows27) ++ (rows28 ++ rows29)) ++ ((rows30 ++ rows31) ++ (rows32 ++ (rows33 ++ rows34)))) (C6Projection.checkJoin cut ((rows17 ++ rows18) ++ (rows19 ++ rows20)) ((rows21 ++ rows22) ++ (rows23 ++ (rows24 ++ rows25))) (C6Projection.checkJoin cut (rows17 ++ rows18) (rows19 ++ rows20) (C6Projection.checkJoin cut rows17 rows18 rows17OK rows18OK) (C6Projection.checkJoin cut rows19 rows20 rows19OK rows20OK)) (C6Projection.checkJoin cut (rows21 ++ rows22) (rows23 ++ (rows24 ++ rows25)) (C6Projection.checkJoin cut rows21 rows22 rows21OK rows22OK) (C6Projection.checkJoin cut rows23 (rows24 ++ rows25) rows23OK (C6Projection.checkJoin cut rows24 rows25 rows24OK rows25OK)))) (C6Projection.checkJoin cut ((rows26 ++ rows27) ++ (rows28 ++ rows29)) ((rows30 ++ rows31) ++ (rows32 ++ (rows33 ++ rows34))) (C6Projection.checkJoin cut (rows26 ++ rows27) (rows28 ++ rows29) (C6Projection.checkJoin cut rows26 rows27 rows26OK rows27OK) (C6Projection.checkJoin cut rows28 rows29 rows28OK rows29OK)) (C6Projection.checkJoin cut (rows30 ++ rows31) (rows32 ++ (rows33 ++ rows34)) (C6Projection.checkJoin cut rows30 rows31 rows30OK rows31OK) (C6Projection.checkJoin cut rows32 (rows33 ++ rows34) rows32OK (C6Projection.checkJoin cut rows33 rows34 rows33OK rows34OK))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h27 m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  intro h4 h38 h44 h52 h97 h100 h164
  have m27 : Higher.Six.model (C6Projection.ofZ z) d' w' 27 = false := Bool.eq_false_iff.mpr (fun e => h27 ((C6Projection.modelSeenZ z d' w' 27 (by decide)).mp e))
  have m4 : Higher.Six.model (C6Projection.ofZ z) d' w' 4 = false := Bool.eq_false_iff.mpr (fun e => h4 ((C6Projection.modelSeenZ z d' w' 4 (by decide)).mp e))
  have m38 : Higher.Six.model (C6Projection.ofZ z) d' w' 38 = true := (C6Projection.modelSeenZ z d' w' 38 (by decide)).mpr h38
  have m44 : Higher.Six.model (C6Projection.ofZ z) d' w' 44 = false := Bool.eq_false_iff.mpr (fun e => h44 ((C6Projection.modelSeenZ z d' w' 44 (by decide)).mp e))
  have m52 : Higher.Six.model (C6Projection.ofZ z) d' w' 52 = false := Bool.eq_false_iff.mpr (fun e => h52 ((C6Projection.modelSeenZ z d' w' 52 (by decide)).mp e))
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  have m100 : Higher.Six.model (C6Projection.ofZ z) d' w' 100 = false := Bool.eq_false_iff.mpr (fun e => h100 ((C6Projection.modelSeenZ z d' w' 100 (by decide)).mp e))
  have m164 : Higher.Six.model (C6Projection.ofZ z) d' w' 164 = false := Bool.eq_false_iff.mpr (fun e => h164 ((C6Projection.modelEnd164 z d' w').mp e))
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
  have m67 : Higher.Six.model (C6Projection.ofZ z) d' w' 67 = false := by simpa using C6Projection.satPow u10
  have u11 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule11.val 0x8000000000000000800000000000000000000000000000008) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule11 unitGood11)
    intro k hk
    change (0x8000000000000000800000000000000000000000000000008 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000800000000000000000000000000000008 : Nat) = (2^3) ||| ((2^131) ||| ((2^195))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m1,m65,m97]
  rw [unitPrune11] at u11
  have m69 : Higher.Six.model (C6Projection.ofZ z) d' w' 69 = false := by simpa using C6Projection.satPow u11
  have u12 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule12.val 0x8000000000000000800000000000000000000000000000008) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule12 unitGood12)
    intro k hk
    change (0x8000000000000000800000000000000000000000000000008 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000800000000000000000000000000000008 : Nat) = (2^3) ||| ((2^131) ||| ((2^195))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m1,m65,m97]
  rw [unitPrune12] at u12
  have m73 : Higher.Six.model (C6Projection.ofZ z) d' w' 73 = false := by simpa using C6Projection.satPow u12
  have u13 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule13.val 0x8000000000000000800000000000000000000000000000008) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule13 unitGood13)
    intro k hk
    change (0x8000000000000000800000000000000000000000000000008 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000800000000000000000000000000000008 : Nat) = (2^3) ||| ((2^131) ||| ((2^195))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m1,m65,m97]
  rw [unitPrune13] at u13
  have m81 : Higher.Six.model (C6Projection.ofZ z) d' w' 81 = false := by simpa using C6Projection.satPow u13
  have u14 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule14.val 0x800000008000000000000000800000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule14 unitGood14)
    intro k hk
    change (0x800000008000000000000000800000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000800000000000000000000000000000000 : Nat) = (2^131) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m65,m97,m113]
  rw [unitPrune14] at u14
  have m98 : Higher.Six.model (C6Projection.ofZ z) d' w' 98 = false := by simpa using C6Projection.satPow u14
  have u15 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule15.val 0x800000008000000000000000800000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule15 unitGood15)
    intro k hk
    change (0x800000008000000000000000800000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000800000000000000000000000000000000 : Nat) = (2^131) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m65,m97,m113]
  rw [unitPrune15] at u15
  have m99 : Higher.Six.model (C6Projection.ofZ z) d' w' 99 = false := by simpa using C6Projection.satPow u15
  have u16 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule16.val 0x800000008000000000000000800000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule16 unitGood16)
    intro k hk
    change (0x800000008000000000000000800000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000800000000000000000000000000000000 : Nat) = (2^131) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m65,m97,m113]
  rw [unitPrune16] at u16
  have m101 : Higher.Six.model (C6Projection.ofZ z) d' w' 101 = false := by simpa using C6Projection.satPow u16
  have u17 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule17.val 0x800000008000000000000000800000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule17 unitGood17)
    intro k hk
    change (0x800000008000000000000000800000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000800000000000000000000000000000000 : Nat) = (2^131) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m65,m97,m113]
  rw [unitPrune17] at u17
  have m105 : Higher.Six.model (C6Projection.ofZ z) d' w' 105 = false := by simpa using C6Projection.satPow u17
  have u18 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule18.val 0x800000008000000000000000000000008000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule18 unitGood18)
    intro k hk
    change (0x800000008000000000000000000000008000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000000000008000000000000000000000000 : Nat) = (2^99) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m49,m97,m113]
  rw [unitPrune18] at u18
  have m114 : Higher.Six.model (C6Projection.ofZ z) d' w' 114 = false := by simpa using C6Projection.satPow u18
  have u19 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule19.val 0x800000008000000000000000000000008000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule19 unitGood19)
    intro k hk
    change (0x800000008000000000000000000000008000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000000000008000000000000000000000000 : Nat) = (2^99) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m49,m97,m113]
  rw [unitPrune19] at u19
  have m115 : Higher.Six.model (C6Projection.ofZ z) d' w' 115 = false := by simpa using C6Projection.satPow u19
  have u20 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule20.val 0x800000008000000000000000000000008000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule20 unitGood20)
    intro k hk
    change (0x800000008000000000000000000000008000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000000000008000000000000000000000000 : Nat) = (2^99) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m49,m97,m113]
  rw [unitPrune20] at u20
  have m117 : Higher.Six.model (C6Projection.ofZ z) d' w' 117 = false := by simpa using C6Projection.satPow u20
  have u21 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule21.val 0x800000008000000000000000000000008000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule21 unitGood21)
    intro k hk
    change (0x800000008000000000000000000000008000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000008000000000000000000000008000000000000000000000000 : Nat) = (2^99) ||| ((2^195) ||| ((2^227))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m49,m97,m113]
  rw [unitPrune21] at u21
  have m121 : Higher.Six.model (C6Projection.ofZ z) d' w' 121 = false := by simpa using C6Projection.satPow u21
  have u22 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule22.val 0x40000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule22 unitGood22)
    intro k hk
    change (0x40000000000000 : Nat).testBit k = true at hk
    rw [show (0x40000000000000 : Nat) = (2^54) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m27]
  rw [unitPrune22] at u22
  have m219 : Higher.Six.model (C6Projection.ofZ z) d' w' 219 = false := by simpa using C6Projection.satPow u22
  have u23 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule23.val 0x10000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule23 unitGood23)
    intro k hk
    change (0x10000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x10000000000000000000000000000000000000000000000000 : Nat) = (2^196) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m98]
  rw [unitPrune23] at u23
  have m226 : Higher.Six.model (C6Projection.ofZ z) d' w' 226 = false := by simpa using C6Projection.satPow u23
  have u24 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule24.val 0x40000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule24 unitGood24)
    intro k hk
    change (0x40000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x40000000000000000000000000000000000000000000000000 : Nat) = (2^198) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m99]
  rw [unitPrune24] at u24
  have m227 : Higher.Six.model (C6Projection.ofZ z) d' w' 227 = false := by simpa using C6Projection.satPow u24
  have u25 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule25.val 0x100000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule25 unitGood25)
    intro k hk
    change (0x100000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x100000000000000000000000000000000000000000000000000 : Nat) = (2^200) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m100]
  rw [unitPrune25] at u25
  have m228 : Higher.Six.model (C6Projection.ofZ z) d' w' 228 = false := by simpa using C6Projection.satPow u25
  have u26 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule26.val 0x400000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule26 unitGood26)
    intro k hk
    change (0x400000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x400000000000000000000000000000000000000000000000000 : Nat) = (2^202) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m101]
  rw [unitPrune26] at u26
  have m229 : Higher.Six.model (C6Projection.ofZ z) d' w' 229 = false := by simpa using C6Projection.satPow u26
  have u27 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule27.val 0x40000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule27 unitGood27)
    intro k hk
    change (0x40000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x40000000000000000000000000000000000000000000000000000 : Nat) = (2^210) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m105]
  rw [unitPrune27] at u27
  have m233 : Higher.Six.model (C6Projection.ofZ z) d' w' 233 = false := by simpa using C6Projection.satPow u27
  have u28 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule28.val 0x10000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule28 unitGood28)
    intro k hk
    change (0x10000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x10000000000000000000000 : Nat) = (2^88) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m44]
  rw [unitPrune28] at u28
  have m236 : Higher.Six.model (C6Projection.ofZ z) d' w' 236 = false := by simpa using C6Projection.satPow u28
  have u29 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule29.val 0x100000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule29 unitGood29)
    intro k hk
    change (0x100000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x100000000000000000000000000 : Nat) = (2^104) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m52]
  rw [unitPrune29] at u29
  have m244 : Higher.Six.model (C6Projection.ofZ z) d' w' 244 = false := by simpa using C6Projection.satPow u29
  have u30 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule30.val 0x8000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule30 unitGood30)
    intro k hk
    change (0x8000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000000000000000000000000000000000000 : Nat) = (2^195) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m97]
  rw [unitPrune30] at u30
  have m5 : Higher.Six.model (C6Projection.ofZ z) d' w' 5 = false := by simpa using C6Projection.satPow u30
  have u31 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule31.val 0x8000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule31 unitGood31)
    intro k hk
    change (0x8000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000000000000000000000000000000000000 : Nat) = (2^195) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m97]
  rw [unitPrune31] at u31
  have m9 : Higher.Six.model (C6Projection.ofZ z) d' w' 9 = false := by simpa using C6Projection.satPow u31
  have u32 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule32.val 0x8000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule32 unitGood32)
    intro k hk
    change (0x8000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000000000000000000000000000000000000 : Nat) = (2^195) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m97]
  rw [unitPrune32] at u32
  have m17 : Higher.Six.model (C6Projection.ofZ z) d' w' 17 = false := by simpa using C6Projection.satPow u32
  have u33 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule33.val 0x8000000000000000000000000000000000040000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule33 unitGood33)
    intro k hk
    change (0x8000000000000000000000000000000000040000000000000 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000000000000000000000040000000000000 : Nat) = (2^54) ||| ((2^195)) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl <;> simp [m27,m97]
  rw [unitPrune33] at u33
  have m91 : Higher.Six.model (C6Projection.ofZ z) d' w' 91 = true := by simpa using C6Projection.satPow u33
  have u34 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule34.val 0x108000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule34 unitGood34)
    intro k hk
    change (0x108000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x108000000000000000000000000000000000000000000000000 : Nat) = (2^195) ||| ((2^200)) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl <;> simp [m97,m100]
  rw [unitPrune34] at u34
  have m36 : Higher.Six.model (C6Projection.ofZ z) d' w' 36 = true := by simpa using C6Projection.satPow u34
  have u35 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule35.val 0x40000000000000000000000000000000400) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule35 unitGood35)
    intro k hk
    change (0x40000000000000000000000000000000400 : Nat).testBit k = true at hk
    rw [show (0x40000000000000000000000000000000400 : Nat) = (2^10) ||| ((2^138)) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl <;> simp [m5,m69]
  rw [unitPrune35] at u35
  have m261 : Higher.Six.model (C6Projection.ofZ z) d' w' 261 = true := by simpa using C6Projection.satPow u35
  have u36 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule36.val 0x4000000000000000000000000000000040000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule36 unitGood36)
    intro k hk
    change (0x4000000000000000000000000000000040000 : Nat).testBit k = true at hk
    rw [show (0x4000000000000000000000000000000040000 : Nat) = (2^18) ||| ((2^146)) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl <;> simp [m9,m73]
  rw [unitPrune36] at u36
  have m265 : Higher.Six.model (C6Projection.ofZ z) d' w' 265 = true := by simpa using C6Projection.satPow u36
  have u37 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule37.val 0x40000000000000000000000000000000400000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule37 unitGood37)
    intro k hk
    change (0x40000000000000000000000000000000400000000 : Nat).testBit k = true at hk
    rw [show (0x40000000000000000000000000000000400000000 : Nat) = (2^34) ||| ((2^162)) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl <;> simp [m17,m81]
  rw [unitPrune37] at u37
  have m273 : Higher.Six.model (C6Projection.ofZ z) d' w' 273 = true := by simpa using C6Projection.satPow u37
  have u38 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule38.val 0x0) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule38 unitGood38)
    intro k hk
    simp at hk
  rw [unitPrune38] at u38
  have m980 : Higher.Six.model (C6Projection.ofZ z) d' w' 980 = false := by simpa using C6Projection.satPow u38
  have u39 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule39.val 0x22000000000000020000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule39 unitGood39)
    intro k hk
    change (0x22000000000000020000 : Nat).testBit k = true at hk
    rw [show (0x22000000000000020000 : Nat) = (2^17) ||| ((2^73) ||| ((2^77))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m8,m36,m38]
  rw [unitPrune39] at u39
  have m40 : Higher.Six.model (C6Projection.ofZ z) d' w' 40 = false := by simpa using C6Projection.satPow u39
  have u40 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule40.val 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule40 unitGood40)
    intro k hk
    change (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1960) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m980]
  rw [unitPrune40] at u40
  have m970 : Higher.Six.model (C6Projection.ofZ z) d' w' 970 = false := by simpa using C6Projection.satPow u40
  have u41 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule41.val 0x10000000000000000000000000000000100000000000000000000000100010102000000000000000100) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule41 unitGood41)
    intro k hk
    change (0x10000000000000000000000000000000100000000000000000000000100010102000000000000000100 : Nat).testBit k = true at hk
    rw [show (0x10000000000000000000000000000000100000000000000000000000100010102000000000000000100 : Nat) = (2^8) ||| ((2^73) ||| ((2^80) ||| ((2^88) ||| ((2^104) ||| ((2^200) ||| ((2^328))))))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [m4,m36,m40,m44,m52,m100,m164]
  rw [unitPrune41] at u41
  have m34 : Higher.Six.model (C6Projection.ofZ z) d' w' 34 = true := by simpa using C6Projection.satPow u41
  have u42 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule42.val 0x10000000000000000000000000000000100000000000000000000000100010102000000000000000100) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule42 unitGood42)
    intro k hk
    change (0x10000000000000000000000000000000100000000000000000000000100010102000000000000000100 : Nat).testBit k = true at hk
    rw [show (0x10000000000000000000000000000000100000000000000000000000100010102000000000000000100 : Nat) = (2^8) ||| ((2^73) ||| ((2^80) ||| ((2^88) ||| ((2^104) ||| ((2^200) ||| ((2^328))))))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [m4,m36,m40,m44,m52,m100,m164]
  rw [unitPrune42] at u42
  have m35 : Higher.Six.model (C6Projection.ofZ z) d' w' 35 = true := by simpa using C6Projection.satPow u42
  have u43 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule43.val 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule43 unitGood43)
    intro k hk
    change (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1940) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m970]
  rw [unitPrune43] at u43
  have m960 : Higher.Six.model (C6Projection.ofZ z) d' w' 960 = false := by simpa using C6Projection.satPow u43
  have u44 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule44.val 0x22200000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule44 unitGood44)
    intro k hk
    change (0x22200000000000000000 : Nat).testBit k = true at hk
    rw [show (0x22200000000000000000 : Nat) = (2^69) ||| ((2^73) ||| ((2^77))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m34,m36,m38]
  rw [unitPrune44] at u44
  have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = false := by simpa using C6Projection.satPow u44
  have u45 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule45.val 0x22200000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule45 unitGood45)
    intro k hk
    change (0x22200000000000000000 : Nat).testBit k = true at hk
    rw [show (0x22200000000000000000 : Nat) = (2^69) ||| ((2^73) ||| ((2^77))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m34,m36,m38]
  rw [unitPrune45] at u45
  have m50 : Higher.Six.model (C6Projection.ofZ z) d' w' 50 = false := by simpa using C6Projection.satPow u45
  have u46 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule46.val 0x22200000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule46 unitGood46)
    intro k hk
    change (0x22200000000000000000 : Nat).testBit k = true at hk
    rw [show (0x22200000000000000000 : Nat) = (2^69) ||| ((2^73) ||| ((2^77))) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl|rfl <;> simp [m34,m36,m38]
  rw [unitPrune46] at u46
  have m2 : Higher.Six.model (C6Projection.ofZ z) d' w' 2 = false := by simpa using C6Projection.satPow u46
  have u47 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule47.val 0x1000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule47 unitGood47)
    intro k hk
    change (0x1000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x1000000000000000000000 : Nat) = (2^84) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m42]
  rw [unitPrune47] at u47
  have m234 : Higher.Six.model (C6Projection.ofZ z) d' w' 234 = false := by simpa using C6Projection.satPow u47
  have u48 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule48.val 0x8000000000000000000000000001000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule48 unitGood48)
    intro k hk
    change (0x8000000000000000000000000001000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000000000000001000000000000000000000 : Nat) = (2^84) ||| ((2^195)) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl <;> simp [m42,m97]
  rw [unitPrune48] at u48
  have m106 : Higher.Six.model (C6Projection.ofZ z) d' w' 106 = true := by simpa using C6Projection.satPow u48
  have u49 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule49.val 0x1000000000000000000000000000000010) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule49 unitGood49)
    intro k hk
    change (0x1000000000000000000000000000000010 : Nat).testBit k = true at hk
    rw [show (0x1000000000000000000000000000000010 : Nat) = (2^4) ||| ((2^132)) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl <;> simp [m2,m66]
  rw [unitPrune49] at u49
  have m258 : Higher.Six.model (C6Projection.ofZ z) d' w' 258 = true := by simpa using C6Projection.satPow u49
  have u50 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule50.val 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule50 unitGood50)
    intro k hk
    change (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^517) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m258]
  rw [unitPrune50] at u50
  have m661 : Higher.Six.model (C6Projection.ofZ z) d' w' 661 = true := by simpa using C6Projection.satPow u50
  have u51 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule51.val 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule51 unitGood51)
    intro k hk
    change (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1323) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m661]
  rw [unitPrune51] at u51
  have m671 : Higher.Six.model (C6Projection.ofZ z) d' w' 671 = true := by simpa using C6Projection.satPow u51
  have u52 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule52.val 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule52 unitGood52)
    intro k hk
    change (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^523) ||| ((2^1343)) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl <;> simp [m261,m671]
  rw [unitPrune52] at u52
  have m682 : Higher.Six.model (C6Projection.ofZ z) d' w' 682 = true := by simpa using C6Projection.satPow u52
  have u53 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule53.val 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule53 unitGood53)
    intro k hk
    change (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1365) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m682]
  rw [unitPrune53] at u53
  have m692 : Higher.Six.model (C6Projection.ofZ z) d' w' 692 = true := by simpa using C6Projection.satPow u53
  have u54 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule54.val 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule54 unitGood54)
    intro k hk
    change (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^531) ||| ((2^1385)) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl <;> simp [m265,m692]
  rw [unitPrune54] at u54
  have m703 : Higher.Six.model (C6Projection.ofZ z) d' w' 703 = true := by simpa using C6Projection.satPow u54
  have u55 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule55.val 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule55 unitGood55)
    intro k hk
    change (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1407) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m703]
  rw [unitPrune55] at u55
  have m713 : Higher.Six.model (C6Projection.ofZ z) d' w' 713 = true := by simpa using C6Projection.satPow u55
  have u56 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule56.val 0x1000000000000000000000000000000010000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule56 unitGood56)
    intro k hk
    change (0x1000000000000000000000000000000010000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x1000000000000000000000000000000010000000000000000000000000 : Nat) = (2^100) ||| ((2^228)) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl|rfl <;> simp [m50,m114]
  rw [unitPrune56] at u56
  have m306 : Higher.Six.model (C6Projection.ofZ z) d' w' 306 = true := by simpa using C6Projection.satPow u56
  have u57 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule57.val 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule57 unitGood57)
    intro k hk
    change (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1920) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m960]
  rw [unitPrune57] at u57
  have m950 : Higher.Six.model (C6Projection.ofZ z) d' w' 950 = false := by simpa using C6Projection.satPow u57
  have u58 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule58.val 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule58 unitGood58)
    intro k hk
    change (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1900) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m950]
  rw [unitPrune58] at u58
  have m940 : Higher.Six.model (C6Projection.ofZ z) d' w' 940 = false := by simpa using C6Projection.satPow u58
  have u59 : Replay.Sat (Higher.Six.model (C6Projection.ofZ z) d' w') (C6Projection.prune unitRule59.val 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    apply C6Projection.pruneSound (DonorSeed.Rule.sound hs hc sub (by decide) (by decide) rfl unitRule59 unitGood59)
    intro k hk
    change (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat).testBit k = true at hk
    rw [show (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = (2^1880) by decide +kernel] at hk
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
    rcases hk with rfl <;> simp [m940]
  rw [unitPrune59] at u59
  have m930 : Higher.Six.model (C6Projection.ofZ z) d' w' 930 = false := by simpa using C6Projection.satPow u59
  apply C6R7OldProjected.close hs hc sub
  intro k hk
  change (0x10000100001000010000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800008000020000200000800008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000080008082000000100011405500040000000000000000000000000010000000000000000000004045800240558008000040806045800000118011122a40040000408060518 : Nat).testBit k = true at hk
  rw [show (0x10000100001000010000100001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800008000020000200000800008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000080008082000000100011405500040000000000000000000000000010000000000000000000004045800240558008000040806045800000118011122a40040000408060518 : Nat) = (2^3) ||| ((2^4) ||| ((2^8) ||| ((2^10) ||| ((2^17) ||| ((2^18) ||| ((2^27) ||| ((2^34) ||| ((2^54) ||| ((2^66) ||| ((2^69) ||| ((2^71) ||| ((2^73) ||| ((2^77) ||| ((2^80) ||| ((2^84) ||| ((2^88) ||| ((2^99) ||| ((2^100) ||| ((2^104) ||| ((2^131) ||| ((2^132) ||| ((2^134) ||| ((2^138) ||| ((2^145) ||| ((2^146) ||| ((2^155) ||| ((2^162) ||| ((2^183) ||| ((2^195) ||| ((2^196) ||| ((2^198) ||| ((2^200) ||| ((2^202) ||| ((2^210) ||| ((2^213) ||| ((2^227) ||| ((2^228) ||| ((2^230) ||| ((2^234) ||| ((2^242) ||| ((2^328) ||| ((2^438) ||| ((2^452) ||| ((2^454) ||| ((2^456) ||| ((2^458) ||| ((2^466) ||| ((2^468) ||| ((2^472) ||| ((2^488) ||| ((2^517) ||| ((2^523) ||| ((2^531) ||| ((2^547) ||| ((2^613) ||| ((2^1323) ||| ((2^1343) ||| ((2^1365) ||| ((2^1385) ||| ((2^1407) ||| ((2^1427) ||| ((2^1860) ||| ((2^1880) ||| ((2^1900) ||| ((2^1920) ||| ((2^1940) ||| ((2^1960)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [m1,m2,m4,m5,m8,m9,m13,m17,m27,m33,m34,m35,m36,m38,m40,m42,m44,m49,m50,m52,m65,m66,m67,m69,m72,m73,m77,m81,m91,m97,m98,m99,m100,m101,m105,m106,m113,m114,m115,m117,m121,m164,m219,m226,m227,m228,m229,m233,m234,m236,m244,m258,m261,m265,m273,m306,m661,m671,m682,m692,m703,m713,m930,m940,m950,m960,m970,m980]
