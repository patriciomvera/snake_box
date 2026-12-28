import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3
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
def rootWords : List Nat := [0x81006,0x1680d,0x4680d,0xbc0f80f,0x13c0f80f,0x13c1780f,0x1080f,0x1880f,0x1080d,0x1880d,0x18821,0x1100600800700c,0x50821,0x58831,0x6a0740c815,0x12a0d40c815,0x1141280d00e015,0x8a903,0x7c0c817,0x640b807,0x15c0c817,0x25c0c817,0x25c2b817,0xe40c817,0x1320640b815,0x8c0980700800c814,0x8c0980700800c816,0x8c0980700640b014,0x8c0980400640b014,0x4604c0380400640b014,0x8c0380400640b014,0x8c911,0x2d81d,0x2d83b,0x11a0b40e80f01c,0x4e81d,0x4f81f,0x5d83b,0x6d85b,0x8d903,0x740a80d,0xf40e815,0x1740e815,0x2382702e03c0400740a00c,0x23c2782f03e04007c0b00e,0x840f819,0x1041081f,0x1841081f,0x840e819,0x1041081d,0x1841081d,0x10410819,0x18410819,0x18420821,0x6a0b414825,0x14a0d414825,0x14a0d416825,0x1241480b014025,0x92903,0xbc14827,0xa413807,0x19c14827,0x29c14827,0x29c17827,0x19c13807,0x4985306605c0a013806,0x93903,0x1520c414825,0x940a80700c014824,0x940a80700c014826,0x940a80600a413024,0x4a0540380600a413024,0x940380600a413024,0x94911,0x94919,0x950aa0d40e81602b,0x9591b,0xda0b41580d,0x2582b03603c0600b41200c,0x2582b03603c0600b41500c,0x96919,0x96929,0x25c2b83703e05e0a81300e,0x25c2b83703e0600bc1300e,0x25c2b83703e0600bc1500e,0x97919,0x97929,0xc41782d,0xc417829,0x1041882f,0x1c41882f,0xc416829,0x1041882d,0x1c41882d,0x10418829,0x1c418829,0x1c420831,0xec1a833,0x1cc1a833,0xe41a833,0x7a0d419815,0xea0f41a833,0x6a0cc12815,0xea0d419825,0xea0f41c835,0x7a0d412815,0xea0f41a825,0xea0f41a815,0x16a1d41e835,0xea0d412815,0x16a1d41a825,0x16a1d41a815,0x2682d03a03c0700d412014,0x2682d03a03c06a0c812014,0x2682d03a03c0700d419014,0x2682d03a03c0700d419024,0xfa1d41e835,0x9a919,0x9a929,0x2dc1f839,0xfc19827,0xfc19817,0x1dc1f833,0x2dc1f833,0x1dc19827,0x2dc19817,0xfc13817,0x1dc1f827,0x2dc1f827,0x1dc1f817,0x2dc1f817,0x2dc3b83f,0x1dc13817,0x2dc3b827,0x4d85b07607c0c813016,0x4d85b07607c0e013016,0x4d85b07607c0e019016,0x4d85b03e0700c813016,0x1fc3b83f,0x9b919,0x9b929,0x1041c835,0xe41a829,0xe41a819,0x1e41c835,0x2e41c835,0x1041c819,0x1e420839,0xe414819,0x1e41c829,0x1e41c819,0x2e41c819,0x2e43c839,0xf20e41a829,0xf21041c829,0xf41d82b,0x1ec1e83b,0xfa1041e83b,0x7a0ec1a82d,0xfa0f41d835,0x820f41a82d,0xfa1041e835,0x17a1041e835,0xfa1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0xfa0f41a81d,0x17a1f41e835,0x1021f42083d,0x1822f42083d,0x1041f83b,0x1041f82f,0x1041f81f,0x1fc2083f,0x2fc2083f,0x1fc1f82f,0x1fc1f81f,0x2fc3f83f,0x1822fc2083f,0x1821041f83d,0x1821041f821,0x1821041e821,0x280300400410780e018020,0x2803004004107c0e018020,0x2803004004107c0f01c020,0x2803004004107c0f01c030,0x2803002083e0780e018020,0x2802002083e0780e018020,0xa0919,0xa0929,0xa092d,0xa0935,0xa0937,0x2b84f,0x3384f,0x27807,0x33857,0x2b807,0x33807,0x1460cc15827006,0xa3903,0x16c2784b,0x14a0d41682704b,0xa591b,0x3684b,0x3685d,0x2e80d,0x1b42e80d,0xa60cc0d81702500c,0xa6929,0x17c2784b,0x1bc2f84f,0x17c2780f,0x33c2f84f,0xde17c2780f,0x5386706e0bc13c2500e,0xe616c2b853,0x2a41c82d053,0x2a41682b053,0xa9903,0x35c2f857,0x35c3b857,0x35c2b817,0x5586b0760bc15c29016,0x1be35c2f857,0xab919,0xab929,0xab941,0x17c2e85b,0x16c2984b,0x1ec2d853,0x1ec2d84b,0x1f43085d,0x1842e81d,0x3743085d,0x3743e85d,0x1021f43085d,0xc217c2b84f,0xfe1842f857,0x1be1842f857,0xfe1842f84f,0x1be1842f84f,0xfe1842f81f,0x1be1fc3085f,0xfe17c2b84f,0x1be1fc2f857,0x1be1fc2f84f,0x2bc3783f05f0b41582701e,0x1021fc3085f,0x1c237c3085f,0xaf903,0x1c21842f85d,0xb00e01001842e020,0xb00e01001842f020,0x580700800c21782e020,0x580700800c21782e020,0xb00e00c21782e020,0xb00e01001842f05c,0xb00800c21782e020,0xb0919,0xb091d,0xb091f,0xb0929,0xb092f,0xb0935,0xb0937,0xb0941,0xb094f,0xb0957,0x35867,0x39867,0x3986b,0x2c41c835066,0xb1903,0xb191b,0xb1953,0x37867,0x1bc33827,0x33827,0x1bc3686b,0x1ec3786b,0x1ec3584b,0x1ac2582b,0x5a83d06e0d81ac2502a,0x1f43686b,0x1f43886d,0xfa1c43682d,0x1c43682d,0x3b43886d,0x1f43682d,0x3b43e86d,0x3b43682d,0xfe1c437867,0xfe1c43784f,0xfe1c43782f,0x1de1fc3886f,0xe21bc2782f,0x1de1c43784f,0xfe1bc3584f,0xfe1bc3582f,0xfe1bc3384f,0xfe1bc3382f,0xfe1bc2782f,0x1de1fc3784f,0x1de1fc3782f,0x1021fc3886f,0x1e23bc3886f,0xe21bc36831,0xb80f01001c436030,0xb80f01001c437030,0x5c0780800e21b836030,0xb80f00e21b836030,0xb80f01001c43706c,0xb80800e21b836030,0xb8919,0xb8929,0xb892d,0xb892f,0xb8935,0xb8937,0xb8941,0xb894d,0xb894f,0xb8961,0x1d439853,0x5c83d0760e81cc29032,0xf21d439835,0xfa1d439835,0xfa1e43a835,0x1ea1f43c875,0x1ea1e43a835,0x1ea1f43a835,0xba0f40f81d439034,0x1021f43c875,0xba903,0x1e43b873,0x1fc3c877,0x1e43b867,0x1e43b857,0x3dc3c877,0x1fc3b873,0x1fc3b867,0x1fc3b857,0x3dc3f877,0x3dc3b857,0xbc0f81001e43a038,0xbc0f81001e43b038,0xbc0f80f21d83a038,0x5e07c0800f21d83a038,0x5e07c0800f21d83a038,0xbc0f81001e43b074,0xbc0800f21d83a038,0xbc911,0xbc919,0xbc91f,0xbc929,0xbc935,0xbc937,0xbc941,0xbc94d,0xbc94f,0xbc957,0xbc961,0xbc96b,0xbc971,0xbc973,0xfe1f43d873,0xfe1f43d86b,0xfe1f43d85b,0xfe1f43d83b,0x1f61fc3e87b,0x1f61fc3d86b,0x1f61fc3d83b,0xfa1ec3a86d,0xfa1ec3a85d,0xfa1ec3a83d,0x2f83f04007d0e81b02e03c,0x2f83f04007d0f41b02e03c,0x2f83f04007d0f41d02e03c,0x2f83f04007d0f41d03605c,0xbe919,0xbe929,0xbe935,0xbe937,0xbe941,0xbe94d,0xbe961,0xbe971,0xbe979,0xfe1ec3b86f,0xfe1ec3b85f,0xfe1ec3785f,0xfe1ec2f83f,0x2fc3f83f87a0ec1b82f03e,0x2fc3f84007f0ec1b82f03e,0x2fc3f84007f0f41b82f03e,0x2fc3f84007f0f41d82f03e,0x2fc3f84007f0f41d83703e,0x2fc3f84007f0f41d83705e,0xbf919,0xbf929,0xbf935,0xbf937,0xbf941,0xbf961,0xbf971,0xbf979,0xbf97d,0x1021fc3e879,0x1021fc3e871,0x1021fc3e861,0x1021fc3e841,0x1021fc3c871,0x1021fc3c861,0x1021fc3c841,0x1021fc38861,0x1021fc38841,0x1021fc30841,0x1021f43c871,0x1021f43c861,0x1021f43c841,0x1021f438861,0x1021f438841,0x1021f430841,0x2022043e861,0x1021e438861,0x1021e438841,0x2022043c871,0x1021e430841,0x2022043c861,0x1021c430841,0x20220438861,0x20220430841,0x2a44c889,0x2b44e88d,0x3345688d,0xcc1582704680c,0x2bc4f88f,0x33c4f88f,0x33c5788f,0x4788d,0x47889,0x5088f,0x5888f,0x6888f,0x46889,0x5088d,0x6888d,0x50889,0x58889,0x68889,0x588a1,0x688a1,0x688b1,0x680b014023846088,0x2744c895,0x2d44c895,0x2644a815,0x2d44e895,0x2d44a815,0xb41382604a814,0x3644c895,0x3d45a895,0x1ae27c4c897,0x1ae2dc4c897,0x1ae2644b817,0xd616c2784b816,0xb613c2604b816,0x1ee35c5b897,0x13225c4a889,0x1722644b895,0x13225c4a819,0x1722644b889,0x13225c44819,0x1722644b819,0x1422644a819,0x13225444819,0x1722644a819,0x1b22844c819,0x1b22e44c819,0x3605c0a013225044018,0x3605c0a013225844018,0x3605c0a01322584a018,0x2e05009912c25044018,0x3605c0a01322584a088,0x4f89d,0x5d89d,0x6d89d,0x5d89f,0x6d89f,0x6d8bb,0x1b42e84f09c,0x2844e895,0x2744a88d,0x2f44e895,0x3744e895,0x3745e89d,0x3705e0a013a2504601c,0x2844f897,0x27c4b88f,0x2fc4f897,0x37c4f897,0x2fc4f88f,0x37c4f88f,0x37c5f89f,0x3785f0a013e2584701e,0x3045089f,0x3845089f,0x3045089d,0x3845089d,0x30450899,0x38450899,0x384608a1,0x16a2b4548a5,0x15a2a452825,0x16a2b452825,0x1682b052824,0x15e2a453827,0x16c2b853826,0x16c2a053826,0x1d22e4548a7,0x1722a444829,0x1d22e454829,0x1d22a444829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a05c0a914c29044028,0x3a0580a914c29044028,0x3a05c0b015229852028,0x2e0580a914c29044028,0x3a05c0b015229852088,0x1762bc568ab,0x15e2b45582b,0x1762bc5582b,0x1742b05582a,0x1742b8560ab,0x17a2b4558a5,0x17a2b45588d,0x17a2b45288d,0x1da2f4568a5,0x1da2b45288d,0x3b05e0b015a2904602c,0x3b05e0b015a2a84602c,0x3b0580ad1542904602c,0x3b05e0b015a2a85202c,0x2f0580ad1542904602c,0x1de2bc558a7,0x1de2fc578ab,0x17e2bc5582f,0x1de2fc578a7,0x1de2bc5388f,0x1de2fc5788f,0x1de2fc5782f,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x3b8580af1542984702e,0x3b85f0b015e2a85302e,0x2f8580af1542984702e,0x1822fc588af,0x2c4578ad,0x2c4578a9,0x304588af,0x3c4588af,0x2c4568a9,0x304588ad,0x3c4588ad,0x304588a9,0x3c4588a9,0x3c4608b1,0x1742d859832,0x16c2d059832,0x1742d85a0b3,0x1ea2e45a8a5,0x1722d44a835,0x1ea2e45a835,0x17a2d452895,0x17a2d44a835,0x1ea2f45a835,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x1822f45c8b5,0x2e45b897,0x3dc5c8b7,0x2dc59897,0x3dc5b8b3,0x2fc5b897,0x3dc5f8b7,0x2dc53897,0x3dc5b897,0x1822fc5c8b7,0x1822e45b8b5,0x1722dc5a8a9,0x1722dc5a899,0x1f22e45b8b5,0x1822e45b8a9,0x1822e45b899,0x1f23045c8b7,0x1722dc54899,0x1f22e45b8a9,0x1f22e45b899,0x1822e45a8a9,0x1822e45a899,0x1f23045c8b5,0x1722d454899,0x1f22e45a8a9,0x1f22e45a899,0x1822e454899,0x1f23045c8a9,0x1f23045c899,0x1822e44c839,0x1f22e454899,0x1f22e44c839,0x3e05c8b61682a04c038,0x2fc5e8bb,0x2f45d8ab,0x3ec5e8bb,0x2fc5d8b3,0x2fc5d8ab,0x3ec5f8bb,0x3ec5d8ab,0x3e85f0bc1762c85503a,0x1822f45d8b5,0x1822f45d8ad,0x1fa3045e8bb,0x1822f45d83d,0x1822f45a8ad,0x1822f45a89d,0x1fa3045e8b5,0x1822f45a83d,0x1822f45689d,0x1fa3045e8ad,0x1822f45683d,0x1fa3045e89d,0x1fa3045e83d,0x1fa2f45a83d,0x3f05e8ba1682b04e03c,0x3f0600bd1742d04e03c,0x1822fc5d8b7,0x1822fc5d8af,0x1fe3045f8bb,0x1822fc5d83f,0x1822fc5b89f,0x1fe3045f8b7,0x1822fc5789f,0x1fe3045f8af,0x1822fc5783f,0x1fe3045f89f,0x1822fc4f83f,0x1fe3045f83f,0x1fe2fc5d8af,0x3f85f8ba16c2b84f03e,0x2023fc608bf,0x400608bc1702c050040,0x400608be1702c050040,0x400608be1782c050040,0x400608be1782e050040,0x400608be1782e058040,0x3045f0bc1702c050040,0x400608be1782e0580a0,0x1de37c6788f,0xee1bc33c4704e,0xee1a033c4704e,0xde1a033c4704e,0xee1bc3406784e,0xee1bc3406788e,0x1fe3bc6f8cf,0x344678cd,0x384688cf,0x3c4688cf,0x384688cd,0x3c4688cd,0x3c4708d1,0x3d46e8d9,0x3d46c895,0x3d46e895,0x3d06e094,0x3d06c094,0x3706c094,0x3d06e0d8,0x3846e8d9,0x3e47a8d9,0x3f47a8dd,0x1ee37c6c8d7,0x1be3646b897,0x1be3646b857,0x1ee3646b897,0x1ee3646b857,0x1ee37c6b897,0x1ee37c6b857,0x1be35c4b857,0x1ee35c4b857,0xf61bc35c4b056,0xf61b035c4b056,0xde1b035c4b056,0xf61bc3606b856,0xf61bc3606b896,0x1fe3dc6f8d7,0x3846c8d7,0x3e46c8d7,0x3646b899,0x1f23646b899,0x3e4708d9,0x3846c899,0x3e46c899,0xf81c03646b098,0x37c6e8db,0x3ec6e8db,0x3ec6f8db,0xfa1bc3706d85a,0x3846e8db,0x3746d8cd,0x3f46e8db,0x3846e8cd,0x3f4708dd,0x3846e89d,0x3846e85d,0x3f46e8cd,0x3746689d,0x3f46e89d,0x3f46e85d,0x3f0700dd1b43304e05c,0x1c237c6d8d7,0x1c237c6d8cf,0x1fe3846f8db,0x1c237c6b8cf,0x1fe3846f8d7,0x1c237c6b89f,0x1c237c6b85f,0x1fe3846f8cf,0x1c237c6789f,0x1c237c6785f,0x1fe3846f89f,0x1be36c6b8cf,0x1fe37c6d8d7,0x1be36c6b85f,0x1fe37c6d8cf,0x1fe37c6b8cf,0x1be35c6789f,0x1fe37c6b89f,0x1fe37c6b85f,0x1fe37c6789f,0x1fe37c6785f,0x3f8700df1b43384f05e,0x3f8700df1b43584f05e,0x1c237c6e8d1,0x2023846f8dd,0x1c237c6e8a1,0x1c237c6e861,0x2023846f8d9,0x1c237c6c8a1,0x1c237c6c861,0x1c237468861,0x2023846e8a1,0x2023846e861,0x1c237450861,0x400708dc1b034050060,0x400708de1b034050060,0x400708de1b834050060,0x400708de1b836050060,0x3846f0dc1b034050060,0x400708de1b836068060,0x400708de1b8360680a0,0x1f23c4748a9,0x3e0748a8,0x3c0748a8,0x3e0780e9,0x1fa3c4768cd,0x1fa3c4768ad,0x1fa3c47686d,0x1e23b46686d,0x1e23b45686d,0x1fa3b45686d,0xfc1da3305606c,0xfc1e03b46606c,0x2023f4788ed,0x1fe3c4778cf,0x1fe3c4778af,0x1fe3c47786f,0x1e23bc678af,0x1e23bc6786f,0x1e23bc5786f,0x1fe3bc678af,0x1fe3bc6786f,0x1fe3bc5786f,0x1de33c5786f,0xfe1de3385706e,0xfe1e03bc5706e,0xfe1e03bc6706e,0x2023fc788ef,0x1e23bc768e9,0x2023c4778e9,0x1e23bc748d1,0x1e23bc74871,0x400788ec1d034058070,0x400788ee1d034058070,0x400788ee1d834058070,0x3c4770ec1d034058070,0x400788ee1d83a058070,0x400788ee1d83a0680b0,0x3f47c8f5,0x3e47a8b5,0x3e47a875,0x3f47a8b5,0x3f47a875,0x3d45a875,0xfc1f03d45a074,0x1fe3e47b8d7,0x1f23dc6b8b7,0x1f23dc6b877,0x1fe3dc6b8b7,0x1fe3dc6b877,0xfe1ee3585b076,0xf81ee3585b076,0xfe1f03dc5b076,0x2023e47b8f5,0x1f23dc7a8e9,0x1f23dc7a8b9,0x1f23dc7a879,0x2023e47b8e9,0x2023e47b879,0x1f23dc74879,0x1f23dc5c879,0x2023e47a8e9,0x2023e47a879,0x1f23d4748b9,0x1f23d474879,0x1f23d45c879,0x1f23a46c8b9,0x4007c8f41d03605c078,0x4007c8f61d03605c078,0x4007c8f61e83605c078,0x4007c8f61e83a05c078,0x4007c8f61e83a06c078,0x4007c8f61e83a06c0b8,0x1fe3f47d8db,0x1fe3f47d8bb,0x1fa3ec6d87b,0x1fe3ec5d87b,0xfe1f63685d07a,0xfc1f63685d07a,0x2023f47d8f5,0x1fa3ec7a8bd,0x1fa3ec768bd,0x1fa3ec6e8bd,0x1fa3d4768bd,0x1fa3d47687d,0x1fa3d46e87d,0x1fa3d45e87d,0x1fa3b46e8bd,0x4007e8f41d83705e07c,0x4007e8fa1d83705e07c,0x4007e8fa1e83705e07c,0x4007e8fa1e83b05e07c,0x1fe3ec7b8ef,0x1fe3ec7b8df,0x1fe3ec7b8bf,0x1fe3ec7b87f,0x1fe3ec778bf,0x1fe3ec6f8bf,0x1fe3dc778bf,0x1fe3dc7787f,0x1fe3dc6f8bf,0x1fe3bc6f8bf,0x1fe3bc6f87f,0x4007f8f61dc3785f07e,0x4007f8fa1dc3785f07e,0x4007f8fa1ec3785f07e,0x4007f8fa1ec3b85f07e,0x4007f8fa1ec3b86f07e,0x2023fc7e8f9,0x2023fc7e8f1,0x2023fc7e8e1,0x2023fc7e8c1,0x2023fc7c8f1,0x2023fc7c8e1,0x2023fc7c8c1,0x2023fc788e1,0x2023fc788c1,0x2023fc708c1,0x2023f47c8f1,0x2023f47c8c1,0x2023f47c881,0x2023f4788e1,0x2023f4788c1,0x2023f478881,0x2023f4708c1,0x2023e4788e1,0x2023e4788c1,0x2023e478881,0x2023e4708c1,0x2023e470881,0x2023e460881,0x2023c4708c1,0x2023c460881,0x4047f0fc1f03c070080,0x800ff1fc3f47e0fb1f43e07b8f61e03bc770eb1ce398700df1bc3706d8da1b235c6b0d51a834c660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e03bc770eb1ce398700df1bc3706d8da1b235c6b0d51a8348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e03bc770eb1ce398700df1bc3706d8da1b235c6a8d41a6348660cb194,0x4007f8fe1fa3f07d8fa1f03dc7b0f01de3b8758e71cc3806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e03bc770eb1cc3806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e03bc758e71cc3806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x4007f8fe1fa3f07d8fa1f03dc7b0f01de3b8758e71cc3806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b0f01de3b8758e71cc3806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f03dc7b0f01de3b8758e71cc3806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0xca814,0xca894,0xcb816,0xcb896,0xcc818,0xcc898,0xd2824,0xd28a4,0xd3826,0xd38a6,0xd4828,0xd48a8,0xd582a,0xd58aa,0xd682c,0xd68ac,0xd782e,0xd78ae,0xd9832,0xd98b2,0xda8b4,0xdb8b6,0xdc838,0xdc8b8,0xde83c,0xde8bc,0xdf83e,0xdf8be,0xe0840,0xe68cc,0xe784e,0xe78ce,0xeb856,0xeb8d6,0xee85c,0xee8dc,0xef85e,0xef8de,0xf0860,0xf08e0,0xf686c,0xf68ec,0xf786e,0xf78ee,0xf8870,0xf88f0,0xfa874,0xfa8f4,0xfb876,0xfb8f6,0xfc878,0xfc8f8,0xfd87a,0xfd8fa,0xfe87c,0xfe8fc,0xff87e,0xff8fe,0x100880,0x100900,0x7c8d712e1e42b817,0x608a513210412819,0x608a713210413819,0xb715226414819,0x708a913218414819,0x7c8a91321e414819,0x7e8a91321f414819,0x6b8b313215c19819,0xd716e2642b819,0xe116e26430819,0xf916e2643c819,0x608bd1321041e819,0x6b8bd13215c1e819,0x6b8c113215c20819,0x708c113218420819,0x778c11321bc20819,0x7c8c11321e420819,0xf919a2643c819,0x6b8cf13215c27819,0x7c8cf1321e427819,0x6f8d713217c2b819,0x708d71321842b819,0x778d71321bc2b819,0x788d71321c42b819,0x7c8d71321e42b819,0x7d8d71321ec2b819,0x7c8df1321e42f819,0x768e11321b430819,0x788e11321c430819,0x7c8e11321e430819,0x7d8e11321ec30819,0x7e8e11321f430819,0x7f8e11321fc30819,0x7c8ed1321e436819,0x7c8ef1321e437819,0x7c8f11321e438819,0x708c114a18420825,0x788c114e1c420827,0x708c115218420829,0x7c8c11521e420829,0x7c8d71521e42b829,0x7d8c11561ec2082b,0xd71822dc2b841,0xe11822dc30841,0xf11822dc38841,0xf91822dc3c841,0xe11ae2dc30857,0xf91ae2dc3c857,0xf11c22dc38861,0xf91c22dc3c861,0x788e117e1c43083f,0xe119a30430841,0x708d71821842b841,0x7c8d71821e42b841,0x788e11821c430841,0x7c8e11821e430841,0x7d8e11821ec30841,0x7f8e11821fc30841,0x788ef1821c437841,0x7c8ef1821e437841,0x7c8f11821e438841,0x7c8f71821e43b841,0xf11c233438861,0x788ed19e1c43684f,0x7c8e11ae1e430857,0x7d8e11ae1ec30857,0x7d8f91ae1ec3c857,0x7b8f11c21dc38861,0x7c8f11c21e438861,0x4c018,0x54028,0x5602c,0x1e02b03802c,0x5702e,0x5a034,0x60040,0x6704e,0x6b056,0x70060,0x78070,0x7c078,0x7e07c,0x7f07e,0x103006,0x2a0207,0x2ab541,0x2b5557,0x2c056b,0x2ca581,0x8704e01c,0x2d4595,0x16aacaa1d,0x8784f01e,0x2df5ab,0x16fad4a1f,0x1702d5a1f,0x2ea5bf,0x2eb5c1,0x2f45d5,0x2f55d7,0x2fe5e9,0x2ff5eb,0x3085fd,0x3095ff,0x312611,0x313613,0x31c625,0x31d627,0x8e85d03a,0x326639,0x32763b,0x193b1ca3b,0x33064d,0x33164f,0x33a661,0x33b663,0x344675,0x345677,0x34e689,0x34f68b,0x35869d,0x35969f,0x3626b1,0x3636b3,0x36c6c5,0x36d6c7,0x9686d05a,0x3776db,0x1bbb6ca5b,0x3816ef,0x38b703,0x38c703,0x133066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x13506a,0x3a172f,0x1d0b96a6b,0x397a6b,0x3ab743,0x139072,0x3aba73]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x15b42b783ab875619724c0c8010806247428e83d90a0a16bc1f5865d0ae1200620189030dbe14723edc829054e0adc16d826b002a02ec05f894110320d9420285fd08351f6620186fb0a8217aa223c827088615d44678595105a16342cb802f0c8612ec2a583990726111c23784030dea252c3ec891d0a3a146c1ec83eb090216bc2b885eb0ada19ac1c387db08351f6641386f5080611bc25d80670fb21f943fa80330642203c41782a302ba25ec33588010bd615b41c3802b07520fac20d84810a4d2006417846f0b5616c42e98823062e0934400897f918a20a24bdc56f0ad616bc4bcc02b0751203e327878b8b5a15ba223c82d1042019c1a5803302f609dc4bc844702ba057c417864f0b5a15bc2b886c70f161fa41d4880f07a61a42223c821097605c40b9801b017202f406080b302962064414881d080a17dc2a086370846106c223837d088925e637786d7105220bc11e80c104c9110e2ba88cf0b2a20b4017882b0c8612ec2a583990726110c4108067117a00ec0bd89790dde1bdc36b8829105e2426060890892f32084415867f0cf6193c2fb882f1052057419c80c102e122f64158029005615ac124856d0ca620bc2ea85ab0b62057419c867b104617dc414823d0182093447a826a888720ac25d86430b261654416858d0b2e15d423784030dea248433d864f0bee20bc414823d066a183445e806702ba0304135828304ee13b401d8155028e00a40158527103215b420285af088613541ec48bd88de20ac25d897b123a147401b83d907d60fcc014856c805f04b4092812f0252047c017882b1042205c40f857708de233c321854b07320e5c1c9897b007200640348979104e0e1c37a858d0bd6247445e497b9056190c410846f0aee082413b897b104e100c47d86f50b1a247428e851b105a19ec1ec850f0a1213942fb882f103a206441480af048225a24bdc82b104211bc2bb806903ae25ec20188fb0dea16342ec891d0a3a20b41ec850f07d625f4417856d03be081a4bdc82703ae20ac2bb81fb04061be40f9897a92fb20ac2bb86f9066e25ee490864f105d25e61cb8817104211bc4158577003201a441386f50b1a248448e851d0a3619441ec84810a121094206840e92ef0fac1f9856c92eb11941fb836d071d25ce26086d90a392506153802912820ada243c1df068207f21cfc487073e12224b8c5f70dde18d24b7c441099e10f24b6c129126e0254045493780d224da4b5c6810a8a19f24b4c24f066a09ba2bdc5390b6617ca1a1c24f068609b2118c26b046209b2276c0c1068605e2132c26b04ca09c21d2c3a50af60f121b3c36709da0f924b3c011034607444b2c045009e00024b1c2df05c20b8c17289618446089c022495f8a821bec31b495d8a821b6c31b495b801602bc4684959828601ac179830703f5255e2fb86d50c6d05ce0b9801502e925562bf85930bd1254e26e84e707b1254623586ed129f13bc293494d8526050c16082cf02e91b06360861b062d252e1a38333105220bc465c5411195252600d846508c2208440c8067028e05ba038c40700e22062205c819103e01c4205494787ee0fec1ec45cd817e02220dfc5cd0b6607f204dc0b50016094c00b80a9013609c20dec1bf037a043a4a2c64f0cae0ada4a1c069005224b44a0c2c5006924fe00680a6927b0b6c135493b8016029a49cc08b05920ad249bc029006924d601481dd006a24ce10481fc9263138427983d8925f01a401481290079023613c808c925b0a9c15b492b88e61b7428e4929818209b209ac35b00d602f409a81788d3f074c0fd41d9828608f40ec869f05320bca493c245028e0bca492c33d03c6081a06dc0bd02dd035e06d80d70139248e1048202924312dc321867e923f0ffc261851c923b1474266851a822701a401482030412083c10a803d011e0334089491b841200d248cc59f07b1245e10182090065162e026858a922b00b41d34913815a029a40dc0a30139182607080ed011115ce2c283d8849315ac2b9856c8487182412182491035244609382a7056d240628d851d09c22402487c56d0ad60aa42b9865c921b093c136490b8c021a92478c2a711e124260ae8170845308a411148c98a822322483c4e9120b149c481c5011203143c1ec458987e6135c2c483d88a33146c28c852491ff0b5c0fd48fd83be07f247dc4e911d523e61b9843c91cb12fc1ff88e491ef13bc47548c78dda231a47ac32d062d23ce37583550c6923c616b82b6881b01fc206446988d21014212440d881a2072477c35906aa17a2476c4730dd2146a475c4030dda146a016c3a5005a2092474c2db04d9239e23885f7083923961e4839d0789238e1c984b50785238603b816104be043c193831689b7012c26d48df82ca0c5a46ec3ed074d18ee31d862b0c69183e31b860f0c75236e112822291b3074c17948d789520e8c1e248d580da0272469c4ff0a3d23460018016919f15341cf854e919b01dc04548cb8db616b42f548c98dce231e2ca85e8895b0e8c25648c58dde17dc31b48c380ee22ba256c365095a0f12460c2950c9922fe2d288bd8b5e0f6245dc5910d0e162a456c8ad044522e6126826c916f10042f44201840222d6195831691670a8c14982c0812301dc036809091630a0c13748af8bee022a456c225000104ce09988ab85260ad2454c06903f9) (ReplayFast.packedGroup 6 0x15d407d878b1056194c08a882108de130420186f5123a146c2e985970b1a124a08ac0fb104e15d43c5882b0ca60b1c40f81eb105e0abc08a856b105a19042f941eb81f6209c2ba878b1056194c2d685f10ae104560a180670aea1e2c4158653005e045415783390ad615bc01585ab104607ac257867d0baa0bec1d8854c895f17dc41480c109da0a0c45c42fb80ce1bd42ea81730a9a05ec00f803a83d71e2c4158653098e12bc4bd40fb81f620ac17d88270aea208423784c108061bd448e851d0a36174c2cb85950b1a0f64400882d0b5e0fac2848511105e15b43ec85eb103a20a429c80b5049e0cd411e882312d207ac47a45d3904e15d42a685ef07be22fa17dc0fb10560b1c40f88270aea00bc03385f105f6153c2a68641003e20b43e881430ba615ac2b880290b5a1e5401e882f0bd205ec0ae854109da20a22e9c8270c9e197c41785ef0bd2057419c85ab0b6215044118829049a13b4194831685f703ec2f8806710560b1c40f88270aea00bc2cb8595105a050c17d854b003e0e6c1de88bd007a05ec2e9864f105e057419c817309da1bd441485f70cf5174e41585710baa19fa17dc8270b2a20b40a1859900ce15d432287a90ad615c401485ad105e057419c85d306060bec0b987a500691ea64168143104e1984327882f02ba0ce42e98303066205cc276817908de20a405987d912be20742d886c08be3019c41582c7103e209c2ba802f005617cc32086450f2a17c4416864f0ac2050c41785ef02ba0ce42cc85d3060605cc27687d9105117ce2a5854f0b2e110a2f8c02b00ce20ac163881f104e15d40178641105a050c3ca85f10be615342d685af003e0ec4221882f07521f4401e83df02ba0ce424684950bd205ec1c6852702e51e56320882d0286019c37a86ef0dee20a4060816f02f60c0c01e801f03b215322f9c8270aea17c42f7c5f3071617ba2f8c82b0c8220b432288270aea16642f883b70cfa17dc16945f1905a019c4158827006a0bec2e98339069e20bc41488cb0bee0fe433e84af0751174e416814303b20bcc414824708e215044b84443903e007c1d8839a85a720a41a780c1047a0764184826a81f70b1c40f88270aea00bc07d82d30a9a152c2cc85970b2a163414b882d088619c433b86650926019c1a581430be200ac2e9856f0fd21eec01a83a905f60fe40ec85eb0a8220a22e9c665105a0d2c0a185f100560a5c2d585ad0ba61594411882f13120574238879502e61eac3f2897a8f2b050c1a580670ce20a5c0bd8303006a076417987cd0c6917c6033856b0ae200a43fa87bb0b5a00d4417817b02ba05ca249c82108de100c48e851d07b216bc1f5857085a703ec163881f104e15d4017801f0fa21e540cd85970b2a16341cd882d077a0ec4149894b05760b1416985f10bd60e342a08983092517c614982bb065e0b3c2d585ad0b62208c417898908e2124c033814302ba05cc18b84ed0f52257a249c98110410b4e2ea85710ada00a43cd803d0cba019c36f88208337207c41385750a9e0a5c32688c910520ae416982db0336231c2f488ef0be2208436885ab018220bc25088228337209c2ba88c90a72208c0c2819b0bde15bc2b686d10755066e4118829104e15d42d685b1105e124c12684a104e6003c0cd81b08f2b209c40f801f0fa215d43ca854f0c8219c4322882d129617a42f785390a8216b44118989105d1f461fe840107351e5640f801f104e15d42cb8595073620b43ca879f077a0d9420087bb07620a4c4a5880f0ada20bc2d585d30baa208c4c484710fa2239c20d88c50c6a1034205843b081e113c1c74989905208f412682c105b609ca07dc2c7103e209c2ba80fb0cea19ac2a5854f003e165c1cd87bb130f0ec42b540fb858e207c4138575005e03ec41685950a9e153414b801f05720b143ed88c90bf91f6e00c84010065124e413833b067e20a44108403119103ee163881f104e15d4017829305720cbc16282cb05b6110c00f8493105e0ccc07d4493892600cc01e83b10f3300a41244493904e006446585fc81f7207c00f88270aea20bc07d8019002a019c410846f092616ac2d2882309421bec2a085e90b2e0e6c1de8980894322e44144493904e1f642fe40fb903e007c019803d076200a4012856b0cba03ec08280e5029e15b441785ab0b62208c18b831b088f096c4b144438a9a152c2ca864c858f209c2ba802f119e165c2ca858d105a110c22387db058e12e4250882710420d2c033878b092619744a0897a8927209c3c585ad073d0b1e4138595105a15d42cb858d0fb620841a5878b1306019c16385ad119610041cfc2b712820b142b6802b00690b1e2ca882d0aea1e2c1638821105e05741a58067056e0b3c166817102e602e40a58143103210141cf84930ade15c4014894109221e64088449389261972163c821105e0574416834b0f1616ac2d885af10460b1c01282b7059e0cbc0b983170636052412d8962858f20b4410834b00ce0adc4178821059e0cbc163817102e60c5c18d800f0292096c02c89628fb7209c3c5846f080612cc4a589850fb51e2e15182a705521e2c4174985904e100c4a589830df6232c3ec882f0b5616c42d7815d10460f644a9852709fe207412f8317065e0ada4c1c829047a030449ec93d056d1f6e259846f100220bc15189810df61754414823d0fb6))) ((.seq (ReplayFast.packedGroup 6 0x24844be864f105a20bc2ca81f3122d12960eb857700d20d141a8882f105a193c2ca80330412080c0dd83fd8b9215ba0dec57701a600bc40f81bd0c821b942a5854f0b2a0f840eb82fb08860ef41dc84a50cfe0ff43278821068a20ba252c33d0f76092441743fd8dca01a433f867b0c9e20bc1a281f3068220a447685f709de0ff20dec069105a076c1a98337069a0d241a8882f105220843278473094a130c48f867d0a16144c28385f7103a205c05880770116046410781bd101e15bc2e48202894b2084417806907ba16b42de85c70b9212941248923126d129641084730c9e01a401583a9092a12ac33e851d0a4617dc4a384df07fb205c40c80b700da080c107808887bb20bc32780690ade15c449b8029012a08241ee83a907a60f541f586c70d861a44308880d1046077410143dd905e125425586c30cfa184c2fb881d06ff205c080c0b1119903ee41688210c86191440f814302de0c0c17940d3904e15d406983fd0802095c2ca882d0bae100c4108019005e03ec415878b06960e7a07dc8270aea034c1fe840104ae165441685e30bae03ec40b8403104202f41fc8019005e0404321854b003e0dfc1ee882f02ba05c40bd87da87bb193c407857100520ea43f4848d0cfd0dfe19c834b105e193c40785710cfe00a425283a88203209c06983f907fa15d420082570b1a0f642ca882d0bae166407d88170806208405e838906fe0064017881f05f6050c2a5864507ba0ce4417864f101e15c401483a9006a05ec04a81770202022a1eec821105a050c40b80bd02de05f4181808905e6249c037824712de206212bc8cf05f615320cdc27704d5034e07d8817104e15d40178257105202fc069882b0f16066c2ca8023105a252c49e419b9056209c2ba88cf0335008e2ca823d1059008601080230001034e07d881704ae20a405f88270aea00bc069882100ce08c42ca8593105a0d3c11e860d04d60a0c13c817102de02240ae81590286051c0a5882f103a207c40c85ad0dae2524204843d070217aa118c82100ce205c41480bf0a9e233c2a686410c8a207c00f882d02860d3c0b7817d03020a0c04580e504620bc603d80790002031446d40d381f6205c12b8829017e209c2ba802f0dea034c1e785970ba6153c467854d0bde17a4320881f07ba16ac2d6838d0a7a20b4411882f049a0cd411e826d0c1a09e4044806d00de10f440c40d3904e1bd407d8257105215d401780d30a9e233c2a685ef0c820bec2d685a5105a130c417823d0be1034e41386f501f6095c4148575005e16542c6882d047a034c2f8882f0c9e0bc42f985fb0cf917c640b8829017e0cd4132828304f2022c03b881d12920e6c28e852700ce05740a584ec873713fc28483d885e3209c2d68801071a17aa069c8270b2a20b412b8829047a166437a80fb102e15d401784b70986207c17d854b0c8a198c08a802901a620bc2d685eb0a72061441140d3817e0cd4132830904ee09e4179803701a6022212bc8270aea1504178882b0dde17ac2f485ab0b4a16bc2cb882307b2095c4108473123a12dc26182fb0a96198c0c2811485f7007c1cd42ab84be098440e84670c6d095e4138575119220b4465882f0672057407d8817017a019c2a082f110561bbc2f485eb0b4a165c2d783d90b56208c2cc802f095e119c12b82ab055e0ab417d81790be2050c40f42fb8aea20ac329856b102e02f4416817d0606022c085807912f60edc33f86430c8a207c0a182f3000208ec46d4257805e03ec4138575119620bc2a082f110561bbc2f585ab10462324416833902ba205c05e80670bd216942cb85af07b216c412b881f0c86152c00f839305f600ca2f8c171096e13fc1cc44af82ba205c05e881d00ee097c005891301150bee417817b064205e418b817109c6097c23984b70a4e13fc40e4257905e0ce40ae8817017a050c0bc817d0652022c18b831b00f601e4000825705be236a178c8270aea232c41788c9105a03ec40b802f0f16252c17d85f1017a12bc23982f0895f05740338171129a0b3c257881f056e190c2a542f1904e15d4465882f02ba205c05e8067119220b44a5878b0a821bec3ec85e90b6216942d7859707b20bc4045807700fa207427f85f3056e0b3c19781790d82051c22d8429103117ce3d587e50fea25ea178c17d06460b240bc831b05e20b022f8c8270aea2324416894b102e1e2c465882f0a82208437d84730fb217a42d285af0b2e0f6448e85d5091e0b2415b88b3096e207a2eac821016e02c440c881d09be234a247c821123a205c044808b00ee207427f851f09be122c40c806d103d0bee41385750f16232c2a082fb10421bec23987d90bd216942d7859707b22474336848f0cb90bee4138575119220b44a580fb102e232c417802f00ce02f40ae82fb08e6119c0b8881d02fa233217dc8270aea232c417815d01f6205c05e8067119220b44a5878b0a8200bc17d865d0dde19ac33686650bd617a42a585ab0b4a16bc2cb83d9095e05c41cc880309fe18dc40e82630c4912be00f817b059e00cc45984938726207a1ccc17102f2138c29342fb817a019c41385750f1620b4247865105f60b1c15b881f0b2e1634167898502e10bee05e80671056050c09982cf02f10b1e416882b0a9e233c46041eb90421bec28e401f8732007c40f41158ad612344bd40fb904e) (ReplayFast.packedGroup 6 0x261c38634800f20a4123806900620074331804903ce058c02c8009000e208c40e853b0c2e18e2331c2e305ca01140278001031e258a281c8290f6a17642f087c10ade198431a44cd905a01a4255830704120bdc019803505ca0b8c00e8025004e2592255c069040e07ec0f181e903be1784411852f0ade0dbc336411580d2130c33185e30412081c0fd81df022906ee1f181d70aee151c00f81bb096e130c17d41bb8de211cc034867f0cf617dc40b84ab068600cc104820703f606ec0f1866d0bc2140c2b644ab87c601a42ec858503f6085c1048033061a14743d0815d017a05e2186c4cd0be503263d680d304c2075c1d48577037a01a401780c90a8e007c1f08671105e0c3425588290bb2161423986f103f608241078033098619ec28d85270bee0e6c40b881d017a230a338c5770c9e1b6433f87ab0d050c361f0801f0a8e075c2bb8069105e12ac2ec858503d20c340fd882d0412083c371803309860e4c33f881f0ca603343cd8526895701a41a180330412081c0fd867103c6178441184a586de14ba1a1c3b1094a15b2186c82f07c2007c0eb857700d217642c281e903f6085c104820f0066130c1c983b1103e19943d88653019a1e6c29240cd905e05941cd8201049e2072064c7ad01a609840eb83a90aee06f4034802f0a96190c3208645103e20b425583430dea1b6432f86f103f620bc4148217060e082410a820f0512178c3c780cd0ad600ac1d1803d0f361ec429280c9047a0be418682728f6305740a184ec8f3711bc2358817103201b42e640c9905e20b40eb81650222032411e82f2819b00a43cd8565055e1e9425283cb070a0d9429288170b9a059406681108f1f00bc06985770a9606f41d482610f5a075c25583430cbe01a437a81fb0412178c19586f10db220bc2b781df0f1e061441147af85be0b8c0da81b900011e3e3d2882f055e1ebc2f8837b071a14ac29287b711bd17c63d7852f0a620dc43db8626895701a425584c30cc6178c104820703f619c42ec85e112f615c40ee850387d20ed62978822868719044168643103e075c2bb8069068619f404685270a36059c0a183b502f202f440b85f7018220a21dac06902f6085c2f187a703f5023600d846f08e611ac23288171052206440e823f00da01dc046826a868719044168643103e19140eb857700d2193c32986510cc220bc28183430ace077c1038209126e0f2c3d283850a350d0e417856d0686146c290846f08e611ac232816512ee20a440c8517047e0f3c1eb85f0868700ac034815d02860d0c29389770f520ed43d381fb042e08540bc810f017a1e3c302c41d102d0d0e00d847308ca05e4414881d05060d0a281c82f105a075c2ec81fb042e140c1f985210a4e05740a1801b02f1140e41781e90b0a17640eb85cf0a06181428d852108ca059428b460583f60c1c10b882d02ba25640a181d9048e05e4414801b0a7618d2281c5d903f60cac10b882f03d2161441683cf0b4614dc281815d12b2050c27681791052006c30286348a0720bc48e852108e611942818829103a093c18b47ad81a609840eb8577037a01a401783890bce0ffc1fb81fb060e0cac1048033006a24dc2f1801f00560094013864f0ca619b42a5856d105e190c32086450cc6197c2c2881f105a251c00e804b0002013c02282e305ee0c6c0a184e302ca148a3d5c4b7098619cc2a5878d87c20bea130c0d30aee06f4017854f119e1534320801f105a098412b83cd07f60f7c338878c8f5312544bc478d80d200cc10486688ce319c433bc1e90b9220ba338c66d0ade15c40ef8979105e125425587df0db21482336c64f0ca220bc4bc81e903be15b2334c1d3040d0986320882d003e19142bb806907220ec41dd86650c9e194c330865f105e12942b681e904c2074c1034261905a0a24130801b08e611ac41488190c0f08fc1354261905e130c416881f00d2085c109826102ba050c07081790f1a02f420d881684c30cac183882f03d20ffc261882d103e247c48e851b02ca0fcc0a8831707b213e42dd8823049a0984414863d0c0e2362252c0690f6a00a40ef84a48ccb01a42b585710f6a00a43d984a5926600f21d4c577094a0e2c1c683a90f7619a42a7854d0cca261a1d4c0d3037a0ea4104857700d200bc01985e3003e19942a5466989861eac334851b07c619b2334c7bb0aee19a4338856b0762152a336c7ab0f76130c2bb891f123a15cc332854b076215b42c285f387e60f622b9c56b0ade0e842b944a581a606f41d48289041e08242bb802f094a190c32086710cee199440f85e30f8a0ffc3dd87ab0ad615bc1d8854d03ae161422f83e30f5a168a22fc5210a36117c00d846f08d6207440b8091103112962bb80690a96153c00f83e100661f141de83b107721eec3d5856b0ada092433485850f7e20bc25287b10b9e0fcc48f801b08e61282252c7ab104617141ec891d06f211cc232852d0f9e189a1d4c57700d217cc3e2880b0fda12944bd882f0cca153c0eb85d90bc224942b68823005614bc1f483a88be715dc03481fb03ae153c320869f1059178e0348035126e14f6015856a894b202c40741f383ae16540fd41bd8aee034c01781bd119e190c2a5801f07260e5c25288210df212dc0f9834906aa0cf44168829105e13a42c884731206148a0f9c4a510421be40eb857700d2))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x161c2de86c4847f1b7423980d3119e075c0188007105601a401785e707fe095c11f852306b6098410481fa84c301a4130423f87fe034c46785e7000e20ac034802f09d220b41a4869f047e08243258033003e152a12bc4b30bf100c60698007105601a4017803106920d541ad833d06ba20b44148821105e11cc07e825703ae15542cf85950a96240c00f831f00660bec10484e90406147c291838b07ee127c30789790c2209240ee8822863f0ee41de892a84af034c003882b00620d24416833d105e03f41ad882106aa20a4239835d00d200bc467854d003e0c7c1de803304ae045c1e683db07be147c24e850b0a261ea440e824900520ea426582a7021e01dc206834287531afc35c85708687205c414860f0c7a0e1c300840b08410c7e2a68821063e0f6c1ef8518863f153441082570772240207ec04d0b7a22ea018c0d3000e20ac034802f01fa007c18f803107260ec4154881f07520d0c14c82bb058a00f401482490ada20bc1d5c65d03d21e740fe4343905601a41a181f3052620b21d4c82b05520b5c15b4343905601a415d80eb058a20bc3cc803c863f03f400f80d3000e20ac034802f006608241628295056d03ce07988208533153c32482c6852b1e2c15182a7055222a41fe882e81fb034c003882b00d200bc2a6854b03ae1554416829501fa08fc41782a305760b1416b89370bc606ec1d5856c847f01a411f8261926e00d40158248847f20ac10482c5047e195c15d40fd8aaa20ac41682950c9a03f416b82b48387051c05c816e837b1b74285852681fb03ac41781d700d208fc0fd86570bca179c2c685e10b2e1ed412483a1076e03f43d3890312a6148207ec82b05760c2c167882d00d220844c189270f86206423686370c262074079c0b302b205c2075c1d7105601a415182bb05ae08fc0fd87cb0f3a1972003c0d300d200bc2bb81bd000e2084075864f105e0574079854d0a96075c32186410c8a197c06481bb103e20b40a18173095607ec10383030bc2078c17988230a5e008c1bc850281e7001c41080eb0c9e20bc0ae865301a615dc0de8069005e007c0798217065608240b981710036030405e80b3017220a440b881d103217dc01983930686207c0f486c1028620b437080f78c0218f2079c01f01d6193c41780d30aee06f4034802f01e6075c0dd8343095503ce00f8007104203ac327882f02ba034c2bb81bd00d200bc2a788cf0c82207c416814302e605ec019834303d219a2075c0071042034c2bb81bd00d200bc07e823f0a9e233c2a686410c8a207c00f803101e620b40a1825702f603ac1e6816f02e6039400d80c1017a02cc0ae80f71052205c40e882f12f217dc309856b0ae225740e181fc847f01a40eb81bb0ade081c25281fa8377176433b81fe81fb001c0698577037a01a4017820901e615342a581d7019103ce034801f006224dc29e803a81930c1c10b88210c861904322881f105a050c0b781730036030405e80b302ba20a440b881d105e17dc30982f3048e1b5431e4031803e0ec4332400781a615dc0de806904c2075c06483e3000e0f74018856f0ad617642c283ed03f60f644a9830709c2137c2718443105a20642a5823f0c8a0bca018c26101920f8c3d680d303ae15dc0de80690c9e20bc079820703f612ac0f181e90dea178426188230a5e0de401840f38c9e20bc06480d304c2075c0de857700d200bc10480f30066007c2a586430c82191440f882d02a21332079c307000e098406480d303ae06f42bb80f30762152c32186410c8a207c4168151047a0bca079c4c30512084c104832b0c9e20bc328865307ba001c13080c907c61eb406981d7075215dc0de8069005e15b42ec858503d20c3414c837b070e0e341e5801f03760e4c01e881f0942208c2e7824d07a60c7c18b862902ba058407e80f3123e2074371866708ae1154416841102a213e4072843305da106c05f826e894316141f185370b8a168c27083d88533034c327882f03d209842c285d905120cac1838653000e03241f187ad03ae0ea42bb81bd005e12842e2895307b2207c27084df09c620b440c823d01760bcc14c854b037609bc4b4824d04a220742b1c3710a5912861f18585061a20bc41185cf049a0f4c1f8831702ba058440e8465123e1b8c32f882d0b46152c1c983bb103e0e3c0a8836909f10f7600387ad01a609840eb8577037a01a4017802907ba193c2b18567105e077c1038209051200d401e84c30f72007c1e5838706ca17c440b8823017e12821eec0d304c2075c2bb81bd00d20f7410381fb038612960ee85e10f6a1f9c2b88823094a25e21eec029000e098406480d303ae06f42bb8069005e0c1c10485e3007a1e8c00f854b0c821914416823d05e5001e06487ad01a609840eb83a90aee06f4034802f10521bc4003882f0c9e19c449086410c8a207c331820703f6172440787b507b9198e4168151105e193c378847307c60c1c104820f05ee178c261867d0bee058c2b98185104618443de85c30d95058e40b891d09be02f440c811580da0222003c8290de211cc13080c907c61eb406981d7075215dc0de802f0376152c32186410c8a207c4168151022a13340188209000d00c60eb8069040e07ec0f481df0b1a1e9c2b6891d07420f62003c82d105201a4183820d05e60bdc1238007007a00ac33283cb0cc2) (ReplayFast.packedGroup 6 0x1d63238074814f11cc41582b5014b04141498549105a0bec23e890680a711cc40e882b091a041c08580a7015e02cc40c852309ca13bc40f88ab1059010e01780d300d2001c41580310af203ac10e8613103a062400586110c2a015415088a5114e228c152889305520a9c2ba81fd04120b5c10c8211006600d40d8802b004a040c0848569014a16f42e382371086226c44f8897111e2234020c01f106220ac15a81050a92010c020402781ce001c4158055054a224c44c82a9054e0a8c07580d3006215e42ba8069005e014c09c85bd0b92171c0fe820905ae00cc01a801f004a009c15a8843106204142a488910086223402041398ad21b0c09bc3eb0f51014e075821d00aa034c01885790aea001c01786cf0dba20b441580690d3e082416b8033056a0a4c00f8821042e082401a818902060084029817280ab03ac06980310aea001c4158069005e01542e481fd05ae0ada020c831004201044198887106a222c41b8883107221fc41d887b107e21dc4238873109621bc427886b10a6219442b885f10b5039e44e88a11146226c453822111490146028802080eb256c34f8819105a180427786a480e7106c202881880ab03ac01780d3000e00c42ba857904ae01cc03a821d0c2620740058069105624d431582b7059e0b1416182d701e600cc01a818903f622a4239802b004a00040eb81cb00aa15a402786b90d5a01142c5804b063a067c4ad8947002e2064059808789de147a03ac82b00d220a44a082b7058a0b5c16d803503f622a40128027039600040fb81f104aa01d2039c25701d6034c01885790aea001c4158069005e06b44118935056e0b1416b82db006600d40c481fb1152007c01281ab03ae072c02a81a7035200042a48021009e06e402281b7018601cc4148075833a09ca039c82b020a0adc0c4800100ea089416b81fb030e0b7416c82cb05860c7407e86cf0c8e04f440c8601103211b40ce819f002e021c03980e7026e04e414682390445021e40b85f9017e18f2039c08700e201ca09ec6470d9e012c09e80e700da205c468895b08e202e440e88210a16251c36286950a3d0c7634f882c85d711141b98456852f20b4414863d0c6e091c29f860a81ef1b3c07b42958576098600f81050a9106b6415822b056e0b5c0d688a884af03ac06980310af215d4003882b00d200bc4a082b7058a0b5c01a88a9005617240f1856910461aec115c53106f614aa10ec8230b86087210fc823043b184429d853081d7034c01885790aea001c415802f105e0cf415180eb056d064e0c9822305c20a6c14f8000832708940004191904614ec2b14043803a0a4c147882d114a167c2c888a7106620f44518835113a20dc44c8839112220ec446884111122114442884b1102213c43e885310f2215c43a885b10e2217c436886510d2219c435886110de2174439885910ee215443d885110fe213444188491116210c44383d30086218a082c64b052e207a075c82b105e0a8c19e8069065e0b1416b8937006600d40fd88a90056009401381d700aa072c0f181e90ad219740828831105e00040278193106601140c88835043a087c11588371136229418e8839114e0bac41d88a30b1620fc44f8887112a2244446888b110621fc43d887710e621bc435886510be216c42b8853109e212c42288471082210c1e6883c8063034c003882b00d200bc018882f067a0a8c15b82c505ae095c2a683d703ae03ac1cf81e90bb2081212bc82b105e0a8c19e8069003e00f40198029005615ac1d5856c8063001c069882b005e00c4410835b04ae0f5c1308209058a0a5415b426180d209841d883bb07720ef41a143d78a96192c1d44257800e20ac069803110420d6c034802f056a0b1416b82db04c2095c06083d704920ec42a681d703f6008c3e1826a87af034c034802f00521ed41dbc03d03f6007c0eb854c84af00bc0698069000e20ac018882106b60ad4162826105ae095c12480290f6a00f400f854d03ae07ea12bc02f01a601a4003882b006220841ad82b5059e03cc40e88290c26119c162826105ae0c2c1d883a10a9a075c0f9882d0376095c07581fb0bca17842cb863907b21f0428a82f90f8e1b12018c00701a620ac017803107520edc17d8261079a0f841ed83df058a0b1c14c82b505720d541ad82a710520924476848d12f10ede415806907fe0ec41dd83bd072209241a182a70f4a0b1415c892d053a0d54416882901fa240c49543a9903e20ac2a6854b0aaa0a5c326434384920f2c014823f803e00f2018c031000e08fc2fe425783ae20ac03483d707a216340fd820905ae098449689450ae508fe46780071056034c11f85010a1e095c1a4882d01fa246212bc007047e095c28786dd08e6233c069882b00d200bc1a1839307fe12d42a5851b0c8e192c4a9882d056a163416b869e868720ac3d489430491095e28780071056034c034802f06b6095c3d489410491095e415835b119e075c03483930f4e152c32582b505ae07ea11fc6dd08e6233c0698007105601a4017823f06860e4c25a854b0a3a095c325835b059e0ad21a1c6dd08e620ac034826102f60b1412b849f0916147c1ad8943128a09242b783ed12f1095e36e84730a3a149c1ad83e302aa139426e84e9103202e40bc815d02b22074309825707b2171c1b686c508ae1a443ee842e84af))) ((.seq (ReplayFast.packedGroup 6 0x20ac41382c70a9a233c14c801f05721f4416288c7007a019c4104025800e20944138541004a01041bb85dd00fd010641380250aa215fc020881708e220ac0038825054e04b40148051010620b401882c5006a00dc0338061003e20842a4818d0df612cc01084850a35020e413854110561b9c32385ed0a92007c1cb80370142071416282b90062020c412818d030a0004411829f0b6e0a6c14581c081071b9c23e848301ba036435486a50b12180430181eb103202e4001809c80a3209c01285510afe010440b84710a8220ac0038825054e04b4014881f01261b9c2f680a5065e0b1416682d500a200d42098067104206340c58185094e00044118225037202142d385b50b6616dc498882f0382147c0b2810f0222020c06281b5039e0c5412c8222814b024c40f882b057200c4082828f0a920bec1e783d107be1aa40c6818b030a000441182250b66088c41782e90d1d024e40f882b105a00c414982c50c9a00dc00f8548804b010440b84711056001c41282a7025a209c01480530b3216542c68597105a00c418582c5059206340c2882300761004052809307520ef40124093902e0d94200882b000e2094014839309720f5c04983ca814b208c41385410bd618bc1154093905a205c23885b50b660e9c417849509320ccc0f58469124e206201dc82b025a001c4128827005200d401b801900ce018400f88210042152c1d486fb08fe00ec22f4053904e024c1634041800e209441582a7025a209c0148041105a165402980939192153446783db08020bea029c8270dce16542a0882b104a15fc2fc841708e2014415b82b9020a152402985ed06ee01fe0c283b480a720940298821067e20bc2d981851045014e4128053067e20bc0c280758b66208a029c8eb11f60f7c17d4051904e1b9c2a082c5006a006403385ed104207ac47583f3030a24c42d38822808320ac0038825054e04b4413802900620b142fc841708e210640198035006e00640338061003e20840c686fb0042146c149803b0aa2152424286a10c9900ee2a58485075100ce238882b025a001c41282a700620b2416288270a8200a42bf84010f221e5c163858d0b2e0614411802507960e9c1f483ed0a5d009641384010afe04b400f8393007a207c03388210df61f64012845e80630adc14e82b8805f019c1a7819b0075009e28d8025861a1472003c02f0e7e034c03480070ef220ac01885750af21d8438e80eb004a0d241aa835b067a0d743bf882d0ed620a43a588210f061e2407e821d08e6009c2ac855b0aae17242e185c70e321d4c3ba875b0ea200cc020873512621d1402a84b3094e1cec39e80430e4a01441e780470b3e0fec23c87590a3e1ce435b86bf0a261df435486a70ed21d1c2a281050bfe1804301871507ca1dbc3a68731081610c43b183810e421cb4307870d082e1c9a028c35b067a0d741a4882d06aa20a4020882108e624c402a84a7008612cc40e890307b2147c34483830716014c3644041904211cc309850b0d921a244a383d909e6147a019c829104211cc2fc8041103a184c28580330d921a5c31e4041902e002c05880770116083c0498203033e005a019c47300a1009e0698007105600941aa882906b6208423980eb043a0d2441680fd06ba00c42ba87610af201a401780270aba157c15486550ea601042748055096617e4019881d00a3184c285860f0716147a019c82b102e002c0c480b100ee022c04a82c9012600cc15c8017003e037c02840559042148c28d83fb12050106415835510520d6c4108473069220b41ae833d00d201041c1838b07f6251c481868909c21b14291861309962074021805380a618b435385430d55014e40f835510520d6c4108473069220b447986011032102c4ad80af0842024c048404380a62072020c73d0e3220ac154875d06aa20a41ad882108e60d24416835d00d2010448189010a3e132c27084ef08f20f6439c804907ea0dec1b7836d0ea21cd440e84310e5a010a029c07f081d010e4158349105a0d6c410835d06aa20a423989030a3e13bc205872109ea1d0c39882fb0e2a1d24480881f0e761dcc3c4833d0f061d2c3b5877f0e3a1de439f804303ae166c35186990eae1d343b288f30c721df420984170c2a1c9439387670e21010e2778819105601a405282b90586256a020c829104211cc416882b0b3e13cc28f86b10a161aa4353881d020a180440c895b05860ae2013c0d3000e20ac012835510520d6c075821d069220b407e835d067a00c42bc8027026e06142b44027904211cc3638689128e24ac28f848b09e61a6434a82fb0a91009607580d3006215e42ba8007105600bc02a82a70552009c4148041004a208c2e1822b0c3e1874136802b816a2072012c02f01a6001c41580310aea15e40758055054e0aa40208027105201a40128569005600d410481fb115206a40ce8272804b00c4003882b01ce01541528893113203ac06985790aea01a401785bd0b92171c012404180d209dc1448035115200ac2e48568804b07f410482d7006600d40c4802510860104448888c804f03ac10e80071056015415482a70546034c01885790aea01a401780270c56184c30a881d0016010c2e48569005604dc01a86c702f600fc0558209058a03cc0fd81d700a625e41e983cd07aa0f9c053881f00ea20b434882ef0569) ((.seq (ReplayFast.packedGroup 6 0x3ec135854b04ee08fa069c007104a00a441380250afa00cc2c685970b2a20b4020801d00fe208440b80bd0dde006403380d3010605f419480d7103a01dc04540d7904a035c41782af03da0ce436081850321035e2d981851045034e0ae882f0b66061441140a7885222bc03e845a8033208403388270bd60ddc1fc801907b205ec041815d02be0564417881d0c26115c26c86c480ff01fc00d801d1042019c41380330b2a20b42cc80250afa001c412802908e2118c414881d00460d3c0ac817101f605ec11f854a80ff006c00e8821104e00cc2ca882d004a001c412802900fe056440e84671052008c1a7826b0506252203fc01b1042019c2ca882d0afa01fc40f86430a96007c01e817b010705dc0a9817080ff205c00d882100ce1654416814302ee05ec0be803d0112007c036854b103211b4169401d8082209c01980250afa100c37a85eb00fe00dc00e807f102e02f40338827080600942be80410dea17ac0198595105a001c41280290106034c41185b30b6e20bc1578339014e207c0a1817903920ca40e0831b031a1eba053c007104a209c20180250afa010437a85eb01a6208c2d9882f055e00cc2c685970b6a0f64014801d00fe205c05e8083014e019c32189530a96149c00f84fd073600f440e811700ee043a069c007030a2092053c0670b2a20b425b84c3103e00d40a1817b02f20ce441785b3014b06144114083803a209c20180250afa010437a85eb000e20940ae882f0b660614411407f904e100c012857d00821bd42f5800700fe20942da8185104501fe01284c108de209c201801d0afa010437a85eb0066165441685970b1a1664003882500520f6403f852709ba137c40f8819010620bc2d981851045020e12280030172019c0ae8339073205ec0bf8303007a035c493407f87b213042378067080615f4412802902ce13f4481839b074e20bc40e82af03da0ce402d8317064200d401e836500eb007c1e5405b84c6093c4bf401d904e100c012857d00821bd42f580330b2e1634003801d08de1304013401d8b26165441685970b1a166400e405382a2205c02885d509be028c40c8003048a235201bc8170b2a20b400d847308ca20a440e802300ee022c13c896904e220bc1298074803b1bd42018825031a062c0c288230b6616dc2da882f07b20abc00e837908e61194296881d04c6189a00ec04b104a00a40138051096e130c04a81a5038e207c01b803503820074008805b000208940278045039a06cc0d1823b044501064138007104a14e40c288228067209c012857d000e2094014854d119e007c3e880330bd214e40c28822806715f4467881f0a9e1bd43ca8820804b001c4128827004a14e40c28822804b001c4128029105604b41538033004a20a4029881d104e01042bf818510460dc4297852d0b66188c417833b12820adc00a88e880a7209c029857f008214e40c2882280a720a4415882700fe0adc1ab833b104220bc2018053030a208a03fc829016a209c16282db003200d403381851042208c029882f06762432029c5390dbe16cc2f6402580660094003882510560a9c09688270052014c2bf807f102e020c40e80b100ee022c04a82c9006e098415c4083904e15044128083010a061441140858c2e0dc4299408388ce20ac2a085db010616cc30b882f0c7e18dc0c8824d10120cec05f82b705b609d203fc007104a01fc40e80830c2e06140c84083904a0614411407f800e20940c288270a8201fc41086fb0066100c2f680530afe001c412882b054e04b4014874f104616dc2d9882f02c2020c19d824f0109020e413854100fe208437d8033080617b42d9882f0b6e1d6c2da85a708e2014c2bf8025000e209441582a7025a00a43b586370c6a14a430c86170ece0214199882d0c02020c0018818810b20bc415831706420cbc14a803681071cd43a38785104e01fc41086fb0f12100c3a584710066014c2bf871d0a82001c412882b054e1dcc096873f0ef21d7c01487170eaa24c42ff86010c061d14476851f0e9a1cc43b184b3094e1cec205873d0086145c3908725079e135c26984d505f60dac3be87390e5a1c542a4838f020a1a7420a876f0efe1c9c385407f88e2209c01980530afe1504003882510560a9c096802900ce00d4162807f0dce02142f68083014902162a0882506ee17740c283b48107209c01980530afe001c4128029105604b4153808280ff209c01980530afe001c4128029105604b40338035058a0a9c018882c8067001c412882b054e04b44138595105a00cc162803080e70f5c1498492807711c441388210df61f6425f891d0be6147200cc019080200d2019c8270b2a20b42a88007104a20ac153812d00620b2416d818d030a028401d8401000e2094415812d104e165441682a700621544164818d05b60614050803b10460c2c2cb858d0b320094014807f06ca02142388067069600f400f83a907ae12e4493803300e50216413882108de1bec3ec84bf123a0212050c8230a721654416882900460d1c1358273016a2074311856280ff208c4138595105a20ac01882db0592165c2c68551102e01fc049882900460d1c05f826a8127208441384730df61f6402880858b6a0f6203fc817104620ac01882c9017a0d2c045898300ee2074030c6170321014640b85d5091d009601285fc8083) (ReplayFast.packedGroup 6 0xacc3098658804b00642c084010f3a205c075802100d2001c41480bf0bf600943d3823103ae17942ca802301f619ea012c8251042119437a851d0cfa142c01240eb8b0200640108007104a00a415387c5015e191416080e780d20b1416b83b681bf03040a1816e815f01a42a5854f003e075c01e820903f5007600c8021000e20940348029006600d40bd8209003a2084057882901820d7c0b880f302ba207441780d903ba24d4103857d03ae233a06cc82306e218740df852a815f0074410801900d2001c4128029004200cc01a820902f602bc46781d701a61654416835101e6035e10380cd903a077403040af803a208400c8069000e20940148021006600d4104817b0c8615f406981d70a920e5c033835106c60d144178185013720b4410882300c214ec308881d0a5a08ac0ac80b306de17040bb83d909ee1a24354406780d200a401a817b01e624d4017c0611039007600c8069000e20940148021006600d41048643005e11bc00e80670bee1bc40668643119e19ec0eb87f906b607ea033c02f08de007400c8069000e20940148021006600d413b882901820d7c033857d119e008c1354067803200bc237801d06be01a4003882500520084019803504ee0824321848703f620bc0eb86d9015e026c2a4882d072e13a406b86a8805f205c033802e819b15f406981d70a920e5c06c81fd126a077c06640d986a20d14416882f09d21aa405780d78d12251c48340d383f6080c1a281dd019b0784055c21f105d019e00d80bd003900be40b801900d2001c4128029004200cc01a8209012a190c0458077103a119400e8067003e02ac46781d7005e20a403081dd0406081c2ca8351105900be0eb8069006a08241af81f303f620b43fb8023005d02ae13b82090afa0614030882906be07ec0ce826a80c3018441140678a92152c0eb857d03f6080c1af834503ba20a44178613032100ce32185810726152a00ec64300320084003882500d200a401985490a96075c2be8581006a082400e81fb105e1be403380ab07c60152019c6430032001c412806900520e5c019820900ce20bc0ef801d03ae153c2be848703fa20a437e81db030a20b441184e90d5223b429d85230b120ddc29740678c861b6403380af0afa163446740af84ee082405580af040607f40ed882d09d21a1c35440af83ba07842c580390d0e20b2055c2770412075c2c88585040620b40ee8038803b001c412801900d2077c1018207067a007204dc069126a07f4041c1e1007101fe19e88fc807f209415984970d721962010c007104a00640348029025a04940978129023e20ac4108817103e11bc321801d00421524019803f0156082413b807f105e0abc0ef848703fa20a437e83370bee20b44b584e90cb2125c291407f9042205c23786d901061474291838309d21394240841b105a20642fb8829017601fa041c8210db2205c23785130a0e142c021881d0106146c1bb83830716239c23488291032026c41183b50a6a14b2041c81708de13a42728481105a206421180af0bee20a403fc34d0c0d019e41089030081008609288210252205c237811f103e04b4415812f00421b6403380550082139c4814067804200640eb8007025a0494097811f103e2084094881708de007441280690b221614416806703ba208c11580390c220a24414834d03f5019e2c8882d0b0a04b40928821004200640eb8007025e047c40f8129102e11bc00e882500d2080c14481850073208c115861f0c221874414881d047a0d3405a826e804300640eb8007025a0494097811f103e2084094881708de00744158643104a01a441782af03be080c1448185104600842c88585105a08ac19b80390bee1bc430c8681040203bc32c4039905208f412882728043047c003882500520064034881f025a049409788210252205c237801d03ae20ac41781df04060824019818d0c86152c2c0803900ce011c0104067800e0494410812d025e047c40f8129102e11bc00e8825003220bc0ef882b00520abc0eb80690406086c0c28067031a190c0c581c1060e01fc37186f90de220b441480cd047a149427582f305ea0a2c0c9407f90462084020891d0a36009c1ec84e907de168c29b83b480cf0ddc1c583f70ba20ed2020c8210a3a148c26e89468067007c1c98038803b20ac3218821104a15f420186f5119e147400e867e804b0acc32c4019800e209441380250afa00640968125025e04a408f8821102e207c20186f5124211bc467851d003b0acc2c68597092e240c32c4019804a001c412882700820074410807f01a6006406080b31052231440e8617030a208a00cc0d300fe007441080670082209c0198595105a165c2c680250afa001c412802901ae17dc37780190bae036446280dd010605ec01a803d098e0d9400f83cb07da0e9c3cf849b0cf903760ae8159105e184c40e40d9800e20940148827004a15f4019858d0b2e16544168041003a01fc06b86ef0032034c41080670b32008c1a780fb0a96007c01e817b010605bc0e180f302ba057c0a1814b10322074417881f080a184c2dc82eb08520f6206bc01d1042019c41380330b2a20b42cc80250afa001c41280291052008c1a780fb0a96007c01e827704d5034e00e882100ce209c0198595105a1664012857d000e20940148817017a034c4148023069e))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x18202ac069005200d404a835f0682208441784c1096e205c40f80bf0f3625b4080818500fa2074411850b06e2187422a403f805620b43208069023e152c2a7801f07c20ef40eb803d05f6082425b882106be034c414402b80d2076c1a98351066e0d34410882f105211cc25b84c3006a082413b8083040615f42a081090ce618dc30880a4804b007400c8021000e20940348029004a20b401f857d0b0224d401a882302f608240fe81df03c220bc11580d90c222074094802a807f190408f80ae804b00640108007104a01a401480250afa160448d869e804b009400e80190042001c41280690052015401a817b0642082413b869f0dde150401f8067021219cc08980df0c6d04a626080f2822711cc23380eb81e6207206fc82501ae020c33440d7904a20bc15781df030a208c030861902522072033c01d00320084003882500d212dc46780f303ae035a01fc17b007e03aa02ac01d00320084003882500d2131c26183bd097a205c410854b0a9a207c05e814303ae05bc0648283040e077c041882e804b007402a858100490156414801d0042001c412801900d200a401a802b02f600fe26084bb1042037c40f402589860ef425e88210a961534169881e803b00640108007104a01a4014801d004a00d404a820904ee019c02a8829007e20b432081090afa044c417812d1046018429d86110a5a20741bc895706fd04b60c28824822701a40ef8345040620840eb854905f60fec27988ec807f20a4379882503b60d4419b8349105e044c40e8083040615f4414882108e61504201892b06fe17dc4ab803f0cf9044e41080610a16077449584030405015640f835f069a0d041b08821105a20bc320879b022604942a482fb07a213cc02a41258b22167c4814117904600fc35e822a8227208428e852307f60fdc17d89310b221522084c54b0f1a153a033c01900d2001c41280290042009401a8209003a04240898471022e20b432086e103e6153c2a4857d05f624d40fe806707f613cc41181df03c2149c354882f0d6a08aa08bc109022617dc238801900d2001c41280290042009401a827704120c840bd869f0afa150408b882300c220740798125118a1864308882f055e077c094c161062d049620186ef104a1fac40987f70cfa07ac15986590d7a00e208bc007030a2092089c01900d2001c41280290042009401a82770412007441481130afa154c49a81fb03fa1a7c24381031046075c0f0882d105e20742a4822b0d9a187c05a82fb07be09bc12186a4822700640348007104a00a40108025006a0824089801900d2001c41280290042009401a82090d3e20a413b8185022e08f440e80b504d5045e41482770412208c06c83710a7208f4417852d04a209ca084c025005600640348007104a00a401081090069044e416864103e6153a084c825102e0254080881d030a0182075c817012a040440e818500c100ae40b801900d2001c4128029004200d41048095105200ac2be810302022072015c817105202fc00c8069000e20940148021006a09dc1048095020209ac40e8103023e08f441640258032001c4128581004a00ac03a882908e21bcc2fb80cd105a19042a5854f0cf61a141c883b90b220a9c3cf835b0cb2240441040cd905217dc379847106ca16041a883370692208448f882f0cf619f41ff85070a1600fc28c864100860a5c31e8439084d01d62c0835f069a0d041b08821105a20bc1ff846f0c8225cc28d854f0a1e1644498402b902e01d4414802b004a160400e881f00320084003882500d203ac41686410a96153c00f81d7125e02541048101019a080a075c81703b60d4419b8821105e0ffc49585070a16144c40e80b100ee04040898279010707740414075804a160400e881f0042001c412801906be0d341a08361104220b441783ff0c82152c2a7801f072216444978901012a1e6a015c0250b0200640108007104a1e74200811f105a0d4419b834d104220bc414892b0a162074021802b06ca1e4c473402b902e040413c8185104616cc01c40258b02007400c8021000e2094034802901d600941b28075015e1904322882d0d3e0824144803d003e15340eb80c907fe0f2c01585f70de219f4159849b0cb206141d383ed007100ae237881f105220b4084802b10520a24183882d104a04240c280c110460dc411e827305e6188c0a8852b0a3214940f080ef8b0a0fcc2e84075804a0d9407585810032001c412879d0f2601d423885f70f861bbc2a088e7118a19f4077804280eb160408f882d0032009400e8021000e20a43c9858108021e741b2881f104a01a4014811710421bd4092846f0a36207402180b5084a102c21b8075030a208a03ac829080214e411e838f04d60dbc13b83a700ea00f2092c8210dea1604200879d06ca2094034802908c6247c2858509105e0e9c0ef83cb003e00f41048668822f01a43d38116823f19042ca854e822f20a4060814302de0a0c11e826a804b160400c8021000e20940348029004a02bc320882d0d3e042e10788170216040440e818500c1042e40b8829017e04264148289047a09aa081c1fd090e077406c882e804b205c2c08025103a02c403b881700320084003882500d2022c04a820f04f224bc00f81850a96153432081d70bb220b4103803903be20ba012c007104a00940c2806081df) (ReplayFast.packedGroup 6 0x130c034857f007a20a40eb80230b2e17642c685e101bd039e40b867b06ca151c1e140df814220041bc818507690286414806b018209ac141828902f2081c0ac81dd01b2207201ac035102902561b2891511c901ce1f6802d09861bd42008027123e169424a83a680d3050c0a8814d0a3611ac40c404b8afe20a441580230b2a165c2c6882d006e0af416d826b003602fc0608817104212fc400403780e620aa014c57f10561654014882d05b601cc15e401d800e205441384010afe0074019881f006e047408d8123102e20841b2846f0dea0f0c1e2891f123a146c1c8802d092a0fac1ec83a70b1a174a01bc827000e20542bf801d023e20b4414840100960cd437b834f105e208426180371042209c200857f0a9a17bc2f4839101bd00de41088270b2e1634400838d08de00dc2f5404b800e205400e80a1105e025400a8827000e20542bf801d023e20b4019881f00420a0c0258821028605740ba404b904e001c40a857f003a00cc40f811f105a20a404a8015105e008416d80e704f20a1c00684010dea130c084854d0bde17a43cd8391070e14e403483c5104620941d08189049a07bc2d283d9000206c4013804b009e065402e80630089042640a84c3104e1bd4414857f002a20bc0108285065a0c24008882d0b32008c2c981a3021201740b5816d00c60b4c17a867f05c60b9417082b1008a258c0cc824b032e069c18b4109904e16342cb881509861bd441784010afe04241e183c50a8e19fc04682b10936196448f891d074205941cd85168213209c1c38385004e17aa073c01f05260b02010c0211051037e2d4838d004d02be40b841f0836126423180428157093412880a58456208a04ac007102a007404a882f0143209c2bf803d0dae100403485eb0b660614411409b816a247c285881c812b20a44138095104200640608283004300841364095904e001c40a857f003a047c4168033103e20a420086f5098602541c3838d0a720f0c1e28823072208f4126827305061ec4034891f123a146c41283eb0ba616341ec4095904e20a42f585e90b0a008c2cb808f04d60a0c3d8802708de00da047c01b0182009a034c539004900f64078824805320a401180a1049a09ca00ec007102a209c200857f105220ac014801d006b0484093812b103e208440b836511c500a641384010afe0d5c1a3833b06b22084416882f118e16541c6854d0bde0e442d485b9120624c428f401d904e001c40a857f1056007c41482b705b6007400a826b04da008c1638021105e1b442bd85ef104606142d68824804320a445c824f04a2208c40e85390ac5007e3c582a7104900760038815104e15fc414882b0802007c3c582b7059e0b6c014801d004200d441782490b5a1b7c2f785eb0046165c2c68387071a09ac48188e3018214741d783a8806b15fc41488b9049a006c05f80c1017609cc40b8819004612fc47b82c68053001c40a88270afe20a44108019018220bc13585ad00460b1c36885ee804320ac15b82db004100960c2882280432054413857f0802061400e401f800e2054413857f105220ac41282a7056e0b6c00f882f00422084060826b00460b1c368857b030a208a010c825104e15fc20081850039007e0038815105220ac41282a7056e0b6c1678019104a209c2bf8401030a007641588271046028429c88c7058d00664848820800f001c00c8021003a20ac012801f005200d419e835d06b60d24417882d007a160a033c0b7011100f64108473104a0f041df851d0a36143c09289310d0e162c2e08185104500d60038019004200744158025003e00a4412805500d207f416b892c8053209403480290afe177c01a8321030a208c1158611105e0cf406b401f800e209400c802500aa007441582a7004201a4014808f003e00d4104803d03ae080a01ec01900d2001c41280290042007c01a82c5003a20ac15382990571007e00c801d1056001c412802900420a9c012805500ce0d24416835b10420cf4417801f0aaa049418f854a803f00744158019000e20940148021054e01a414c854d003e00f416282b8811f20ac412805500ce0d24416835b10420cf4417835d0a82165420185f50b660614411406780d2019c04781d7040d01560f08054811f20ac14c854d0576007c162803c80ff075c2ec8055040d019e415820905ae00f415d801f07ad01560ef81dd0155009600e882b0042001c412801900d220a41aa8025128200fe415882906aa15fc49682d705b606140fe807f0206208c0f0882f103a08ac30f80b504d900ae41583550afe23c434f402580320074415882906aa001c41282a7004201a4014802b128624b401282c5105a00f42ca801f0a9900ae4158355015e039c08282ba804b20ac3e482c700620b6c0c280a0803b00840038825003201a4014801d004a00ac41686410dca00fc2be8581006a05ec10480551052019c410834501a620bc0eb8549011e2074059815902ee025440f8141028a242c40c4095905a19041cb81850135023e0128019000e20940148021003a00fc2c08055105206140304067800e209400c8021003a0094014803f0b0201544148069006a025433c802b105a1b9423984c1096e205c40f8067103a02c403b808f00da01bc40c84ef0c0218d41c0843c80cf00740038825003200840128029007e160402a8829030a))) ((.seq (ReplayFast.packedGroup 6 0x1d243a180810ec6001c40a84c307fe1cfc4168757004620bc3c28033103e160401087610f0e20a43b682e70efa04b43a58525011a02fc05d80b50e4e205c39788190e660d9425684df078a0e9439e84790ae60e8438b87390cce0ac42b083d90836045c3b9875d0156163c21980710e461d9c3a6872d0e3e04dc1e182f3072a04e617f80e0826f20b43c088150066207c39d85810e36191414987710a961ddc1ca87130e1104b606087b104de085c074c31103fd0266003881509860ffc4168023105e00cc40f8581004220a400e81df055e04bc183821b05e60bd414882e305c2023405f881706ca0f1401680970aca02ac13940978382062c11481b4811b0994414400d800e2054019881f105209e43cd8023105e20b4184801d03ae001c40a8033103e04b407482f905c20b8c1ff84c310520a0c04681510a4a053c0a6813f05120a140408021025e04dc02f8045013200342ce8967031e258a006c015001a00744148021004620bc0eb8289025e209400388150b0202a404b81e9027215bc32f854a8153093c055881d0b0a0e6a04bc825105e059413e832d062e0ac42b984ff09aa207404b80a88273017c412882f02ca0a0414284c303ae1604188830f03c607a4411856d0ade08ac016849b075a199c313810f022e0e6c03c858f12cd04de412881903ae20bc2c081ff03760c440f1856f1046197c115854b0c4e1124228839107360ed42c783810c1a10fa096c01d03ae008c010882f105a0c2417a82e505c604b402f806512c60114027818f000104be0ef8204825b0a240fd4117902e103420e408d80d61ec2040c007102a130c1ff8023105e20a4040826b04e6006c06080b50156147428d881d0b0a0f8c1cd4081800e20a440a84c307fe00cc40f882d00d200740eb8023105e16041418309065a0a14140828905e60bd432282930cfe023415881090a3a247424b8659004620bc0b28007102a1604322854b072220b4172801d03ae20a408b805f00ca258c125831703be07a42b68977005a0f64087858f0102259a08bc01d03ae00840fd410980d605742764023800e2054019881f0b0220a401184c90242047408d80c7102e20841b2846f07fe1b6401483c30a3a0f141ca83910a0e0fac2858903005a0e9c02180fd0c9e1094416867f0816101c034864501c608f413f826a8047001c40a80330b0220a400e80230a9e1904322882d047a0424410806b0182074c07d4109905220b411e881f102a0ffc26186d9005201a41358829105a08f418481d305e5012e412809b0c9e0f642de856e8047001c40a8033103e20a400e80230096208403580c103e6085c1448171003205bc079815f0286051440e859f0b221b3432088150b0220a4135826d04861884355868907b2028640a809b01be028436140df902a026c2e581851045028635781850149026e41283a10491020e03e841080971b3440a882907fe130c0148125009609ac120881909de11ac293404b8b3e1644366828904f207cc035879b1201008e00e81d7000e2054019881f004220a44168023104201ac060814302de085c0fd4023905a001c40a8829004600a411e826a80531b64060809a804720b4414823d05120c24003881507fe00cc40f882d09861b64034801d03ae160401082f30c8a0a4c33f808d0c9e209410281dd022e028448f40219052007400388150afe10040108035105600cc08f84c9103e20b408e811b018e205c410836508de1bd403483c3078a247c28d891d072a0e4424a83eb09f20f642c6854f047a19140e982f305fe0c240718407084a010c096850b105d008600388150afe100441480231056007c15b82cf05920b6c025882f0052008416388cf002a02fc06080bb103e006440b88190dda12fc277845e8097001c40a857f003a008c415801f10520adc16d82cf0802012c163854f119e1534368881f0722020c06f882100d603040b8801902de03cc135826d02be056c0a08145103a090c40c86a70c421184343868907b216e41b686c308aa0fd424c83a10cb5037e36884011052037c13582430482206427786a70d0e1a2448183d912a201242dc83af0bea0dec1fa40df880202fc05d80b5102e206440e84bf0a162542041c40110521a8411e826b003602fc0608817104212fc28d4023800e20542bf8829003a00cc08f881f105a020c41780230a9e153411e864501be208403580c10f6203ec10b81f90cd1037e40a8829105a207c11e84010dea130c0348109102a0e4441780df025b20a440a826b04e6006c05f80ab102e01cc1b288e481bf20a4060826a804720bc41688290046176405580df104201ac06088b10f61037e414882f0bb202ac2c685930b2e179401181d7105a20542bf8401098601a406f812d024620942b683a107b2023448e412d84e620a2094c39b1039048e0ef882d06120a1414482f5040e0b9402f8065031a259a06fc06b01821ec410b82830606081c137831105e9020e00388150afe047c4168033103e20a400e80830a9e191411e80df104201ac06081d301f5037e414882d047a205401e86d7103e1004261806901be0424135809b8036026a084c829105a08f418481d305e5037e41480c104d601ac141828902f2056440e818501b1020e40a857f007a20a40eb80df104201ac060814302de085c1418083040d037e40a84010dae) (ReplayFast.packedGroup 6 0x57c40e8145013603d408383d908ee1a2421484da81c720a40eb882b102a13bc23580e3105e0a8c05582b703d20b5c10240e387fe167c2c8855510560494369851f0d5601ac34481f307b20b5c496809a81a3006c05f80c1017602d440b88211032207425f83ff09de0e6c2924099905620541c9881f0242167c2c881d705060b6c144892d104a0264410806b018205c40798019037605bc0af881d105e15bc0a081450136195c32a881907b20af42148689019611dc26d4099905620541c9881f02420b6c4968825013212a41d7890e813320541ff8098815f04943698526813309e414482db105604842cf859103e60adc03582a30f3620bc046c6d31201008e006882b004220a400e8007102a20b401182c7047a15e41ce88250a920a9c08282bf05ae0b6c34f801504d5008e4168829047a008a015c82b000e205401b80350569008e00e81d7105a00344158829000e2054011882100d6049c046857900562092046c00d105620840938829018200740358021000e205401b826b05060b6c1448019125a0af40ff882f104a0aa41fe4023905a00344158829000e205401184c5096a12fc40f8817052602fc13582db0569008e003881507fe00740eb882d001a20ac0108829004615e4412808d105e1bfc0ef812f05ae0a24488826b04e6006c05580ef0a39023640a8829105617f42bc8825073a0ffc027826b002a006c06080bb0056146440c812109ca207a027c81507fe20ac16d8289125a081409581e103ba205c411836508de107411583c9093218740214023800e20541ff801d03ae20b4006882b004220a401b8035004620bc15182bd06160b5c16d82f904d609cc00a80e8804720a440a83ff03ae20b4011830b05b60bcc135801b018202ec28c84f11031008e415803505690036414801d000e20542c08033103e008c417800d0a9e1904416823d009e208408d806b018205740b8828304c9013e011882f000e20542c0800d0a9e19044168829047a153432283910066008400e83ff0986013c04c881706ca0f14016808c812f0bcc17f80e2811b20a4417882d047a0264046849507d60e9c04b8272814b1df4173877a812f093c055824d103a208c2dd839a80b307a40ff400f801e00540f38059041a07fa046c829105a08f4139881708de093c055824d04a220741f6882306e2115c22a8499074e16ec1ec84cf0852149c205866f015d020609c82f2809f20a44168815047a074c41782890612130c1ff882d103e0bcc0978069104a197c2b781e904090036011882f000e2054019881f004220a400e800d009e208408d806b018205740b8821703e5013e4148081048220642cf882f102a0ffc26186e309de11ac293851b009e02a4494408183ae20bc41480811042046c03580c102ba05c410b828303fe09bc0f480aa8103167c2c8882f102a0ffc26186e3010209e4027846f08ca205c40e811d0201013e40a84c307fe1b8c2c88581009e047408d88170a3a146c1b2893107d60f12027c59f0b22075c2c0804e810320a4139826b011e02aa027c6e309860ffc417882905060a240978825009e02a41cd89770c4e24c428d806b03fe06ec0f180a4809f130c1ff891f0a4e0554084400d905220b411e8007102a003426485810066207c08d882107fe047440b836507860e44011882f1052013c04080a904e502060038815003a16040198023105e20b440f800d02362084264811d102e0ffc1b283c3072211bc02783c5005a075c414852502a2023405d881909be0204183821b05e60bd414882e305c2025c1d083d90b0a02ac1394097904a077c15780968103001c40a8033103e003408d882107fe047440b846f09921494414801d0b02008c417882d009e023405d881909be02d4399872f02a21d0c48f874906ca0f0c1c8812d0ec60f1401687170a8e1dc41ca8713018e1cdc3a5872702421ddc3a0878103ae1d5c3c2873b00421d843c3876d0e3604bc0ff8753104a15cc0f181e907460e8415886670e9e1d74055873d07b21dcc20d81170ece161c2c7843300e21c8c3be874d0e5a1c7c383404f800e2054019881f001a046c41083ff0b02132408e881706ca0f0c2a38771072a1c4c1e2802d072211bc0908777018e20b400e81d7004620bc39d80210e360c241408289025e20941d1808100be0194027852502ca043409b80d112c60be209bc82d12c60bd2086c82f055a08bc086404f905a054417a82e305ca258c022818f009e0002040c73d105220bc09788250ea61d8c38b882107fe205c23783650e6e1d2c3938741105a1e043ab87850ec21e1c3b681ff0376078c3ae80ab0ade1d3c4118767056208ac3b9862706e20ed429b874d0b46161c3be808102ca113422484530e8e1c9420e84250e5a1ccc333807100d21c7c3a1870481030ac441083ff102e11bc1b2882d123e14943338151022e0bd4189810c801b20b400e81d7004620bc00388150066207c0108829001a208403580c10f62085c14181ff03d202ac11e826e801b20b4414823d004620bc0068099102e11bc0038815098616041ff8829004620bc0068099102e0d941e18391105a00cc40f812d0102050c0a88525015209ca096c0150119026641480bf04c902060068023105e20a404080a904e50206416801d03ae008404082f5060e07ea040c01d03ae003404c88250ea6))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0xcc2c0800d104e047c001405b905a0bcc4938247103211b431a40178c8a0a4c33d4003902a160441384010dde15042f485970bd6161440f8003002e006c0118821016602e405e881d1032205c1b285f7098e013e4b888c511ce106c227843b071d008e00d86ef102a10042618027016602e440e801d1031005e40f8003102a209c20086ef0a8216042f48599105a005c123823b048a206423686390c6a25c440b811d004620840a180dd02ea05f4181803f0202011e148881d05ee184c16f882e804711b440a8581104e100437785410bd2165c2f58585098601a4014882f003a20741318022805316e448183d909be149a00bc81f0006209c3778815080216042a085e90b3220b42f580171042046c0a18029105e05740ba817d06060ca417982f50c8a0a4c14882e1007e19ec34184b1056219642d885ab062e0aac411403f8bee205c457807900f622b2014c815104e1bbc20085410bd600f42d981851045005e40f8003104e1bbc40a84010b0215042f485970b3217ac2c2882d12aa11cc261802700d2046c008882f02ba005c40e802300b6097440b810102fa0bf40bc82f500ba018c4b14023903a209c3778815080216042a085e90b2e130c2f5858508e6009c417815d0046205c03b810102fa02b449f81788047209c3778815080216042a085e90b2e130c2f5858508e6009c1b285f7118a0f141e18625005a0fb42a385ab074e1f9433d40178dde2054261840108e6009c40f811b105a01a42a0839b0a4e007427c80170c16028c4b88162803b11cc40a84010736149c03084df07b216bc0c28824802320b4377806908e615042dc890307b2149c26f80170c16028c4b88162800720540088581104e1004377854112aa17a42cb85eb0b0a20b411e801d1042030408d814304ea008c13388270dde205420085410bd217ac2c288cb0b6616e441183d904a6207423385150006116c01484b1098e020c40b400388ce10a421688190c16000c31f809f0bee028c08a88168053207440a845708b60dd41e2802d09320e9a00ec6ef080211cc2618027011e1f8c13a801d004720bc126824f005d00763778473004e1ffc2a085b30b72240c41183d90a4e094c26f84cf103a182c22d863f0faa17dc2084011904e1bbc20085810a8217a42cb85990bd616144168955050609e4008801d1042046c0a1817302ba057c0ac80dd105e20742dc846707b218dc4628639102e091c05e80a70c1500762c086ef0802150423984c3004e0074010c0b3017202f440e8819102e0e6c1b285f712e2149c21c841a803b1bbc2398027023620b4034827b04f20cb41418541002e007412389710c6a18e440b80dd02f20404457805d00c6207403d80610c26186c41781ef12c60c6200ec6ef08e6009c08d882d00d209e418482f305ea191414982910cf617dc40b8101115e207403c807b07360004293822509be088c1ec82e10b7220ba00bc82d0a8220641228003013a182c0368971102d004614283090506160441384010dde15044aa85e90b2e166441685eb047a005c41080c10236050c0b7817305e60bd4008805d00c6055c14881a312ce074411a818f12c1005e13c83090b0a11cc2618027011e200c0ec811b0cf617dc31988170202022c40e87d50736116c22a8527099e0db41ec400d800e2054414801d001a0d541af834d06820d844158821105a20bc2c0803307fe130c3208029103e01d42a788170b22167c092811d011a1484235846509ea206440e824100da000c40d8090801b20a400e8007102a0084006882b0046013c00b8579073a20942a482a7020a191c15f881f059e0b5c16d8121015209ac071882f007e2084035810301d500fe41480a904d6090440c839d07fe00fc0238366807f20a4054826b048608f43698241103213bc353868708d60ffc2bc88251206147c035803e815315e44128015007d005e0278023001a20ac0108829003a001c40a854f119e0a642a6881f024202a4410806b018202ec135826d002e20bc1518019059e0af200bc82910420304035882b0242034416782c305ae03cc40e806b03fa03640fd81af0342005a068c2b5105502ee415881f02420b6c15a40a9905604841c8882907fe026419782c905ae0b6c054882f054602ec120881909de11ac07180bf018209a40688817097e20bc28d85250d2605942c581e9062d038e414826d015607a40ce8204817720a41358273002a02ac0f481fc81530ffc4158121105202a425f8817017e09ac13682430f360224080893900de01b440e807d10321884285845509de23e2054c829015209ac00d80c101761464277881881531b4c4148243047a090440c84ef0d4e1a1c235890481330ad4415405992622412027c023001a20ac010801d000e205402c8579104a013c410806b024e00fa027c815105220ac2fe8579104a0e742c8859f01a2075c1ff804f04d609b4120881909de11ac04c882f015204bc16b892d122204c4292409987fe15e441281250da602bc28f84c500d600fa027c82b05b60a24496812f0262013c4174059800e205441480230b22167c0688555003a075c006882b0042152c1c9881f02420264135826d048608f4120881901c6208403580e9105e0064055821700b103a640c85910b3e0344410806b1056207c090859f0b2207cc10b82d702e203cc0b7892d056e) (ReplayFast.packedGroup 6 0x22419180ed06360bb407040218ed61d943ae806f0e42006c31c8085089a11243a887250e5a1c3a00dc765070214ec31887510ed2006a005c82d0022012c417882512ee15cc32881650a2e01840f183d90b0a15b401686530bee205c08e800b00be019401088af00f604dc4b183310635008641782fd0646046409b8317045a043a00dc06d00de1cbc39084410e0610ac39540118bee205c08e805502160812005c5f7102e0474416800b104a012c2b986530ca225dc41783d902ca161428b856d00c200b40f181ff060e085410782f30222033c044400b902e04740084009800e20540068001000600cc40f8581023600242a7854d0c8219141ca8391001620541ff881f09861bc4416806900d611cc05980bd103a205c1b285f7083601c4070821303a6205c2fb8061105a1bc4239802303fe018c0f18613105d002e40a8641105a19142c0801b03a601ac005821703f5002e40a83ff103e130c378882d00d211cc005806312b1006e40f85f70cc2074c1ff84c30de201a408d806b003620942b7802102fa085c1bf81ff103a07940304021823601ac26183ff0de211cc0bc800b02ba057c41780210a4d002640a84c307fe1bc4239881f009e16442cf80730011011e0218047081501ce05980b9103a2064023c39b129d0026320811b00d6205426183ff0de211cc2c080470cf61a1440187e5100a07cc10b82d7042a01cc16084f5028205a406580af1032044432c860100120e92023c59f0b2219040eb811b00d6205426183ff0de211cc2c085f7008e01d403984f5028202bc2938819105e0e6c30084af0d56208c26b85890a760f641f783b480eb085c0f940738b22046c035881509860ffc37884730b02002c0bc815d02be20bc29386991262037c362404f903e046c416804f00e620541ff881f09861bc403481d700d611cc2c080b3017a207440b806106ca17dc20d83c3002e018c03883950a8e184c070867b105e084c4924073902a0ffc26186f100d2075c03584730b02011c031800b042e07ea031c247047a18f2023c3ff09861bc4034811b00d617dc00d8825008e05f410b837f00bb07fc0dd881d0ade018432781e3105d011e08d806b02f20574023404f902a207c0eb811b004602f40274023902a0ffc40f84c30de220b403484730b02008a027c4c30de220b40eb8581009e005c4ac404f87fe130c378882d00d2075c03585810bee01d4417801b104a193c2b78047042e06ea023c82f104a193c08d806b09860ffc3788473001605e40af852707c6008602584d10d91006e08d806b0023042c0fd400b82360042000c007102a160408f882d001a1bbc2a080030066207c02e8001048e006c410811b0286074c11d8245103211b431a89710c72205c06e80bd001605ca00dc00d000e20542c0811f105a0004123805d0dde10042a080030066207c23984c30c6a25c431c8069102e047400d85f50a9a0e440e9823b004202f40058010804311cc01385a50b4e20940c2882280371504416824708e625c440b86ef0c7218d4261840103ae165c2ec858d0476006c01080b1025207aa00dc817023a20b4377806908e61504005801103d62474400839b07b220bc40e83ef0a220dfc03b8263076a02b449d401180d603740bc400b902e0474416817d06060dfc023803e8003017400388150b02047c416800d000600cc40f800b104201ac08d80010a9e00442638817017a074c07d40119042205420085410022006c05980b9017a207440c881706ca17dc0274011903e20b4410811b00d6074c07d4001903e20b44108143023601ac40a858103ae00442638817017a05bc0be82170606022c17982f500f201ec1488001044a088c17080628023075c40f882d1042050c08d88150b021bbc2008011003602f4011c81706ca17dc1e1801708360e5403880808023075c41688210286046c03586ef02de01d410b80628017017400388150b02047c00686ef080215040018033103e11cc00585f50a9a0e4403987e10022008c05e83d50b4a025440b4073902a130c20080270b4a169c4128185104500463778541102a1604200881f001617d441684c300d201cc41785a9002101ce40f882d102a160437781d300e9004608d86ef0a82205420085f509861fc4008400b902a130c23986ef080216042cb858d001600840f5891d07360f6440e83eb01620f141b288168043130c23986ef08021504010400b8b1a17642cb81d7102a100441686ef098601a423985810a8201cc417807503d624740b2839b07b220741f583ef078a0ed41b2825f0016205c08e80771226040203ac82d00d6046c0ae817902fa0c0c17982f50522005c170803e80e711cc41686ef007a240c400805500d61ff408d8207042e0c1c0bc82f501ba1fec362405d800e20542c0811f105a00340018033103e08f402e882100d6046c0a180c102de085c141827500e6153c0e980fa80e717640558063905e01fc01e405d800e20542008033103e160408f882d001a1bbc261806908e6000c3fb891d03d6150402e85f50a9a0fcc1c8807307b20f142d485a50b4e0d9441788251046205c126880703a602fc091827480bb2054200847309861fdc0f587ef0dde247440985410b02165c2ec858d07b220041cd83eb07de20bc40e83c7076a02ac0f180b50a8e09d433f832d10220c5a001c007102a))) ((.seq (ReplayFast.packedGroup 6 0x20542c08033103e000c0008009104201ac08d800f0c821b842a7800b03e6085c10781130022005c0a0814510321804355801b098e205c05e817101ba18fc31e83810b9a01bc21e401b904201ac079881d00c2044c40a858103ae1b8432086850cf60aa400d882f02ba078c00c82010c3618f200dc8150b02190437086850b3e164430986890d661ac405083d8802f044c410817302de057406e80c1017220bc07b88188023001c40a800300122084035800f0b0219042a78033103e07cc10b811b0286036c0084015875e15b2008c007102a00cc40f80091042050c00680030002003c2c086410a9e002c370881708e2131c00b80108017167c0eb86e10c82208408d806b0b0217dc03a800b102e03cc05e881d02de05c40308141028a057440c882f0c021aac34481850095003e00388150066207c00488210236000c03580010b0200344168143001e153c2a68645072a0e4400a801b017a05bc0c0821706060384036806f103211b40e9802103fe0bcc4128247047a008c1c0863b00b620bc32f81e90add008e21e896f09f5006e40f8821105a050c08d881706ca11c4263841b00e203840e9818105fe0bcc0b9815d01ba20bc36a8062802b191440f8821105a050c08d806b0bee205c05e816f02fa060407280c5007e074c11d80fa801f001c40a8033103e0024410882d0286046c001806b0002160400681d7001e205c05e816f0306085c01081ff104a06ec2b7856d0ca2194c327802d105e057400a400f800e20542c0800d0066207c0018001001220b40eb800b1042050c08d806b06ca11c4263800f0daa20bc0ae81730306085c01081ff104a078c0f480610ade15b440e86510ca600b4021810f00ee1812007c007102a16040068033103e000c0008009105a075c00588210286046c035801700360e241c2847108da0f0c40b881900da003a00dc007102a1604019881f001a000c0008009105a075c00580171042050c08d806b002202f40b7821703f5005608781e300ee00ba008c007102a160400181d70066207c0048821023601ac000881706ca106c038800f0a9603240fd400f83ae0e54070821303f5002e4108143023601ac2fb8011102e209405e816f02fa085c080805c8013001c40a85810016153c320882d0006003401986f109860ffc2398009123a146c2a68391103e01a427c81d3072a191448f80010e36003c00a8121023a031c33e8817092e0d9420d807111ce025c021844d00c5005641681d3102a0ffc40f84c30de201a42398581002a091c11e8063048a18d40278381070e14ec41783c51046059403983eb03c6189422684490882181403780e1064a084c0098317054619f200ac8150b020ffc40f84c30de220b403482f3060e0cc40108825009625dc41780130ade07a41024013905e059424b82b10a2e01840f181ff062e0c6c02f8065088d003e41681d30cc219d43bb881f0bee205c08e87750e521bc426183ff08e6247428d882d00d213e43a187130ede1e043ac891f0e961d043b0873b0f0e00443a98825009615bc2b589770f0a20bc0f48027005a12541d680a502ca1d6c2dd87170e7a11e43a385170ea21ce40078015016e02c405f81ff0e5e1ccc183821305e603841238012801f20bc0b287470eb620b405287850bee205c40f811d0e521d0c389876f0f021d643b0873b0f0e003c123823d048a1cbc304806f00261ccc225845308820e0431c40138ed61d9400986390a7e1d3400d40138c6201cc226844908a20e3c3b387250e5a0da43a68700801f20bc2fb8817103e047441682f305fa0bfc1838331115e03940ff807b01f2017c03289630635002e00684730de2001c40a84c307fe002428d891f0002000c2c081d707c6002c2c8808d1262009c1cd882f07d60fbc288881d078a0e1c1da825f010a25dc412400b801a11cc3788007102a130c1ff80090a360f8c48e891f0002000c019881f0b02008c003800d102a00cc00180010de211cc004891f09860ffc48e851b07c6002c00a8013103e20b403481d70b0217dc0088817104a012c08e80b10ae6194c3288977105e207433083d902ca01842a5858503c60e542b681ff005a0cac10a820b021e003c18d805700f6258a047c44d0085002e00684730de2001c40a84c307fe002428d83e3123a247c00080030066207c2c0800b0047008c090811d01cd008e40a8581103e1bc441684c3002e0ffc03481d708e6008c1238063009e20bc0b28073010a20942b986530ca225dc28b83d900c216140f1856d062e08f40168331064e0cac31a810f05ee07fc1c3811700f6017c0328962810b20bc02a812f055e22d2039c61b04c62072027c04b0d72008433e82d7054e0b02011c8150b02207c378882d0986005c1ff806903ae008c1798301060a0c1c1988021104a012c2b986530ca225dc41783d902ca163c2c285170ada018401681e3021e04440ff831b00f2030c02f806512cd008602a82048017001c40a8033001a1bc426183ff08e6002448e851b07c6207c416806909f21d0c3c0800303ae1d5c48f874b0e8200043b0873b0b021e1c38d85f70e52205c08e80110ea6209402585730ca619444bb8785105e198433587730e7a11e41ec80a502ca1dc42a587770e72163c2c287470a2e0e543a6856d00c21c4c01681e30e2e2384399800b048a091c11e872f0042) ((.seq (ReplayFast.packedGroup 6 0xac25f88170bf202f4044863500da0072015c1f50dd220541ff8473005620942d685ab0b5e1694417882312620f640ae8527062e13fc12f881c805720543f083ff0fe6004c1e28365005306141bf802e802700b446e40119192209a001c0011056003400388150006208400885790afe2094413805503ae081416b89108023000441580031042049c0068007102a00442ca859f104e01ac0f9821705ae004c367882f05460ada009c82b1042049c07980131039008e0a0801d8c022062009c82b024e0adc48882a30552209441785730c261a2428a86c88023001c40a800d000220ac0018821024e20b401b801103ae01ac00981fb05ae0ad2009c82b104201ac0eb882d024e007c2f285970bb2163415d82cf06160b5c07981c3022601fc40e8819104a008c030856d07460e8432e892507b2184c21485150d8a115c268868d06e60be4123843e8023001c40a8001105a00dc006882b0006208409388270a82100400f85990b2e164c2c68011028604ec0a481470296207c1c9854b0026128c23d84b9102e02f415e832f0592022c1bf807d103a018400e85eb0db619740c280238ade209200ec81d00c2209c00f8815080200740c28824803b207440c846d104e232c2d885af105e0f640ae84290d8211141b9845880272064236881f105a20544158821024e0f0c1e3837d06ca205c05e82bd059e0c2c16482d10112022c1bf840900f220742448445087a1244214824707b211d417c804901e2259c0b840119056209c00f8541105a208409382bb059e0c2c0b9892705e6057406e8819048e20bc11e86db08da18e2001c00110560034003881507fe000c2ca85a1104e00442bc882500420b5c488892d024204c440f84e911d900460018595104e0034374859f0b2216842aa8007102a0ffc2398001105600d42a583930022004c25484bf075e007416482d700a2081401083d90136006a00ec82b056e24b4154856b1049004e40a88270dd20ffc239882b11da009c28e808d0d4624c441783eb0a0a144415183c50cba0e1c00485710c6a18fc41282670109004640f8595104e20ac40a83ff006a168403581fb042e0b5c1078011097e205c05e808b01120adc15a80ff01aa04d2008c595104e20ac2d0806b03f60b5c40a83ff006a167c48882b7104a0a8c154882f0ae61384057400f902a0ffc40b836511ca107420d8499008d000e003881507fe00342398001105620b400185790afe0e74412882700aa0a9c0eb820506560b5c0188911024204ac098881f102e0d941e4802d030a0014411892b0a4a14ec06b852d04560fc42c28952800b12541f583a6800720b4003881507fe0004415800d006a00dc00181d7001e001436e882f05460aec16b82050042006c0f48825074615b2002c003105a003c008806b000e2054006800103ae00dc1ff8473000a12d428d84eb09ca2064015830b048a0bca002c003105a0014007801100d6001c40a800d000220ac0eb803707fe00d440f83a9072a0e4400984a9097e0ebc40b813305ae0814010801b002f09244124013903e2054415882d07fe11cc48e851d00d2005c099830b065e0b5c179802100c620942b989770d72004a00bc81507fe207c416806908e6205c1b288e5083a106c24a808f00e2018c0404011800e20540eb83ff0021003e0038815001a00044158003000a20b401b83ff006a11cc00f85e50b2e17642c682bb0592003c00b8393096a0f1c020851b07d6254a00bc007102a00341ff882b006a11cc1d4800b06fe005a005c81506ca002a007c81510560ffc01a801f05760b5c18585d90bca15040eb882d08e601ac3fb87e100fe081c31b805b104a15bc00d86b9028605542b6881f0a4e0ecc4714003800e2054006882d000200dc1ff882b006a11cc41387d9003e16642cb858d0df60af416480030076014404983d9104616bc0c28824800700044158827003e001c40a882d006e0ffc01a82bd05920c2c00686fb0fb211cc001881f124e238c1c984b510320d941e384e506fe0fb4293881d09fe0f62002c007102a00344168001006e0ffc415803508e60024471881f07520e5400281d700560b2416582cd05ae003c0088205004201ac41288d700361b742e482490ade00b41d782a9125601a4285851301c22074021810f06fe01dc038842480372094415882f03d20a8c32e856e801f20541c8839507fe0024471882b006a11cc2f285d90b1a003c00588170202005e028881d07b20e6c024836d03d60ebc1fa400b902a0ffc23984bf11ca07ac48e83eb07b10016003881500020ffc00488e307520e44006882d006e20ac01a8473104e1f640058541003e164c2c686fb00760af40138817059212a40808051103a0f641cd836d12ea147c002836b086a020c22e4011800223fc015400f801201ac0eb882d103e050c239882b0a82007c2f285d90fee1f8415e85f906160b2c16b84bf0fae0bcc070807f048e1f4c412856f0c72109432e86130085002e003881500020ffc00488e307520e4440f88270b321634001400986ca17e2001c82d000e2054000803707fe20ac01a8827003e0af4185892710320b2c164832f001a1bec2a087d908e6050c1798247047a08ec31c80dd000612d425f83a9102e0e5405e808b05e20392001c6fb102a0ffc2398029105e007403986250b6e0c5a000c00d000e) (ReplayFast.packedGroup 6 0x7102a003400080030b0215e42bf839d1056209441382a706b60d241aa833d06ba2084416882f08e600142a481050c8e207c0908009097e0ae416480288013205441083ff08e6146c28e84f30d361a5448185070b161afc009863d00120f22002c82107fe20bc41285910b3e0494046851f09521a64498865b0d8e172c01240038002003400388150006233c2a7854d103e0e44002882b058e0a6400a81210dd600444108355067a11cc1ff882f001612fc1d78817002e0a9c15c82c906fe007440e88190a16021a005c81510420ffc239851b0a3a023434d86950a0e03f42c586bf002618f400483c4800b20543798641105a00141a88337104220bc23983ff0986247c48e850b1206012c40e800b102e047400785c1030a208a002c8270a8222da001c007102a0034000800310560054410847307fe1bf401a8005105a15542c8859f0022152c19e882f011a049425483af0a3e005c34c8931054e00642e581851045006641786c70cb6061410e4005802a208437e83ff08e60d2419988270fb220bc2cb858d000a16e401d8903096a0f6428f8053103d00561a5835b002220b2001c007102a003400080330de6207c001882108e60ffc261891f0a360f8c00a882d0c82164400881251262009c41783eb0a0a0fbc19e83c50cfe0e1c15883b50cb206142b64015904211cc379881507fe130c28d83e3123a247c0028827066e20bc2858903009620742c2800b102e0474007c37f04f2061401c400b86920d34379881506ca17dc06683c50ace19f2002c82108e6146c1f1858d1002009c41783370fb1000e00388150066207c000800d0de6046c0018641023e1684008854b06b60d144178005098e0ebc00b806b0236034c107837f103a0614030400580d619ec33f85f70c9e2094069820f0051000e0068007102a0004379882d06a20ce44178827080215042f5803d0b6606144114001801a001c40a80011056000c00c882108e60ffc00585790afe0e744128549054e041400786e90c8e207c09082bb05920614030881d06fe0d9425f83c90a3a00b4002400f904e209402a882d001e0b5c0e98204801f20ac41282a7057d002e0038815003220841ff800d08e6000c000882b119e00d4163854f053215343748011072a0e4404c832f05920b2c16b800b00362094007801505460aa4417856b01fa0ebc0134015904a00441c8839510420ffc00a84a9075e15ac124865c802b2084374881f08e623b428e802709ea013407e85bf0b76039441781fd040a208c06180c503aa059402f804506360c5c113823304b6088a007c825102a0054007401b902a20ac40f882107fe0154153802100362084374881507fe11cc1b284bf078a14740078565092a004a00dc8210dd211cc40b837f003a207440c860109de147c0e9850b07361434353882f0d160c6a007c8210dd2207c40a83ff08e623b448e851d09ea13bc34a80e11032102c2c5806d07b2003c1cd88170a0a0024021842480172054415839110421ba41ff803508e615042fa801b104a16bc2d2800b00a20f6200dc8210dd220541ff85410bea11cc00d84bf06fe20740c28060803b01b4033401b902a20841ff80270b4e0614411401980060004415800d000e2054093801d119e0b1c14c854d0036207c1c8801100d6006400f82cf05ae03cc0fe881d00aa018441281e503c615b441783a10d9e03f430983d90d121454362401f856a20aa00cc815105601ac09385410802007c37385f5057607d4167832f003220bc2d688251056049c03580f3103a0614030401981e62074089815d00321b040b980230c710046413840100210076000882b024e000c0068007102a15e42bf839d104a209c2a48055054e01ac08281fd05ae0aea00dc007102a0ffc00680011056049c00188cf058e0a642a6881f07220044035801d01320b2416b81fd00aa00ac41284a9075e092400d402b902a0ffc00880550dd211cc41581270056205c05e808906fe01b440e881900c213bc0f181bd105d00ae412881507fe0d9425683c500360e8407e8058803b205441586e9103e0ffc0938541003e17d415d832f059220543fb882b003e15043748473024e))))))))))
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
      ([0,12,48,21] : List Nat) ⊆ d) :
    ∃ w' d' : List Nat, Wedge.Sheet (ofZ z) 6 w' d' ∧
      Higher.crossings (ofZ z)=6 ∧ ([0,12,48,21] : List Nat) ⊆ d' := by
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

end C6Projection

namespace C6Projection
open Wedge Higher Higher.Glued Higher.Six
open scoped Classical
def hitCompact (z : Fin 52 → Bool × Fin 64) (n : Nat) : Prop :=
  ∃ i : Fin 52, (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1=n
noncomputable def rankCompact (z : Fin 52 → Bool × Fin 64) (n : Nat) : Nat :=
  if h : hitCompact z n then (Classical.choose h).val else 0
def ACompact (z : Fin 52 → Bool × Fin 64) (w d : List Nat) (n : Nat) : Prop :=
  if n≤128 then hitCompact z n
  else if n≤192 then n-129=(z 0).2.val∨n-129=(z 51).2.val
  else if n≤256 then n-193∈d else if n≤320 then n-257∉w
  else if n≤980 then (n-321)%10+1≤(((((List.range 64).filter fun x=>((List.range 6).countP x.testBit%2==1)==(decide (650<n))).take ((n-321)%330/10)).filter fun x=> !w.contains x).length)
  else if n≤1108 then rankCompact z (n-980)/2%2=1
  else if n≤1492 then hitCompact z ((n-1109)%128+1)∧rankCompact z ((n-1109)%128+1)%3=(n-1109)/128
  else hitCompact z ((n-1493)%128+1)∧rankCompact z ((n-1493)%128+1)%5=(n-1493)/128

theorem idAtZ (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    Higher.Glued.idAt (ofZ z) i = (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1 := by
  unfold Higher.Glued.idAt Higher.Glued.slot Higher.Glued.layer
  rw [colOfZ]
  change 1+(z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1) = _
  omega

theorem assignCompact (z : Fin 52 → Bool × Fin 64) (n : Nat) (lo : 0<n) (hi : n≤128) :
    Higher.Glued.assign (ofZ z) n = true ↔ hitCompact z n := by
  rw [Higher.Glued.hit (show Higher.Glued.inside n from ⟨by omega,hi⟩)]
  simp only [idAtZ,hitCompact]

theorem chooseAgree (P Q : Fin 52 → Prop) (dP : Decidable (∃ i, P i)) (dQ : Decidable (∃ i, Q i))
    (e : P = Q) :
    @dite Nat (∃ i, P i) dP (fun h => (Classical.choose h).val) (fun _ => 0) =
    @dite Nat (∃ i, Q i) dQ (fun h => (Classical.choose h).val) (fun _ => 0) := by
  subst Q
  have ds : dP = dQ := Subsingleton.elim _ _
  subst dQ
  rfl
theorem rankCompactEq (z : Fin 52 → Bool × Fin 64) (n : Nat) :
    Higher.Glued.rank (ofZ z) n = rankCompact z n := by
  unfold Higher.Glued.rank rankCompact hitCompact
  apply chooseAgree
  funext i
  rw [idAtZ]

set_option maxHeartbeats 8000000 in
theorem modelCompact (z : Fin 52 → Bool × Fin 64) (w d w' d' : List Nat)
    (wm : ∀ x, x∈w' ↔ x∈w) (dm : ∀ x,x∈d' ↔ x∈d)
    (n : Nat) (lo : 0<n) :
    Higher.Six.model (ofZ z) d' w' n = true ↔ ACompact z w d n := by
  classical
  have contains : w'.contains = w.contains := by
    funext x
    have e : (w'.contains x = true) ↔ (w.contains x = true) := by
      simp only [List.contains_iff_mem]
      exact wm x
    cases h1 : w'.contains x <;> cases h2 : w.contains x <;> simp_all
  unfold ACompact
  by_cases b128 : n≤128
  · rw [if_pos b128,Higher.Six.occ n ⟨by omega,b128⟩]
    exact assignCompact z n lo b128
  rw [if_neg b128]
  by_cases b192 : n≤192
  · rw [if_pos b192]
    have he := Higher.Six.endE (p:=ofZ z) (d:=d') (w:=w') (x:=n-129) (by omega)
    have hn : Higher.Six.E (n-129)=n := by unfold Higher.Six.E;omega
    rw [hn] at he
    rw [he]
    simp only [Higher.isSixEnd,colOfZ]
  rw [if_neg b192]
  by_cases b256 : n≤256
  · rw [if_pos b256]
    have he := Higher.Six.portD (p:=ofZ z) (d:=d') (w:=w') (x:=n-193) (by omega)
    have hn : Higher.Six.D (n-193)=n := by unfold Higher.Six.D;omega
    rw [hn] at he
    exact he.trans (dm (n-193))
  rw [if_neg b256]
  by_cases b320 : n≤320
  · rw [if_pos b320,Higher.Six.small (by omega),Higher.Six.aux,if_neg b256,if_pos b320,contains]
    simp [List.contains_iff_mem]
  rw [if_neg b320]
  by_cases b980 : n≤980
  · rw [if_pos b980,Higher.Six.small b980,Higher.Six.aux,if_neg b256,if_neg b320,decide_eq_true_eq]
    unfold Higher.Six.missing Higher.Six.track Higher.Slack.side Wedge.cube Wedge.shade Wedge.odd6
    rw [contains]
  rw [if_neg b980]
  by_cases b1108 : n≤1108
  · rw [if_pos b1108,Higher.Six.model,Higher.Glued.extend,if_pos b1108,Higher.Six.mid,if_neg b980,Higher.Glued.phase,decide_eq_true_eq,rankCompactEq]
  rw [if_neg b1108]
  by_cases b1492 : n≤1492
  · rw [if_pos b1492,Higher.Six.model,Higher.Glued.extend,if_neg b1108,if_pos (by omega),Higher.Glued.fill,decide_eq_true_eq,Higher.Glued.label]
    rw [show n-1108-1=n-1109 by omega,assignCompact z _ (by omega) (by omega),rankCompactEq]
  rw [if_neg b1492,Higher.Six.model,Higher.Glued.extend,if_neg b1108,if_neg (by omega),Higher.Glued.fill,decide_eq_true_eq,Higher.Glued.label]
  rw [show n-(1108+384)-1=n-1493 by omega,assignCompact z _ (by omega) (by omega),rankCompactEq]

theorem boolAgree (a b : Bool) (e : a=true↔b=true) : a=b := by
  cases a <;> cases b <;> simp_all

theorem transferMask (f g : Nat→Bool) (eq : ∀ n,0<n → f n=g n) (m : Nat)
  (low : m &&& 3 = 0) (s : Replay.Sat g m) : Replay.Sat f m := by
  obtain ⟨k,hk,hv⟩ := s
  have hp : 0<k/2 := by
    by_contra h
    have lt : k<2 := by omega
    have e := congrArg (fun x : Nat => x.testBit k) low
    have q : (3 : Nat).testBit k = true := by interval_cases k <;> decide
    rw [Nat.testBit_and,hk,q] at e
    simp at e
  exact ⟨k,hk,by rw [eq _ hp,hv]⟩
end C6Projection

namespace C6WholePhysical
open DonorSeed
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def rowsPage (page : Nat) : List Rule := (if page < 56 then (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then [(.low 1 [2, 3, 5, 9, 17, 33]), (.up 1 [2, 3, 65]), (.up 2 [1, 4, 6]), (.up 2 [1, 4, 10]), (.up 2 [1, 4, 18]), (.up 2 [1, 4, 34]), (.up 1 [2, 5, 65]), (.up 2 [1, 6, 10]), (.up 2 [1, 6, 34]), (.up 1 [2, 9, 65]), (.up 2 [1, 10, 18]), (.up 2 [1, 10, 34]), (.up 1 [2, 17, 65]), (.up 2 [1, 18, 34]), (.up 1 [2, 33, 65]), (.cycle [1, 2, 65, 66]), (.up 3 [4, 1, 7]), (.up 3 [4, 1, 11]), (.up 3 [4, 1, 19]), (.up 3 [4, 1, 35]), (.up 1 [3, 5, 65]), (.up 3 [1, 7, 11]), (.up 3 [1, 7, 19]), (.up 3 [1, 7, 35]), (.up 1 [3, 9, 65]), (.up 3 [1, 11, 19]), (.up 3 [1, 11, 35]), (.up 1 [3, 17, 65]), (.up 3 [1, 19, 35]), (.up 1 [3, 33, 65]), (.cycle [1, 3, 65, 67]), (.up 5 [6, 1, 13]), (.up 5 [7, 1, 13]), (.up 5 [1, 13, 21]), (.up 5 [1, 13, 37]), (.up 9 [10, 13, 1]), (.up 9 [11, 13, 1]), (.up 9 [13, 1, 25]), (.up 9 [13, 1, 41]), (.cycle [1, 9, 65, 73]), (.up 17 [18, 1, 49]), (.up 17 [19, 1, 49]), (.up 17 [21, 1, 49]), (.up 17 [25, 1, 49]), (.cycle [1, 17, 65, 81]), (.up 33 [34, 49, 1]), (.up 33 [35, 49, 1]), (.up 33 [37, 49, 1]), (.up 33 [41, 49, 1]), (.cycle [1, 33, 65, 97]), (.up 65 [66, 67, 1]), (.up 65 [66, 69, 1]), (.up 65 [66, 73, 1]), (.up 65 [66, 81, 1]), (.up 65 [66, 97, 1]), (.up 65 [67, 69, 1]), (.up 65 [67, 73, 1]), (.up 65 [67, 81, 1]), (.up 65 [67, 97, 1]), (.low 4 [3, 2, 8, 12, 20, 68]), (.low 4 [3, 2, 8, 12, 36, 68]), (.low 4 [3, 2, 8, 20, 36, 68]), (.low 4 [3, 2, 12, 20, 36, 68]), (.low 4 [2, 8, 12, 20, 36, 68])] else (if page < 2 then [(.low 6 [5, 8, 2, 14, 38, 70]), (.low 10 [9, 12, 14, 2, 26, 42]), (.low 10 [9, 12, 14, 2, 26, 74]), (.low 10 [9, 12, 14, 2, 42, 74]), (.low 10 [9, 12, 2, 26, 42, 74]), (.low 10 [9, 14, 2, 26, 42, 74]), (.low 18 [17, 20, 26, 2, 50, 82]), (.low 34 [33, 36, 38, 42, 2, 98]), (.low 34 [33, 36, 38, 50, 2, 98]), (.low 34 [33, 36, 42, 50, 2, 98]), (.low 34 [33, 38, 42, 50, 2, 98]), (.hole 1), (.low 66 [68, 70, 74, 82, 98, 2]), (.low 2 [4, 6, 10, 18, 34, 66]), (.up 4 [2, 8, 12]), (.up 4 [2, 8, 20]), (.up 4 [2, 8, 36]), (.up 4 [2, 8, 68]), (.up 4 [2, 12, 20]), (.up 4 [2, 12, 36]), (.up 4 [2, 12, 68]), (.up 4 [2, 20, 36]), (.up 4 [2, 20, 68]), (.up 4 [2, 36, 68]), (.up 6 [8, 2, 14]), (.up 6 [8, 2, 22]), (.up 6 [2, 14, 22]), (.up 6 [2, 22, 38]), (.up 10 [12, 14, 2]), (.up 10 [12, 2, 26]), (.up 10 [12, 2, 42]), (.up 10 [12, 2, 74]), (.up 10 [14, 2, 26]), (.up 10 [14, 2, 42]), (.up 10 [14, 2, 74]), (.up 10 [2, 26, 42]), (.up 10 [2, 26, 74]), (.up 10 [2, 42, 74]), (.up 18 [20, 22, 2]), (.up 18 [22, 26, 2]), (.up 18 [22, 2, 50]), (.up 34 [36, 38, 2]), (.up 34 [36, 42, 2]), (.up 34 [36, 50, 2]), (.up 34 [36, 2, 98]), (.up 34 [38, 42, 2]), (.up 34 [38, 50, 2]), (.up 34 [38, 2, 98]), (.up 34 [42, 50, 2]), (.up 34 [42, 2, 98]), (.low 4 [3, 8, 12, 20, 36, 68]), (.low 7 [8, 5, 3, 15, 23, 39]), (.low 7 [8, 5, 3, 15, 23, 71]), (.low 7 [8, 5, 3, 15, 39, 71]), (.low 7 [5, 3, 15, 23, 39, 71]), (.low 11 [12, 9, 15, 3, 27, 75]), (.low 11 [12, 9, 15, 3, 43, 75]), (.low 11 [12, 9, 3, 27, 43, 75]), (.low 11 [9, 15, 3, 27, 43, 75]), (.low 19 [20, 17, 23, 27, 3, 51]), (.low 19 [20, 17, 23, 3, 51, 83]), (.low 19 [20, 17, 27, 3, 51, 83]), (.low 19 [17, 23, 27, 3, 51, 83]), (.low 35 [36, 33, 39, 43, 3, 99])] else [(.low 35 [36, 33, 39, 51, 3, 99]), (.low 35 [36, 33, 43, 51, 3, 99]), (.low 35 [33, 39, 43, 51, 3, 99]), (.hole 2), (.low 67 [68, 71, 75, 83, 99, 3]), (.low 3 [4, 7, 11, 19, 35, 67]), (.up 4 [3, 8, 12]), (.up 4 [3, 8, 20]), (.up 4 [3, 8, 36]), (.up 4 [3, 8, 68]), (.up 4 [3, 12, 20]), (.up 4 [3, 12, 36]), (.up 4 [3, 12, 68]), (.up 4 [3, 20, 36]), (.up 4 [3, 20, 68]), (.up 4 [3, 36, 68]), (.up 7 [8, 3, 15]), (.up 7 [8, 3, 23]), (.up 7 [8, 3, 39]), (.up 7 [8, 3, 71]), (.up 7 [3, 15, 23]), (.up 7 [3, 15, 39]), (.up 7 [3, 15, 71]), (.up 7 [3, 23, 39]), (.up 7 [3, 23, 71]), (.up 7 [3, 39, 71]), (.up 11 [12, 15, 3]), (.up 11 [12, 3, 27]), (.up 11 [12, 3, 43]), (.up 11 [12, 3, 75]), (.up 11 [15, 3, 27]), (.up 11 [15, 3, 43]), (.up 11 [15, 3, 75]), (.up 11 [3, 27, 43]), (.up 11 [3, 27, 75]), (.up 11 [3, 43, 75]), (.up 19 [20, 23, 3]), (.up 19 [20, 27, 3]), (.up 19 [20, 3, 51]), (.up 19 [20, 3, 83]), (.up 19 [23, 27, 3]), (.up 19 [23, 3, 51]), (.up 19 [23, 3, 83]), (.up 19 [27, 3, 51]), (.up 19 [27, 3, 83]), (.up 19 [3, 51, 83]), (.up 35 [36, 39, 3]), (.up 35 [36, 43, 3]), (.up 35 [36, 51, 3]), (.up 35 [36, 3, 99]), (.up 35 [39, 43, 3]), (.up 35 [39, 51, 3]), (.up 35 [39, 3, 99]), (.up 35 [43, 51, 3]), (.up 35 [43, 3, 99]), (.low 8 [7, 6, 4, 16, 24, 40]), (.low 8 [7, 6, 4, 16, 24, 72]), (.low 8 [7, 6, 4, 16, 40, 72]), (.low 8 [7, 6, 4, 24, 40, 72]), (.low 8 [6, 4, 16, 24, 40, 72]), (.low 8 [7, 4, 16, 24, 40, 72]), (.low 12 [11, 10, 16, 4, 28, 44]), (.low 12 [11, 10, 16, 4, 28, 76]), (.low 12 [11, 10, 16, 4, 44, 76])])) else (if page < 5 then (if page < 4 then [(.low 12 [11, 10, 4, 28, 44, 76]), (.low 12 [10, 16, 4, 28, 44, 76]), (.low 12 [11, 16, 4, 28, 44, 76]), (.low 20 [19, 18, 24, 28, 4, 52]), (.low 20 [19, 18, 24, 28, 4, 84]), (.low 20 [19, 18, 24, 4, 52, 84]), (.low 20 [19, 18, 28, 4, 52, 84]), (.low 20 [18, 24, 28, 4, 52, 84]), (.low 20 [19, 24, 28, 4, 52, 84]), (.low 36 [35, 34, 40, 44, 52, 4]), (.low 36 [35, 34, 40, 44, 4, 100]), (.low 36 [35, 34, 40, 52, 4, 100]), (.low 36 [35, 34, 44, 52, 4, 100]), (.low 36 [34, 40, 44, 52, 4, 100]), (.low 36 [35, 40, 44, 52, 4, 100]), (.low 68 [67, 66, 72, 76, 84, 4]), (.low 68 [67, 66, 72, 76, 100, 4]), (.low 68 [67, 66, 72, 84, 100, 4]), (.low 68 [67, 66, 76, 84, 100, 4]), (.low 68 [66, 72, 76, 84, 100, 4]), (.low 68 [67, 72, 76, 84, 100, 4]), (.hole 3), (.dbl 3 0), (.up 8 [7, 6, 4]), (.up 8 [6, 4, 16]), (.up 8 [6, 4, 40]), (.up 8 [6, 4, 72]), (.up 8 [7, 4, 16]), (.up 8 [7, 4, 24]), (.up 8 [7, 4, 40]), (.up 8 [7, 4, 72]), (.cycle [4, 8, 12, 16]), (.up 4 [8, 12, 20]), (.up 4 [8, 12, 36]), (.up 4 [8, 12, 68]), (.up 8 [4, 16, 24]), (.up 8 [4, 16, 40]), (.up 8 [4, 16, 72]), (.up 4 [8, 20, 36]), (.up 4 [8, 20, 68]), (.cycle [4, 8, 36, 40]), (.up 4 [8, 36, 68]), (.up 8 [4, 40, 72]), (.cycle [4, 8, 68, 72]), (.up 12 [11, 10, 4]), (.up 12 [10, 16, 4]), (.up 12 [10, 4, 28]), (.up 12 [10, 4, 44]), (.up 12 [10, 4, 76]), (.up 12 [11, 16, 4]), (.up 12 [11, 4, 28]), (.up 12 [11, 4, 44]), (.up 12 [11, 4, 76]), (.up 12 [16, 4, 28]), (.up 12 [16, 4, 44]), (.up 12 [16, 4, 76]), (.cycle [4, 12, 20, 28]), (.up 4 [12, 20, 36]), (.up 4 [12, 20, 68]), (.up 12 [4, 28, 44]), (.up 12 [4, 28, 76]), (.cycle [4, 12, 36, 44]), (.up 4 [12, 36, 68]), (.up 12 [4, 44, 76])] else [(.cycle [4, 12, 68, 76]), (.up 20 [19, 18, 4]), (.up 20 [18, 28, 4]), (.up 20 [18, 4, 52]), (.up 20 [18, 4, 84]), (.up 20 [19, 28, 4]), (.up 20 [19, 4, 52]), (.up 20 [19, 4, 84]), (.up 20 [24, 4, 52]), (.up 20 [24, 4, 84]), (.up 20 [28, 4, 52]), (.up 20 [28, 4, 84]), (.cycle [4, 20, 36, 52]), (.up 4 [20, 36, 68]), (.up 20 [4, 52, 84]), (.cycle [4, 20, 68, 84]), (.nth 3 22 31), (.nth 3 22 38), (.nth 3 22 55), (.nth 3 25 31), (.nth 3 25 47), (.nth 3 25 55), (.nth 3 31 37), (.nth 3 31 47), (.nth 3 31 55), (.nth 3 31 59), (.nth 3 31 60), (.up 36 [35, 34, 4]), (.up 36 [34, 40, 4]), (.up 36 [34, 44, 4]), (.up 36 [34, 52, 4]), (.up 36 [34, 4, 100]), (.up 36 [35, 40, 4]), (.up 36 [35, 44, 4]), (.up 36 [35, 52, 4]), (.up 36 [35, 4, 100]), (.up 36 [40, 44, 4]), (.up 36 [40, 52, 4]), (.up 36 [40, 4, 100]), (.up 36 [44, 52, 4]), (.up 36 [44, 4, 100]), (.up 36 [52, 4, 100]), (.cycle [4, 36, 68, 100]), (.nth 3 37 55), (.nth 3 37 59), (.nth 3 37 60), (.nth 3 37 61), (.nth 3 41 62), (.nth 3 47 55), (.nth 3 47 59), (.nth 3 47 61), (.nth 3 55 59), (.up 68 [66, 72, 4]), (.up 68 [66, 76, 4]), (.up 68 [66, 84, 4]), (.up 68 [66, 100, 4]), (.up 68 [67, 72, 4]), (.up 68 [67, 76, 4]), (.up 68 [67, 84, 4]), (.up 68 [67, 100, 4]), (.up 68 [72, 76, 4]), (.up 68 [72, 84, 4]), (.up 68 [72, 100, 4]), (.up 68 [76, 84, 4])]) else (if page < 6 then [(.up 68 [76, 100, 4]), (.up 68 [84, 100, 4]), (.low 7 [8, 5, 15, 23, 39, 71]), (.low 13 [14, 15, 9, 5, 29, 45]), (.low 21 [23, 17, 29, 5, 53, 85]), (.low 37 [38, 39, 33, 45, 53, 5]), (.low 37 [38, 39, 33, 45, 5, 101]), (.low 37 [38, 33, 45, 53, 5, 101]), (.low 37 [39, 33, 45, 53, 5, 101]), (.hole 4), (.pair 4 0 7 0), (.pair 4 0 8 0), (.pair 4 0 11 0), (.up 13 [14, 5, 77]), (.up 13 [15, 5, 77]), (.up 13 [5, 29, 77]), (.up 13 [5, 45, 77]), (.pair 4 0 16 0), (.pair 4 0 19 0), (.pair 4 0 22 0), (.pair 4 0 25 0), (.pair 4 0 26 0), (.pair 4 0 31 0), (.pair 4 0 32 0), (.pair 4 0 35 0), (.pair 4 0 37 0), (.pair 4 0 38 0), (.pair 4 0 41 0), (.pair 4 0 42 0), (.pair 4 0 47 0), (.pair 4 0 55 0), (.pair 4 0 59 0), (.pair 4 0 61 0), (.pair 4 0 62 0), (.up 69 [65, 77, 5]), (.pair 4 0 8 1), (.pair 4 0 16 1), (.pair 4 0 32 1), (.low 8 [7, 6, 16, 24, 40, 72]), (.low 14 [16, 10, 6, 30, 46, 78]), (.low 22 [21, 24, 18, 30, 6, 54]), (.low 38 [37, 40, 34, 46, 54, 6]), (.low 38 [37, 40, 34, 46, 6, 102]), (.low 38 [37, 40, 34, 54, 6, 102]), (.low 38 [37, 34, 46, 54, 6, 102]), (.low 38 [40, 34, 46, 54, 6, 102]), (.low 38 [37, 40, 46, 54, 6, 102]), (.low 70 [69, 72, 66, 78, 102, 6]), (.hole 5), (.up 8 [7, 6, 16]), (.up 8 [7, 6, 40]), (.up 8 [7, 6, 72]), (.up 6 [8, 14, 22]), (.up 8 [6, 16, 40]), (.up 8 [6, 16, 72]), (.up 6 [8, 22, 38]), (.up 6 [8, 22, 70]), (.up 8 [6, 40, 72]), (.up 14 [13, 10, 6]), (.up 14 [13, 16, 6]), (.up 14 [13, 6, 46]), (.up 6 [14, 22, 38]), (.up 22 [18, 6, 86]), (.up 22 [21, 6, 86])] else [(.up 22 [24, 6, 86]), (.up 22 [30, 6, 86]), (.up 22 [6, 54, 86]), (.cycle [6, 22, 70, 86]), (.up 38 [37, 34, 6]), (.up 38 [40, 34, 6]), (.up 38 [34, 46, 6]), (.up 38 [34, 6, 102]), (.up 38 [37, 40, 6]), (.up 38 [37, 46, 6]), (.up 38 [37, 6, 102]), (.up 38 [40, 46, 6]), (.up 38 [40, 6, 102]), (.up 38 [46, 6, 102]), (.low 15 [16, 11, 7, 31, 47, 79]), (.low 23 [24, 21, 19, 31, 7, 55]), (.low 23 [24, 21, 19, 31, 7, 87]), (.low 23 [24, 21, 19, 7, 55, 87]), (.low 23 [21, 19, 31, 7, 55, 87]), (.low 23 [24, 19, 31, 7, 55, 87]), (.low 23 [24, 21, 31, 7, 55, 87]), (.low 39 [40, 37, 35, 47, 55, 7]), (.low 39 [40, 37, 35, 47, 7, 103]), (.low 39 [40, 37, 35, 55, 7, 103]), (.low 39 [37, 35, 47, 55, 7, 103]), (.low 39 [40, 35, 47, 55, 7, 103]), (.low 39 [40, 37, 47, 55, 7, 103]), (.low 71 [72, 69, 67, 79, 87, 7]), (.low 71 [72, 69, 67, 79, 103, 7]), (.low 71 [72, 69, 67, 87, 103, 7]), (.low 71 [69, 67, 79, 87, 103, 7]), (.low 71 [72, 69, 79, 87, 103, 7]), (.hole 6), (.dbl 6 0), (.cycle [7, 8, 15, 16]), (.up 7 [8, 15, 23]), (.up 7 [8, 15, 39]), (.up 7 [8, 15, 71]), (.up 8 [7, 16, 24]), (.up 8 [7, 16, 40]), (.up 8 [7, 16, 72]), (.up 7 [8, 23, 39]), (.up 7 [8, 23, 71]), (.up 8 [7, 24, 72]), (.cycle [7, 8, 39, 40]), (.up 7 [8, 39, 71]), (.up 8 [7, 40, 72]), (.nth 6 7 47), (.cycle [7, 8, 71, 72]), (.up 15 [13, 11, 7]), (.nth 6 10 18), (.nth 6 10 19), (.nth 6 10 62), (.nth 6 11 18), (.nth 6 11 19), (.nth 6 11 25), (.nth 6 11 26), (.nth 6 11 30), (.nth 6 11 31), (.nth 6 11 35), (.nth 6 11 37), (.nth 6 11 39), (.nth 6 11 40), (.nth 6 11 47)]))) else (if page < 10 then (if page < 8 then [(.nth 6 11 55), (.nth 6 11 59), (.nth 6 11 61), (.up 15 [16, 13, 7]), (.up 15 [13, 7, 31]), (.up 15 [13, 7, 47]), (.up 7 [15, 23, 39]), (.up 7 [15, 23, 71]), (.up 23 [21, 19, 7]), (.up 23 [19, 31, 7]), (.up 23 [19, 7, 55]), (.up 23 [19, 7, 87]), (.nth 6 18 31), (.nth 6 18 42), (.nth 6 18 61), (.nth 6 19 25), (.nth 6 19 31), (.nth 6 19 35), (.nth 6 19 36), (.nth 6 19 37), (.nth 6 19 42), (.nth 6 19 47), (.nth 6 19 55), (.nth 6 19 59), (.nth 6 19 61), (.nth 6 19 62), (.up 23 [21, 31, 7]), (.up 23 [21, 7, 55]), (.up 23 [21, 7, 87]), (.up 23 [31, 7, 55]), (.up 23 [31, 7, 87]), (.cycle [7, 23, 39, 55]), (.up 7 [23, 39, 71]), (.up 23 [7, 55, 87]), (.cycle [7, 23, 71, 87]), (.nth 6 25 31), (.nth 6 25 34), (.nth 6 25 47), (.nth 6 25 55), (.nth 6 25 59), (.nth 6 25 61), (.nth 6 31 35), (.nth 6 31 36), (.nth 6 31 37), (.nth 6 31 47), (.nth 6 31 54), (.nth 6 31 55), (.nth 6 31 59), (.nth 6 31 60), (.nth 6 31 61), (.nth 6 31 62), (.up 39 [37, 35, 7]), (.nth 6 34 36), (.up 39 [40, 35, 7]), (.up 39 [35, 47, 7]), (.up 39 [35, 55, 7]), (.up 39 [35, 7, 103]), (.nth 6 35 36), (.nth 6 35 37), (.nth 6 35 47), (.nth 6 35 55), (.nth 6 35 59), (.nth 6 35 61), (.up 39 [40, 37, 7])] else (if page < 9 then [(.up 39 [37, 47, 7]), (.up 39 [37, 55, 7]), (.up 39 [37, 7, 103]), (.nth 6 36 47), (.nth 6 36 59), (.nth 6 36 62), (.nth 6 37 40), (.nth 6 37 47), (.nth 6 37 55), (.nth 6 37 59), (.nth 6 37 61), (.up 39 [40, 47, 7]), (.up 39 [40, 55, 7]), (.up 39 [40, 7, 103]), (.up 39 [47, 55, 7]), (.up 39 [47, 7, 103]), (.up 39 [55, 7, 103]), (.cycle [7, 39, 71, 103]), (.nth 6 41 47), (.nth 6 41 59), (.nth 6 41 61), (.nth 6 47 55), (.nth 6 47 59), (.nth 6 47 61), (.nth 6 54 61), (.nth 6 55 59), (.nth 6 55 61), (.nth 6 55 62), (.nth 6 59 60), (.nth 6 59 61), (.nth 6 61 62), (.up 71 [72, 67, 7]), (.up 71 [67, 79, 7]), (.up 71 [67, 87, 7]), (.up 71 [67, 103, 7]), (.up 71 [72, 79, 7]), (.up 71 [72, 87, 7]), (.up 71 [72, 103, 7]), (.up 71 [79, 87, 7]), (.up 71 [79, 103, 7]), (.up 71 [87, 103, 7]), (.pair 7 0 8 0), (.low 16 [15, 14, 12, 8, 32, 80]), (.low 16 [15, 14, 12, 8, 48, 80]), (.pair 7 0 11 0), (.low 16 [15, 14, 8, 32, 48, 80]), (.pair 7 0 16 0), (.pair 7 0 19 0), (.pair 7 0 22 0), (.pair 7 0 25 0), (.pair 7 0 26 0), (.pair 7 0 31 0), (.pair 7 0 32 0), (.low 40 [39, 38, 36, 48, 8, 104]), (.low 40 [39, 38, 36, 56, 8, 104]), (.low 40 [38, 36, 48, 56, 8, 104]), (.low 40 [39, 36, 48, 56, 8, 104]), (.pair 7 0 35 0), (.low 40 [39, 38, 48, 56, 8, 104]), (.pair 7 0 37 0), (.pair 7 0 38 0), (.pair 7 0 41 0), (.pair 7 0 42 0), (.pair 7 0 47 0)] else [(.pair 7 0 55 0), (.pair 7 0 59 0), (.pair 7 0 61 0), (.pair 7 0 62 0), (.low 72 [71, 70, 68, 80, 88, 8]), (.low 72 [71, 70, 68, 80, 104, 8]), (.low 72 [71, 70, 68, 88, 104, 8]), (.low 72 [70, 68, 80, 88, 104, 8]), (.low 72 [71, 68, 80, 88, 104, 8]), (.pair 4 1 7 0), (.low 72 [71, 70, 80, 88, 104, 8]), (.pair 7 0 8 1), (.pair 7 0 16 1), (.pair 7 0 32 1), (.hole 7), (.dbl 7 0), (.nth 7 9 19), (.nth 7 9 31), (.nth 7 9 33), (.nth 7 9 35), (.nth 7 9 36), (.nth 7 9 37), (.nth 7 9 47), (.nth 7 9 55), (.nth 7 9 59), (.nth 7 9 61), (.nth 7 10 19), (.nth 7 10 25), (.nth 7 10 31), (.nth 7 10 35), (.nth 7 10 36), (.nth 7 10 37), (.nth 7 10 47), (.nth 7 10 55), (.nth 7 10 59), (.nth 7 10 61), (.up 16 [14, 12, 8]), (.up 16 [15, 12, 8]), (.up 16 [12, 8, 32]), (.up 16 [12, 8, 48]), (.up 16 [12, 8, 80]), (.nth 7 11 18), (.nth 7 11 19), (.nth 7 11 22), (.nth 7 11 24), (.nth 7 11 25), (.nth 7 11 26), (.nth 7 11 30), (.nth 7 11 31), (.nth 7 11 33), (.nth 7 11 34), (.nth 7 11 35), (.nth 7 11 36), (.nth 7 11 37), (.nth 7 11 38), (.nth 7 11 40), (.nth 7 11 41), (.nth 7 11 42), (.nth 7 11 45), (.nth 7 11 46), (.nth 7 11 47), (.nth 7 11 51), (.nth 7 11 54), (.nth 7 11 55)])) else (if page < 12 then (if page < 11 then [(.nth 7 11 57), (.nth 7 11 58), (.nth 7 11 59), (.nth 7 11 60), (.nth 7 11 61), (.nth 7 11 62), (.nth 7 11 63), (.up 16 [14, 8, 32]), (.up 16 [14, 8, 48]), (.up 16 [15, 8, 32]), (.up 16 [15, 8, 48]), (.up 8 [16, 24, 40]), (.up 8 [16, 24, 72]), (.up 16 [8, 32, 48]), (.up 16 [8, 32, 80]), (.cycle [8, 16, 40, 48]), (.up 8 [16, 40, 72]), (.up 16 [8, 48, 80]), (.cycle [8, 16, 72, 80]), (.nth 7 18 24), (.nth 7 18 25), (.nth 7 18 31), (.nth 7 18 34), (.nth 7 18 35), (.nth 7 18 36), (.nth 7 18 37), (.nth 7 18 47), (.nth 7 18 55), (.nth 7 18 59), (.nth 7 18 61), (.nth 7 18 62), (.up 24 [22, 20, 8]), (.nth 7 19 22), (.nth 7 19 24), (.nth 7 19 25), (.nth 7 19 26), (.nth 7 19 30), (.nth 7 19 31), (.nth 7 19 33), (.nth 7 19 34), (.nth 7 19 35), (.nth 7 19 36), (.nth 7 19 37), (.nth 7 19 38), (.nth 7 19 40), (.nth 7 19 41), (.nth 7 19 42), (.nth 7 19 43), (.nth 7 19 45), (.nth 7 19 46), (.nth 7 19 47), (.nth 7 19 54), (.nth 7 19 55), (.nth 7 19 57), (.nth 7 19 58), (.nth 7 19 59), (.nth 7 19 60), (.nth 7 19 61), (.nth 7 19 62), (.nth 7 19 63), (.up 24 [23, 22, 8]), (.up 24 [22, 32, 8]), (.up 24 [22, 8, 56]), (.nth 7 22 24)] else [(.nth 7 22 31), (.nth 7 22 33), (.nth 7 22 34), (.nth 7 22 35), (.nth 7 22 36), (.nth 7 22 37), (.nth 7 22 38), (.nth 7 22 41), (.nth 7 22 45), (.nth 7 22 46), (.nth 7 22 47), (.nth 7 22 55), (.nth 7 22 58), (.nth 7 22 59), (.nth 7 22 60), (.nth 7 22 61), (.nth 7 22 62), (.up 8 [24, 40, 72]), (.nth 7 24 30), (.nth 7 24 31), (.nth 7 24 35), (.nth 7 24 36), (.nth 7 24 37), (.nth 7 24 38), (.nth 7 24 40), (.nth 7 24 41), (.nth 7 24 46), (.nth 7 24 47), (.nth 7 24 55), (.nth 7 24 57), (.nth 7 24 58), (.nth 7 24 59), (.nth 7 24 60), (.nth 7 24 61), (.nth 7 24 62), (.nth 7 25 26), (.nth 7 25 31), (.nth 7 25 33), (.nth 7 25 34), (.nth 7 25 35), (.nth 7 25 36), (.nth 7 25 37), (.nth 7 25 41), (.nth 7 25 42), (.nth 7 25 45), (.nth 7 25 47), (.nth 7 25 51), (.nth 7 25 54), (.nth 7 25 55), (.nth 7 25 58), (.nth 7 25 59), (.nth 7 25 61), (.nth 7 26 31), (.nth 7 26 35), (.nth 7 26 37), (.nth 7 26 47), (.nth 7 26 55), (.nth 7 26 59), (.nth 7 26 60), (.nth 7 26 61), (.nth 7 26 62), (.nth 7 27 35), (.nth 7 27 37), (.nth 7 27 47)]) else (if page < 13 then [(.nth 7 27 55), (.nth 7 27 61), (.nth 7 30 35), (.nth 7 30 47), (.nth 7 30 54), (.nth 7 30 55), (.nth 7 30 59), (.nth 7 30 60), (.nth 7 30 61), (.nth 7 31 33), (.nth 7 31 34), (.nth 7 31 35), (.nth 7 31 36), (.nth 7 31 37), (.nth 7 31 38), (.nth 7 31 40), (.nth 7 31 41), (.nth 7 31 42), (.nth 7 31 43), (.nth 7 31 45), (.nth 7 31 46), (.nth 7 31 47), (.nth 7 31 51), (.nth 7 31 54), (.nth 7 31 55), (.nth 7 31 57), (.nth 7 31 58), (.nth 7 31 59), (.nth 7 31 60), (.nth 7 31 61), (.nth 7 31 62), (.nth 7 33 36), (.nth 7 33 47), (.nth 7 33 55), (.nth 7 33 59), (.nth 7 33 61), (.nth 7 33 62), (.nth 7 34 37), (.nth 7 34 47), (.nth 7 34 55), (.nth 7 34 59), (.nth 7 34 61), (.nth 7 35 36), (.up 40 [38, 36, 8]), (.nth 7 35 37), (.up 40 [39, 36, 8]), (.nth 7 35 38), (.up 40 [36, 48, 8]), (.up 40 [36, 56, 8]), (.up 40 [36, 8, 104]), (.nth 7 35 40), (.nth 7 35 41), (.nth 7 35 42), (.nth 7 35 45), (.nth 7 35 46), (.nth 7 35 47), (.nth 7 35 54), (.nth 7 35 55), (.nth 7 35 57), (.nth 7 35 58), (.nth 7 35 59), (.nth 7 35 60), (.nth 7 35 61), (.nth 7 35 62)] else [(.nth 7 35 63), (.nth 7 36 40), (.nth 7 36 42), (.nth 7 36 46), (.nth 7 36 47), (.nth 7 36 55), (.nth 7 36 59), (.nth 7 36 60), (.nth 7 36 61), (.nth 7 36 62), (.up 40 [39, 38, 8]), (.nth 7 37 38), (.up 40 [38, 48, 8]), (.up 40 [38, 56, 8]), (.up 40 [38, 8, 104]), (.nth 7 37 40), (.nth 7 37 41), (.nth 7 37 42), (.nth 7 37 46), (.nth 7 37 47), (.nth 7 37 51), (.nth 7 37 54), (.nth 7 37 55), (.nth 7 37 57), (.nth 7 37 58), (.nth 7 37 59), (.nth 7 37 60), (.nth 7 37 61), (.nth 7 37 62), (.nth 7 37 63), (.up 40 [39, 48, 8]), (.up 40 [39, 56, 8]), (.up 40 [39, 8, 104]), (.nth 7 38 42), (.nth 7 38 47), (.nth 7 38 55), (.nth 7 38 60), (.nth 7 38 61), (.nth 7 38 62), (.up 40 [48, 56, 8]), (.up 40 [48, 8, 104]), (.up 40 [56, 8, 104]), (.cycle [8, 40, 72, 104]), (.nth 7 40 46), (.nth 7 40 47), (.nth 7 40 55), (.nth 7 41 42), (.nth 7 41 47), (.nth 7 41 55), (.nth 7 41 59), (.nth 7 41 61), (.nth 7 41 62), (.nth 7 42 47), (.nth 7 42 55), (.nth 7 42 59), (.nth 7 42 62), (.nth 7 43 55), (.nth 7 43 61), (.nth 7 45 55), (.nth 7 45 59), (.nth 7 45 62), (.nth 7 46 55), (.nth 7 46 59), (.nth 7 46 61)])))) else (if page < 21 then (if page < 17 then (if page < 15 then [(.nth 7 47 51), (.nth 7 47 54), (.nth 7 47 55), (.nth 7 47 57), (.nth 7 47 58), (.nth 7 47 59), (.nth 7 47 60), (.nth 7 47 61), (.nth 7 47 62), (.nth 7 47 63), (.nth 7 51 61), (.nth 7 54 59), (.nth 7 54 61), (.nth 7 55 57), (.nth 7 55 58), (.nth 7 55 59), (.nth 7 55 60), (.nth 7 55 61), (.nth 7 55 62), (.nth 7 57 62), (.nth 7 58 60), (.nth 7 58 61), (.nth 7 59 61), (.nth 7 59 62), (.nth 7 61 62), (.up 72 [70, 68, 8]), (.up 72 [71, 68, 8]), (.up 72 [68, 80, 8]), (.up 72 [68, 88, 8]), (.up 72 [68, 104, 8]), (.up 72 [71, 70, 8]), (.up 72 [70, 80, 8]), (.up 72 [70, 104, 8]), (.up 72 [71, 80, 8]), (.up 72 [71, 88, 8]), (.up 72 [71, 104, 8]), (.up 72 [80, 88, 8]), (.up 72 [80, 104, 8]), (.up 72 [88, 104, 8]), (.low 10 [9, 12, 14, 26, 42, 74]), (.low 11 [12, 9, 15, 27, 43, 75]), (.low 25 [26, 27, 29, 17, 9, 57]), (.low 25 [26, 27, 17, 9, 57, 89]), (.low 25 [26, 29, 17, 9, 57, 89]), (.low 25 [27, 29, 17, 9, 57, 89]), (.low 41 [42, 43, 45, 33, 57, 9]), (.low 41 [42, 43, 33, 57, 9, 105]), (.low 41 [42, 45, 33, 57, 9, 105]), (.low 41 [43, 45, 33, 57, 9, 105]), (.hole 8), (.pair 8 0 11 0), (.up 13 [14, 9, 77]), (.up 13 [15, 9, 77]), (.up 13 [9, 29, 77]), (.up 13 [9, 45, 77]), (.pair 8 0 16 0), (.pair 8 0 19 0), (.pair 8 0 22 0), (.pair 8 0 25 0), (.pair 8 0 26 0), (.pair 8 0 31 0), (.pair 8 0 32 0), (.pair 8 0 35 0), (.pair 8 0 37 0)] else (if page < 16 then [(.pair 8 0 38 0), (.pair 8 0 41 0), (.pair 8 0 42 0), (.pair 8 0 47 0), (.pair 8 0 55 0), (.pair 8 0 59 0), (.pair 8 0 61 0), (.pair 8 0 62 0), (.pair 4 1 8 0), (.pair 8 0 16 1), (.pair 8 0 32 1), (.low 12 [11, 10, 16, 28, 44, 76]), (.low 26 [25, 28, 30, 18, 10, 58]), (.low 26 [25, 28, 30, 18, 10, 90]), (.low 26 [25, 28, 18, 10, 58, 90]), (.low 26 [25, 30, 18, 10, 58, 90]), (.low 26 [28, 30, 18, 10, 58, 90]), (.low 26 [25, 28, 30, 10, 58, 90]), (.low 42 [41, 44, 46, 34, 58, 10]), (.low 42 [41, 44, 46, 34, 10, 106]), (.low 42 [41, 44, 34, 58, 10, 106]), (.low 42 [41, 46, 34, 58, 10, 106]), (.low 42 [44, 46, 34, 58, 10, 106]), (.low 42 [41, 44, 46, 58, 10, 106]), (.low 74 [73, 76, 78, 66, 90, 10]), (.low 74 [73, 76, 78, 66, 106, 10]), (.low 74 [73, 76, 66, 90, 106, 10]), (.low 74 [73, 78, 66, 90, 106, 10]), (.low 74 [73, 76, 78, 90, 106, 10]), (.hole 9), (.dbl 9 0), (.up 12 [11, 10, 16]), (.up 12 [11, 10, 28]), (.up 12 [11, 10, 44]), (.up 12 [11, 10, 76]), (.nth 9 10 19), (.up 10 [12, 14, 26]), (.up 10 [12, 14, 42]), (.up 10 [12, 14, 74]), (.up 12 [10, 16, 28]), (.up 12 [10, 16, 44]), (.up 12 [10, 16, 76]), (.cycle [10, 12, 26, 28]), (.up 10 [12, 26, 42]), (.up 10 [12, 26, 74]), (.up 12 [10, 28, 44]), (.up 12 [10, 28, 76]), (.cycle [10, 12, 42, 44]), (.up 10 [12, 42, 74]), (.up 12 [10, 44, 76]), (.cycle [10, 12, 74, 76]), (.up 14 [13, 16, 10]), (.up 14 [13, 10, 30]), (.up 14 [13, 10, 46]), (.up 10 [14, 26, 42]), (.up 10 [14, 26, 74]), (.up 10 [14, 42, 74]), (.up 26 [25, 18, 10]), (.up 26 [28, 18, 10]), (.up 26 [18, 10, 58]), (.up 26 [18, 10, 90]), (.nth 9 19 22), (.nth 9 19 26), (.nth 9 19 31)] else [(.nth 9 19 33), (.nth 9 19 35), (.nth 9 19 37), (.nth 9 19 45), (.nth 9 19 46), (.nth 9 19 47), (.nth 9 19 55), (.nth 9 19 58), (.nth 9 19 59), (.nth 9 19 61), (.nth 9 19 62), (.nth 9 22 31), (.nth 9 22 35), (.up 26 [25, 28, 10]), (.up 26 [25, 30, 10]), (.up 26 [25, 10, 58]), (.up 26 [25, 10, 90]), (.nth 9 24 58), (.up 26 [28, 30, 10]), (.up 26 [28, 10, 58]), (.up 26 [28, 10, 90]), (.up 26 [30, 10, 58]), (.up 26 [30, 10, 90]), (.cycle [10, 26, 42, 58]), (.up 10 [26, 42, 74]), (.up 26 [10, 58, 90]), (.cycle [10, 26, 74, 90]), (.nth 9 26 33), (.nth 9 26 62), (.nth 9 31 33), (.nth 9 31 35), (.nth 9 31 37), (.nth 9 31 42), (.nth 9 31 45), (.nth 9 31 47), (.nth 9 31 55), (.nth 9 31 59), (.nth 9 31 61), (.nth 9 31 62), (.up 42 [41, 34, 10]), (.up 42 [44, 34, 10]), (.up 42 [46, 34, 10]), (.up 42 [34, 58, 10]), (.up 42 [34, 10, 106]), (.nth 9 33 42), (.nth 9 33 45), (.nth 9 33 47), (.nth 9 33 54), (.nth 9 33 57), (.nth 9 33 61), (.nth 9 33 62), (.nth 9 35 37), (.nth 9 35 47), (.nth 9 35 55), (.nth 9 35 59), (.nth 9 35 61), (.nth 9 35 62), (.nth 9 37 47), (.nth 9 37 55), (.nth 9 37 59), (.nth 9 37 61), (.up 42 [41, 44, 10]), (.up 42 [41, 46, 10]), (.up 42 [41, 58, 10])])) else (if page < 19 then (if page < 18 then [(.up 42 [41, 10, 106]), (.up 42 [44, 46, 10]), (.up 42 [44, 58, 10]), (.up 42 [44, 10, 106]), (.up 42 [46, 58, 10]), (.up 42 [46, 10, 106]), (.up 42 [58, 10, 106]), (.cycle [10, 42, 74, 106]), (.nth 9 47 55), (.nth 9 47 59), (.nth 9 47 61), (.nth 9 55 59), (.nth 9 55 61), (.nth 9 59 60), (.nth 9 59 61), (.nth 9 61 62), (.up 74 [76, 66, 10]), (.up 74 [78, 66, 10]), (.up 74 [66, 90, 10]), (.up 74 [66, 106, 10]), (.up 74 [76, 78, 10]), (.up 74 [76, 90, 10]), (.up 74 [76, 106, 10]), (.up 74 [78, 90, 10]), (.up 74 [78, 106, 10]), (.up 74 [90, 106, 10]), (.low 27 [28, 25, 31, 19, 11, 59]), (.low 27 [28, 25, 31, 19, 11, 91]), (.low 27 [28, 25, 19, 11, 59, 91]), (.low 27 [25, 31, 19, 11, 59, 91]), (.low 27 [28, 31, 19, 11, 59, 91]), (.low 27 [28, 25, 31, 11, 59, 91]), (.low 43 [44, 41, 47, 35, 59, 11]), (.low 43 [44, 41, 47, 35, 11, 107]), (.low 43 [44, 41, 35, 59, 11, 107]), (.low 43 [41, 47, 35, 59, 11, 107]), (.low 43 [44, 47, 35, 59, 11, 107]), (.low 43 [44, 41, 47, 59, 11, 107]), (.low 75 [76, 73, 79, 67, 91, 11]), (.low 75 [76, 73, 79, 67, 107, 11]), (.low 75 [76, 73, 67, 91, 107, 11]), (.low 75 [73, 79, 67, 91, 107, 11]), (.low 75 [76, 73, 79, 91, 107, 11]), (.hole 10), (.dbl 10 0), (.up 11 [12, 15, 27]), (.up 11 [12, 15, 43]), (.up 11 [12, 15, 75]), (.up 12 [11, 16, 28]), (.up 12 [11, 16, 44]), (.up 12 [11, 16, 76]), (.cycle [11, 12, 27, 28]), (.up 11 [12, 27, 43]), (.up 11 [12, 27, 75]), (.up 12 [11, 28, 44]), (.up 12 [11, 28, 76]), (.cycle [11, 12, 43, 44]), (.up 11 [12, 43, 75]), (.up 12 [11, 44, 76]), (.cycle [11, 12, 75, 76]), (.up 15 [16, 13, 11]), (.up 15 [13, 11, 31]), (.up 15 [13, 11, 47]), (.up 11 [15, 27, 43])] else [(.up 11 [15, 27, 75]), (.up 11 [15, 43, 75]), (.up 27 [25, 19, 11]), (.nth 10 18 25), (.up 27 [28, 19, 11]), (.up 27 [31, 19, 11]), (.up 27 [19, 11, 59]), (.up 27 [19, 11, 91]), (.nth 10 18 30), (.nth 10 18 31), (.nth 10 18 46), (.nth 10 19 22), (.nth 10 19 24), (.nth 10 19 25), (.nth 10 19 31), (.nth 10 19 34), (.nth 10 19 35), (.nth 10 19 37), (.nth 10 19 38), (.nth 10 19 41), (.nth 10 19 47), (.nth 10 19 55), (.nth 10 19 57), (.nth 10 19 59), (.nth 10 19 61), (.nth 10 19 62), (.nth 10 22 31), (.nth 10 22 34), (.nth 10 22 35), (.nth 10 22 38), (.up 27 [28, 25, 11]), (.up 27 [25, 31, 11]), (.up 27 [25, 11, 59]), (.up 27 [25, 11, 91]), (.nth 10 24 59), (.nth 10 25 31), (.nth 10 25 40), (.nth 10 25 41), (.nth 10 25 55), (.nth 10 25 59), (.nth 10 25 61), (.up 27 [28, 31, 11]), (.up 27 [28, 11, 59]), (.up 27 [28, 11, 91]), (.up 27 [31, 11, 59]), (.up 27 [31, 11, 91]), (.cycle [11, 27, 43, 59]), (.up 11 [27, 43, 75]), (.up 27 [11, 59, 91]), (.cycle [11, 27, 75, 91]), (.nth 10 31 35), (.nth 10 31 37), (.nth 10 31 47), (.nth 10 31 55), (.nth 10 31 59), (.nth 10 31 61), (.nth 10 31 62), (.up 43 [41, 35, 11]), (.up 43 [44, 35, 11]), (.up 43 [47, 35, 11]), (.up 43 [35, 59, 11]), (.up 43 [35, 11, 107]), (.nth 10 35 37), (.nth 10 35 45)]) else (if page < 20 then [(.nth 10 35 47), (.nth 10 35 55), (.nth 10 35 57), (.nth 10 35 59), (.nth 10 35 61), (.nth 10 36 61), (.nth 10 37 41), (.nth 10 37 47), (.nth 10 37 55), (.nth 10 37 59), (.nth 10 37 61), (.up 43 [44, 41, 11]), (.up 43 [41, 47, 11]), (.up 43 [41, 59, 11]), (.up 43 [41, 11, 107]), (.nth 10 41 61), (.nth 10 41 62), (.up 43 [44, 47, 11]), (.up 43 [44, 11, 107]), (.up 43 [47, 59, 11]), (.up 43 [47, 11, 107]), (.up 43 [59, 11, 107]), (.cycle [11, 43, 75, 107]), (.nth 10 46 61), (.nth 10 47 55), (.nth 10 47 59), (.nth 10 47 61), (.nth 10 55 59), (.nth 10 55 61), (.nth 10 59 61), (.up 75 [76, 67, 11]), (.up 75 [79, 67, 11]), (.up 75 [67, 91, 11]), (.up 75 [67, 107, 11]), (.up 75 [76, 79, 11]), (.up 75 [76, 91, 11]), (.up 75 [76, 107, 11]), (.up 75 [79, 91, 11]), (.up 75 [79, 107, 11]), (.up 75 [91, 107, 11]), (.low 16 [15, 14, 12, 32, 48, 80]), (.pair 11 0 16 0), (.low 28 [27, 26, 32, 20, 12, 92]), (.low 28 [27, 26, 20, 12, 60, 92]), (.low 28 [27, 32, 20, 12, 60, 92]), (.pair 11 0 19 0), (.pair 11 0 22 0), (.low 28 [27, 26, 32, 12, 60, 92]), (.pair 11 0 25 0), (.pair 11 0 26 0), (.pair 11 0 31 0), (.pair 11 0 32 0), (.low 44 [43, 42, 48, 36, 12, 108]), (.low 44 [43, 42, 36, 60, 12, 108]), (.low 44 [42, 48, 36, 60, 12, 108]), (.low 44 [43, 48, 36, 60, 12, 108]), (.pair 11 0 35 0), (.pair 11 0 37 0), (.pair 11 0 38 0), (.low 44 [43, 42, 48, 60, 12, 108]), (.pair 11 0 41 0), (.pair 11 0 42 0), (.pair 11 0 47 0), (.pair 11 0 55 0)] else [(.pair 11 0 59 0), (.pair 11 0 61 0), (.pair 11 0 62 0), (.low 76 [75, 74, 80, 68, 92, 12]), (.low 76 [75, 74, 80, 68, 108, 12]), (.low 76 [75, 74, 68, 92, 108, 12]), (.low 76 [74, 80, 68, 92, 108, 12]), (.low 76 [75, 80, 68, 92, 108, 12]), (.pair 4 1 11 0), (.pair 8 1 11 0), (.low 76 [75, 74, 80, 92, 108, 12]), (.pair 11 0 16 1), (.pair 11 0 32 1), (.hole 11), (.dbl 11 0), (.up 16 [14, 12, 32]), (.up 16 [14, 12, 48]), (.up 16 [14, 12, 80]), (.up 16 [15, 12, 32]), (.up 16 [15, 12, 48]), (.cycle [12, 16, 28, 32]), (.up 12 [16, 28, 44]), (.up 12 [16, 28, 76]), (.up 16 [12, 32, 48]), (.up 16 [12, 32, 80]), (.cycle [12, 16, 44, 48]), (.up 12 [16, 44, 76]), (.up 16 [12, 48, 80]), (.cycle [12, 16, 76, 80]), (.nth 11 18 24), (.nth 11 18 25), (.nth 11 18 30), (.nth 11 18 31), (.nth 11 18 35), (.nth 11 18 37), (.nth 11 18 41), (.nth 11 18 47), (.nth 11 18 55), (.nth 11 18 59), (.nth 11 18 61), (.nth 11 19 22), (.nth 11 19 24), (.up 28 [26, 20, 12]), (.nth 11 19 25), (.up 28 [27, 20, 12]), (.nth 11 19 26), (.up 28 [32, 20, 12]), (.up 28 [20, 12, 60]), (.up 28 [20, 12, 92]), (.nth 11 19 30), (.nth 11 19 31), (.nth 11 19 33), (.nth 11 19 34), (.nth 11 19 35), (.nth 11 19 36), (.nth 11 19 37), (.nth 11 19 38), (.nth 11 19 39), (.nth 11 19 40), (.nth 11 19 41), (.nth 11 19 42), (.nth 11 19 45), (.nth 11 19 46), (.nth 11 19 47)]))) else (if page < 24 then (if page < 22 then [(.nth 11 19 54), (.nth 11 19 55), (.nth 11 19 57), (.nth 11 19 58), (.nth 11 19 59), (.nth 11 19 60), (.nth 11 19 61), (.nth 11 19 62), (.nth 11 19 63), (.nth 11 22 24), (.nth 11 22 25), (.nth 11 22 26), (.nth 11 22 31), (.nth 11 22 34), (.nth 11 22 35), (.nth 11 22 46), (.nth 11 22 47), (.nth 11 22 55), (.nth 11 22 59), (.nth 11 22 61), (.nth 11 22 62), (.nth 11 24 30), (.nth 11 24 31), (.nth 11 24 33), (.nth 11 24 34), (.nth 11 24 35), (.nth 11 24 39), (.nth 11 24 40), (.nth 11 24 41), (.nth 11 24 47), (.nth 11 24 54), (.nth 11 24 55), (.nth 11 24 58), (.nth 11 24 59), (.nth 11 24 61), (.up 28 [27, 26, 12]), (.nth 11 25 26), (.up 28 [26, 32, 12]), (.up 28 [26, 12, 60]), (.up 28 [26, 12, 92]), (.nth 11 25 30), (.nth 11 25 31), (.nth 11 25 33), (.nth 11 25 34), (.nth 11 25 35), (.nth 11 25 36), (.nth 11 25 37), (.nth 11 25 38), (.nth 11 25 39), (.nth 11 25 40), (.nth 11 25 41), (.nth 11 25 42), (.nth 11 25 45), (.nth 11 25 46), (.nth 11 25 47), (.nth 11 25 51), (.nth 11 25 54), (.nth 11 25 55), (.nth 11 25 57), (.nth 11 25 58), (.nth 11 25 59), (.nth 11 25 60), (.nth 11 25 61), (.nth 11 25 62)] else (if page < 23 then [(.nth 11 25 63), (.up 28 [27, 32, 12]), (.up 28 [27, 12, 60]), (.up 28 [27, 12, 92]), (.nth 11 26 31), (.nth 11 26 35), (.nth 11 26 37), (.nth 11 26 39), (.nth 11 26 40), (.nth 11 26 41), (.nth 11 26 46), (.nth 11 26 47), (.nth 11 26 55), (.nth 11 26 57), (.nth 11 26 59), (.nth 11 26 60), (.nth 11 26 61), (.nth 11 26 62), (.up 28 [32, 12, 60]), (.up 28 [32, 12, 92]), (.cycle [12, 28, 44, 60]), (.up 12 [28, 44, 76]), (.up 28 [12, 60, 92]), (.cycle [12, 28, 76, 92]), (.nth 11 30 31), (.nth 11 30 35), (.nth 11 30 37), (.nth 11 30 41), (.nth 11 30 45), (.nth 11 30 47), (.nth 11 30 55), (.nth 11 30 59), (.nth 11 30 61), (.nth 11 31 33), (.nth 11 31 34), (.nth 11 31 35), (.nth 11 31 36), (.nth 11 31 37), (.nth 11 31 38), (.nth 11 31 39), (.nth 11 31 40), (.nth 11 31 41), (.nth 11 31 42), (.nth 11 31 45), (.nth 11 31 46), (.nth 11 31 47), (.nth 11 31 51), (.nth 11 31 54), (.nth 11 31 55), (.nth 11 31 57), (.nth 11 31 58), (.nth 11 31 59), (.nth 11 31 60), (.nth 11 31 61), (.nth 11 31 62), (.nth 11 33 42), (.nth 11 33 47), (.nth 11 33 55), (.nth 11 33 57), (.nth 11 33 59), (.nth 11 33 61), (.nth 11 34 37), (.nth 11 34 47), (.nth 11 34 55)] else [(.nth 11 34 59), (.nth 11 34 60), (.nth 11 35 36), (.nth 11 35 37), (.nth 11 35 38), (.nth 11 35 40), (.up 44 [42, 36, 12]), (.nth 11 35 41), (.up 44 [43, 36, 12]), (.nth 11 35 42), (.up 44 [48, 36, 12]), (.up 44 [36, 60, 12]), (.up 44 [36, 12, 108]), (.nth 11 35 45), (.nth 11 35 46), (.nth 11 35 47), (.nth 11 35 54), (.nth 11 35 55), (.nth 11 35 57), (.nth 11 35 58), (.nth 11 35 59), (.nth 11 35 61), (.nth 11 35 62), (.nth 11 35 63), (.nth 11 36 42), (.nth 11 36 46), (.nth 11 36 47), (.nth 11 36 55), (.nth 11 36 59), (.nth 11 36 60), (.nth 11 37 41), (.nth 11 37 46), (.nth 11 37 47), (.nth 11 37 51), (.nth 11 37 55), (.nth 11 37 57), (.nth 11 37 59), (.nth 11 37 60), (.nth 11 37 61), (.nth 11 38 45), (.nth 11 38 47), (.nth 11 38 51), (.nth 11 38 55), (.nth 11 38 60), (.nth 11 38 61), (.nth 11 39 59), (.nth 11 39 61), (.nth 11 40 47), (.nth 11 40 55), (.nth 11 40 58), (.nth 11 40 60), (.nth 11 40 61), (.up 44 [43, 42, 12]), (.nth 11 41 42), (.up 44 [42, 48, 12]), (.up 44 [42, 60, 12]), (.up 44 [42, 12, 108]), (.nth 11 41 47), (.nth 11 41 55), (.nth 11 41 59), (.nth 11 41 60), (.nth 11 41 61), (.up 44 [43, 48, 12]), (.up 44 [43, 60, 12])])) else (if page < 26 then (if page < 25 then [(.up 44 [43, 12, 108]), (.nth 11 42 47), (.nth 11 42 55), (.up 44 [48, 60, 12]), (.up 44 [48, 12, 108]), (.up 44 [60, 12, 108]), (.cycle [12, 44, 76, 108]), (.nth 11 45 55), (.nth 11 45 59), (.nth 11 46 55), (.nth 11 46 59), (.nth 11 46 61), (.nth 11 47 51), (.nth 11 47 54), (.nth 11 47 55), (.nth 11 47 57), (.nth 11 47 58), (.nth 11 47 59), (.nth 11 47 60), (.nth 11 47 61), (.nth 11 47 62), (.nth 11 51 58), (.nth 11 51 61), (.nth 11 54 55), (.nth 11 54 59), (.nth 11 55 57), (.nth 11 55 58), (.nth 11 55 59), (.nth 11 55 60), (.nth 11 55 61), (.nth 11 55 62), (.nth 11 58 61), (.nth 11 59 60), (.nth 11 59 61), (.nth 11 59 62), (.nth 11 61 62), (.up 76 [74, 68, 12]), (.up 76 [75, 68, 12]), (.up 76 [80, 68, 12]), (.up 76 [68, 92, 12]), (.up 76 [68, 108, 12]), (.up 76 [75, 74, 12]), (.up 76 [74, 80, 12]), (.up 76 [74, 92, 12]), (.up 76 [74, 108, 12]), (.up 76 [75, 80, 12]), (.up 76 [75, 92, 12]), (.up 76 [75, 108, 12]), (.up 76 [80, 92, 12]), (.up 76 [80, 108, 12]), (.up 76 [92, 108, 12]), (.pin 12 0), (.up 13 [14, 15, 77]), (.up 14 [13, 16, 30]), (.up 14 [13, 16, 46]), (.up 13 [14, 29, 77]), (.up 14 [13, 30, 46]), (.up 13 [14, 45, 77]), (.cycle [13, 14, 77, 78]), (.up 15 [16, 13, 31]), (.up 15 [16, 13, 47]), (.up 13 [15, 29, 77]), (.up 15 [13, 31, 47]), (.up 13 [15, 45, 77])] else [(.cycle [13, 15, 77, 79]), (.up 29 [25, 21, 13]), (.up 29 [31, 21, 13]), (.up 29 [21, 13, 61]), (.up 29 [30, 25, 13]), (.up 29 [31, 25, 13]), (.up 29 [25, 13, 61]), (.up 29 [30, 31, 13]), (.up 29 [30, 13, 61]), (.up 29 [31, 13, 61]), (.up 13 [29, 45, 77]), (.cycle [13, 29, 77, 93]), (.up 45 [41, 37, 13]), (.up 45 [46, 37, 13]), (.up 45 [47, 37, 13]), (.up 45 [37, 61, 13]), (.up 45 [46, 41, 13]), (.up 45 [47, 41, 13]), (.up 45 [41, 61, 13]), (.up 45 [46, 47, 13]), (.up 45 [46, 61, 13]), (.up 45 [47, 61, 13]), (.cycle [13, 45, 77, 109]), (.up 77 [78, 69, 13]), (.up 77 [79, 69, 13]), (.up 77 [69, 93, 13]), (.up 77 [69, 109, 13]), (.up 77 [78, 73, 13]), (.up 77 [79, 73, 13]), (.up 77 [73, 93, 13]), (.up 77 [73, 109, 13]), (.up 77 [78, 79, 13]), (.up 77 [78, 93, 13]), (.up 77 [78, 109, 13]), (.up 77 [79, 93, 13]), (.up 77 [79, 109, 13]), (.up 77 [93, 109, 13]), (.low 30 [29, 32, 26, 14, 62, 94]), (.low 46 [45, 48, 42, 38, 14, 110]), (.low 46 [45, 42, 38, 62, 14, 110]), (.low 46 [48, 42, 38, 62, 14, 110]), (.low 46 [45, 48, 38, 62, 14, 110]), (.low 46 [45, 48, 42, 62, 14, 110]), (.low 78 [80, 74, 70, 94, 110, 14]), (.hole 13), (.up 16 [14, 32, 48]), (.up 16 [14, 32, 80]), (.up 30 [26, 22, 14]), (.up 30 [32, 22, 14]), (.up 30 [22, 14, 62]), (.up 46 [42, 38, 14]), (.up 46 [48, 38, 14]), (.up 46 [38, 62, 14]), (.up 46 [38, 14, 110]), (.up 46 [48, 42, 14]), (.up 46 [42, 62, 14]), (.up 46 [42, 14, 110]), (.up 46 [48, 62, 14]), (.up 46 [48, 14, 110]), (.low 31 [32, 29, 27, 23, 15, 95]), (.low 31 [29, 27, 23, 15, 63, 95]), (.low 31 [32, 27, 23, 15, 63, 95]), (.low 31 [32, 29, 23, 15, 63, 95]), (.low 31 [32, 29, 27, 15, 63, 95])]) else (if page < 27 then [(.low 47 [48, 45, 43, 39, 63, 15]), (.low 47 [48, 45, 43, 39, 15, 111]), (.low 47 [45, 43, 39, 63, 15, 111]), (.low 47 [48, 43, 39, 63, 15, 111]), (.low 47 [48, 45, 39, 63, 15, 111]), (.low 47 [48, 45, 43, 63, 15, 111]), (.low 79 [80, 75, 71, 95, 111, 15]), (.hole 14), (.up 16 [15, 32, 48]), (.up 16 [15, 48, 80]), (.up 31 [27, 23, 15]), (.up 31 [32, 23, 15]), (.up 31 [23, 15, 63]), (.up 31 [23, 15, 95]), (.up 31 [32, 27, 15]), (.up 31 [27, 15, 63]), (.up 31 [27, 15, 95]), (.up 31 [32, 15, 63]), (.up 31 [32, 15, 95]), (.up 31 [15, 63, 95]), (.up 47 [43, 39, 15]), (.up 47 [48, 39, 15]), (.up 47 [39, 63, 15]), (.up 47 [39, 15, 111]), (.up 47 [48, 43, 15]), (.up 47 [43, 63, 15]), (.up 47 [48, 63, 15]), (.up 47 [48, 15, 111]), (.up 47 [63, 15, 111]), (.low 32 [31, 30, 28, 24, 16, 64]), (.low 32 [31, 30, 28, 24, 16, 96]), (.low 32 [30, 28, 24, 16, 64, 96]), (.low 32 [31, 28, 24, 16, 64, 96]), (.low 32 [31, 30, 24, 16, 64, 96]), (.low 32 [31, 30, 28, 16, 64, 96]), (.low 48 [47, 46, 44, 40, 64, 16]), (.low 48 [47, 46, 44, 40, 16, 112]), (.low 48 [46, 44, 40, 64, 16, 112]), (.low 48 [47, 44, 40, 64, 16, 112]), (.low 48 [47, 46, 40, 64, 16, 112]), (.low 48 [47, 46, 44, 64, 16, 112]), (.low 80 [79, 78, 76, 72, 96, 16]), (.low 80 [79, 78, 76, 72, 112, 16]), (.low 80 [78, 76, 72, 96, 112, 16]), (.low 80 [79, 76, 72, 96, 112, 16]), (.low 80 [79, 78, 72, 96, 112, 16]), (.low 80 [79, 78, 76, 96, 112, 16]), (.hole 15), (.dbl 15 0), (.nth 15 19 25), (.nth 15 19 35), (.nth 15 19 37), (.nth 15 19 38), (.nth 15 19 41), (.nth 15 19 55), (.nth 15 19 59), (.nth 15 19 61), (.nth 15 22 35), (.nth 15 22 55), (.up 32 [28, 24, 16]), (.up 32 [31, 24, 16]), (.up 32 [24, 16, 64]), (.up 32 [24, 16, 96]), (.nth 15 25 55)] else [(.nth 15 25 59), (.nth 15 25 61), (.up 32 [30, 28, 16]), (.up 32 [31, 28, 16]), (.up 32 [28, 16, 64]), (.up 32 [28, 16, 96]), (.up 32 [31, 30, 16]), (.up 32 [30, 16, 64]), (.up 32 [30, 16, 96]), (.up 32 [31, 16, 64]), (.up 32 [31, 16, 96]), (.cycle [16, 32, 48, 64]), (.up 16 [32, 48, 80]), (.up 32 [16, 64, 96]), (.cycle [16, 32, 80, 96]), (.nth 15 35 36), (.nth 15 35 40), (.nth 15 35 41), (.nth 15 35 55), (.nth 15 35 59), (.nth 15 35 61), (.nth 15 37 41), (.nth 15 37 55), (.nth 15 37 59), (.nth 15 37 61), (.up 48 [44, 40, 16]), (.up 48 [46, 40, 16]), (.up 48 [47, 40, 16]), (.up 48 [40, 64, 16]), (.up 48 [40, 16, 112]), (.nth 15 41 62), (.up 48 [46, 44, 16]), (.up 48 [47, 44, 16]), (.up 48 [44, 64, 16]), (.up 48 [44, 16, 112]), (.up 48 [47, 46, 16]), (.up 48 [46, 64, 16]), (.up 48 [46, 16, 112]), (.up 48 [47, 64, 16]), (.up 48 [47, 16, 112]), (.up 48 [64, 16, 112]), (.cycle [16, 48, 80, 112]), (.nth 15 55 59), (.nth 15 55 61), (.nth 15 59 61), (.up 80 [76, 72, 16]), (.up 80 [78, 72, 16]), (.up 80 [72, 96, 16]), (.up 80 [72, 112, 16]), (.up 80 [79, 76, 16]), (.up 80 [76, 96, 16]), (.up 80 [76, 112, 16]), (.up 80 [78, 96, 16]), (.up 80 [78, 112, 16]), (.up 80 [79, 96, 16]), (.up 80 [79, 112, 16]), (.up 80 [96, 112, 16]), (.low 19 [20, 17, 23, 27, 51, 83]), (.low 49 [50, 51, 53, 57, 33, 17]), (.hole 16), (.pair 16 0 19 0), (.pair 16 0 22 0), (.pair 16 0 25 0), (.pair 16 0 26 0)]))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then [(.pair 16 0 31 0), (.pair 16 0 32 0), (.pair 16 0 35 0), (.pair 16 0 37 0), (.pair 16 0 38 0), (.pair 16 0 41 0), (.pair 16 0 42 0), (.pair 16 0 47 0), (.up 49 [50, 17, 113]), (.up 49 [51, 17, 113]), (.up 49 [53, 17, 113]), (.up 49 [57, 17, 113]), (.pair 16 0 55 0), (.pair 16 0 59 0), (.pair 16 0 61 0), (.pair 16 0 62 0), (.pair 4 1 16 0), (.pair 8 1 16 0), (.pair 16 0 32 1), (.low 20 [19, 18, 24, 28, 52, 84]), (.low 26 [25, 28, 30, 18, 58, 90]), (.low 50 [52, 54, 58, 34, 18, 114]), (.low 82 [81, 84, 90, 66, 114, 18]), (.hole 17), (.up 20 [19, 18, 28]), (.up 20 [19, 18, 52]), (.up 20 [19, 18, 84]), (.up 18 [20, 22, 26]), (.up 18 [20, 22, 50]), (.up 20 [18, 28, 52]), (.up 20 [18, 28, 84]), (.up 20 [18, 52, 84]), (.up 22 [21, 18, 86]), (.up 22 [24, 18, 86]), (.up 18 [22, 26, 50]), (.up 22 [18, 30, 86]), (.up 22 [18, 54, 86]), (.cycle [18, 22, 82, 86]), (.up 26 [25, 28, 18]), (.up 26 [25, 18, 58]), (.up 26 [25, 18, 90]), (.up 26 [28, 18, 58]), (.up 26 [28, 18, 90]), (.up 26 [18, 58, 90]), (.up 50 [49, 34, 18]), (.up 50 [49, 52, 18]), (.up 50 [49, 58, 18]), (.low 23 [24, 21, 19, 31, 55, 87]), (.low 27 [28, 25, 31, 19, 59, 91]), (.low 51 [52, 55, 59, 35, 19, 115]), (.low 83 [84, 81, 87, 91, 67, 19]), (.low 83 [84, 81, 87, 67, 115, 19]), (.low 83 [84, 81, 91, 67, 115, 19]), (.low 83 [81, 87, 91, 67, 115, 19]), (.low 83 [84, 81, 87, 91, 115, 19]), (.hole 18), (.dbl 18 0), (.up 19 [20, 23, 27]), (.up 19 [20, 23, 51]), (.up 19 [20, 23, 83]), (.up 20 [19, 24, 52]), (.up 20 [19, 24, 84]), (.cycle [19, 20, 27, 28]), (.up 19 [20, 27, 51])] else (if page < 30 then [(.up 19 [20, 27, 83]), (.up 20 [19, 28, 52]), (.up 20 [19, 28, 84]), (.nth 18 19 47), (.cycle [19, 20, 51, 52]), (.up 19 [20, 51, 83]), (.up 20 [19, 52, 84]), (.nth 18 19 59), (.cycle [19, 20, 83, 84]), (.up 23 [21, 19, 31]), (.up 23 [21, 19, 55]), (.up 23 [21, 19, 87]), (.up 23 [24, 19, 87]), (.cycle [19, 23, 27, 31]), (.up 19 [23, 27, 51]), (.up 19 [23, 27, 83]), (.up 23 [19, 31, 55]), (.up 23 [19, 31, 87]), (.up 23 [19, 55, 87]), (.cycle [19, 23, 83, 87]), (.up 27 [28, 25, 19]), (.up 27 [25, 31, 19]), (.up 27 [25, 19, 59]), (.up 27 [25, 19, 91]), (.nth 18 24 31), (.nth 18 24 37), (.nth 18 24 40), (.nth 18 24 47), (.nth 18 24 55), (.nth 18 24 61), (.nth 18 25 31), (.nth 18 25 35), (.nth 18 25 41), (.nth 18 25 55), (.nth 18 25 59), (.nth 18 25 61), (.up 27 [28, 31, 19]), (.up 27 [28, 19, 59]), (.up 27 [28, 19, 91]), (.up 27 [31, 19, 59]), (.up 27 [31, 19, 91]), (.up 19 [27, 51, 83]), (.up 27 [19, 59, 91]), (.cycle [19, 27, 83, 91]), (.nth 18 31 35), (.nth 18 31 36), (.nth 18 31 37), (.nth 18 31 42), (.nth 18 31 46), (.nth 18 31 47), (.nth 18 31 55), (.nth 18 31 59), (.nth 18 31 60), (.nth 18 31 61), (.nth 18 31 62), (.up 51 [49, 35, 19]), (.nth 18 35 36), (.nth 18 35 37), (.nth 18 35 41), (.nth 18 35 47), (.nth 18 35 55), (.nth 18 35 59), (.nth 18 35 61), (.nth 18 36 47)] else [(.nth 18 36 61), (.nth 18 37 47), (.nth 18 37 55), (.nth 18 37 59), (.nth 18 37 61), (.nth 18 38 55), (.nth 18 41 61), (.nth 18 47 55), (.nth 18 47 59), (.nth 18 47 61), (.up 51 [52, 49, 19]), (.up 51 [49, 55, 19]), (.up 51 [49, 59, 19]), (.nth 18 55 59), (.nth 18 55 61), (.nth 18 55 62), (.nth 18 59 61), (.nth 18 59 62), (.nth 18 61 62), (.up 83 [84, 67, 19]), (.up 83 [87, 67, 19]), (.up 83 [91, 67, 19]), (.up 83 [67, 115, 19]), (.up 83 [84, 87, 19]), (.up 83 [84, 91, 19]), (.up 83 [84, 115, 19]), (.up 83 [87, 91, 19]), (.up 83 [87, 115, 19]), (.up 83 [91, 115, 19]), (.pair 19 0 22 0), (.low 28 [27, 26, 32, 20, 60, 92]), (.pair 19 0 25 0), (.pair 19 0 26 0), (.pair 19 0 31 0), (.pair 19 0 32 0), (.low 52 [51, 50, 56, 36, 20, 116]), (.low 52 [51, 50, 60, 36, 20, 116]), (.low 52 [51, 56, 60, 36, 20, 116]), (.pair 19 0 35 0), (.pair 19 0 37 0), (.pair 19 0 38 0), (.pair 19 0 41 0), (.pair 19 0 42 0), (.pair 19 0 47 0), (.low 52 [51, 50, 56, 60, 20, 116]), (.pair 19 0 55 0), (.pair 19 0 59 0), (.pair 19 0 61 0), (.pair 19 0 62 0), (.low 84 [83, 82, 88, 92, 68, 20]), (.low 84 [83, 82, 88, 68, 116, 20]), (.low 84 [83, 82, 92, 68, 116, 20]), (.low 84 [82, 88, 92, 68, 116, 20]), (.low 84 [83, 88, 92, 68, 116, 20]), (.pair 4 1 19 0), (.pair 8 1 19 0), (.pair 16 1 19 0), (.low 84 [83, 82, 88, 92, 116, 20]), (.pair 19 0 32 1), (.hole 19), (.dbl 19 0), (.up 24 [23, 22, 20]), (.up 24 [22, 20, 32]), (.up 24 [22, 20, 56])])) else (if page < 33 then (if page < 32 then [(.nth 19 22 24), (.nth 19 22 25), (.nth 19 22 26), (.nth 19 22 30), (.nth 19 22 31), (.nth 19 22 35), (.nth 19 22 36), (.nth 19 22 37), (.nth 19 22 38), (.nth 19 22 41), (.nth 19 22 43), (.nth 19 22 46), (.nth 19 22 47), (.nth 19 22 55), (.nth 19 22 57), (.nth 19 22 59), (.nth 19 22 61), (.nth 19 22 62), (.nth 19 22 63), (.up 20 [24, 28, 52]), (.up 20 [24, 28, 84]), (.cycle [20, 24, 52, 56]), (.up 20 [24, 52, 84]), (.nth 19 24 31), (.nth 19 24 35), (.nth 19 24 36), (.nth 19 24 37), (.nth 19 24 41), (.nth 19 24 42), (.nth 19 24 46), (.nth 19 24 47), (.nth 19 24 54), (.nth 19 24 55), (.nth 19 24 59), (.nth 19 24 60), (.nth 19 24 61), (.nth 19 24 62), (.nth 19 24 63), (.up 28 [27, 26, 20]), (.nth 19 25 26), (.up 28 [26, 32, 20]), (.up 28 [26, 20, 60]), (.up 28 [26, 20, 92]), (.nth 19 25 30), (.nth 19 25 31), (.nth 19 25 33), (.nth 19 25 34), (.nth 19 25 35), (.nth 19 25 36), (.nth 19 25 37), (.nth 19 25 38), (.nth 19 25 39), (.nth 19 25 40), (.nth 19 25 41), (.nth 19 25 42), (.nth 19 25 43), (.nth 19 25 45), (.nth 19 25 46), (.nth 19 25 47), (.nth 19 25 54), (.nth 19 25 55), (.nth 19 25 58), (.nth 19 25 59), (.nth 19 25 60)] else [(.nth 19 25 61), (.nth 19 25 62), (.nth 19 25 63), (.up 28 [27, 32, 20]), (.up 28 [27, 20, 60]), (.up 28 [27, 20, 92]), (.nth 19 26 31), (.nth 19 26 34), (.nth 19 26 35), (.nth 19 26 40), (.nth 19 26 45), (.nth 19 26 54), (.nth 19 26 55), (.nth 19 26 59), (.nth 19 26 60), (.nth 19 26 61), (.nth 19 26 62), (.nth 19 26 63), (.up 28 [32, 20, 60]), (.up 28 [32, 20, 92]), (.cycle [20, 28, 52, 60]), (.up 20 [28, 52, 84]), (.up 28 [20, 60, 92]), (.cycle [20, 28, 84, 92]), (.nth 19 30 35), (.nth 19 30 36), (.nth 19 30 37), (.nth 19 30 38), (.nth 19 30 42), (.nth 19 30 47), (.nth 19 30 55), (.nth 19 30 59), (.nth 19 30 61), (.nth 19 31 33), (.nth 19 31 34), (.nth 19 31 35), (.nth 19 31 36), (.nth 19 31 37), (.nth 19 31 38), (.nth 19 31 39), (.nth 19 31 40), (.nth 19 31 41), (.nth 19 31 42), (.nth 19 31 43), (.nth 19 31 45), (.nth 19 31 46), (.nth 19 31 47), (.nth 19 31 54), (.nth 19 31 55), (.nth 19 31 57), (.nth 19 31 58), (.nth 19 31 59), (.nth 19 31 60), (.nth 19 31 61), (.nth 19 31 62), (.nth 19 33 35), (.nth 19 33 46), (.nth 19 33 47), (.nth 19 33 55), (.nth 19 33 59), (.nth 19 33 61), (.nth 19 34 37), (.nth 19 34 41), (.nth 19 34 45)]) else (if page < 34 then [(.nth 19 34 47), (.nth 19 34 54), (.nth 19 34 55), (.nth 19 34 57), (.nth 19 34 58), (.nth 19 34 59), (.nth 19 34 60), (.nth 19 34 61), (.nth 19 35 36), (.nth 19 35 37), (.nth 19 35 38), (.nth 19 35 40), (.nth 19 35 41), (.nth 19 35 42), (.nth 19 35 45), (.nth 19 35 46), (.nth 19 35 47), (.up 52 [50, 36, 20]), (.up 52 [51, 36, 20]), (.up 52 [56, 36, 20]), (.up 52 [60, 36, 20]), (.up 52 [36, 20, 116]), (.nth 19 35 54), (.nth 19 35 55), (.nth 19 35 57), (.nth 19 35 58), (.nth 19 35 59), (.nth 19 35 60), (.nth 19 35 61), (.nth 19 35 62), (.nth 19 35 63), (.nth 19 36 41), (.nth 19 36 46), (.nth 19 36 47), (.nth 19 36 54), (.nth 19 36 55), (.nth 19 36 59), (.nth 19 36 60), (.nth 19 36 61), (.nth 19 36 63), (.nth 19 37 38), (.nth 19 37 40), (.nth 19 37 41), (.nth 19 37 42), (.nth 19 37 43), (.nth 19 37 46), (.nth 19 37 47), (.nth 19 37 54), (.nth 19 37 55), (.nth 19 37 57), (.nth 19 37 58), (.nth 19 37 59), (.nth 19 37 60), (.nth 19 37 61), (.nth 19 37 62), (.nth 19 38 45), (.nth 19 38 55), (.nth 19 38 57), (.nth 19 38 59), (.nth 19 38 61), (.nth 19 39 59), (.nth 19 40 46), (.nth 19 40 47), (.nth 19 40 55)] else [(.nth 19 40 59), (.nth 19 40 61), (.nth 19 41 42), (.nth 19 41 46), (.nth 19 41 47), (.nth 19 41 55), (.nth 19 41 58), (.nth 19 41 59), (.nth 19 41 60), (.nth 19 41 61), (.nth 19 41 63), (.nth 19 42 47), (.nth 19 42 55), (.nth 19 42 57), (.nth 19 42 59), (.nth 19 43 55), (.nth 19 45 55), (.nth 19 45 59), (.nth 19 45 62), (.nth 19 46 55), (.nth 19 46 59), (.nth 19 46 60), (.nth 19 46 61), (.nth 19 47 54), (.nth 19 47 55), (.nth 19 47 57), (.nth 19 47 58), (.nth 19 47 59), (.nth 19 47 60), (.nth 19 47 61), (.nth 19 47 62), (.up 52 [50, 56, 20]), (.up 52 [50, 60, 20]), (.up 52 [51, 56, 20]), (.up 52 [51, 60, 20]), (.up 52 [56, 60, 20]), (.up 52 [56, 20, 116]), (.up 52 [60, 20, 116]), (.cycle [20, 52, 84, 116]), (.nth 19 54 59), (.nth 19 54 61), (.nth 19 55 57), (.nth 19 55 58), (.nth 19 55 59), (.nth 19 55 60), (.nth 19 55 61), (.nth 19 55 62), (.nth 19 57 62), (.nth 19 58 61), (.nth 19 59 60), (.nth 19 59 61), (.nth 19 59 62), (.nth 19 61 62), (.up 84 [82, 68, 20]), (.up 84 [83, 68, 20]), (.up 84 [88, 68, 20]), (.up 84 [92, 68, 20]), (.up 84 [68, 116, 20]), (.up 84 [83, 82, 20]), (.up 84 [82, 92, 20]), (.up 84 [82, 116, 20]), (.up 84 [83, 88, 20]), (.up 84 [83, 92, 20]), (.up 84 [83, 116, 20])]))) else (if page < 38 then (if page < 36 then [(.up 84 [88, 92, 20]), (.up 84 [88, 116, 20]), (.up 84 [92, 116, 20]), (.low 29 [30, 31, 25, 21, 61, 93]), (.low 53 [54, 55, 61, 37, 21, 117]), (.low 85 [87, 81, 93, 69, 117, 21]), (.hole 20), (.up 21 [22, 23, 29]), (.up 21 [22, 23, 53]), (.up 22 [21, 24, 86]), (.up 21 [22, 29, 53]), (.up 22 [21, 30, 86]), (.up 22 [21, 54, 86]), (.cycle [21, 22, 85, 86]), (.up 23 [21, 31, 55]), (.up 23 [21, 31, 87]), (.up 23 [21, 55, 87]), (.up 53 [49, 37, 21]), (.up 53 [55, 49, 21]), (.up 53 [49, 61, 21]), (.pin 21 0), (.up 24 [23, 22, 32]), (.up 24 [23, 22, 56]), (.up 22 [24, 30, 86]), (.up 24 [22, 32, 56]), (.up 22 [24, 54, 86]), (.cycle [22, 24, 86, 88]), (.up 30 [29, 26, 22]), (.up 30 [32, 26, 22]), (.up 30 [26, 22, 62]), (.up 30 [26, 22, 94]), (.up 30 [29, 32, 22]), (.up 30 [29, 22, 62]), (.up 30 [32, 22, 62]), (.up 22 [30, 54, 86]), (.cycle [22, 30, 86, 94]), (.up 54 [50, 38, 22]), (.up 54 [53, 38, 22]), (.up 54 [56, 38, 22]), (.up 54 [62, 38, 22]), (.up 54 [56, 50, 22]), (.up 54 [50, 62, 22]), (.up 54 [53, 56, 22]), (.up 54 [53, 62, 22]), (.up 54 [56, 62, 22]), (.cycle [22, 54, 86, 118]), (.up 86 [82, 70, 22]), (.up 86 [85, 70, 22]), (.up 86 [88, 70, 22]), (.up 86 [94, 70, 22]), (.up 86 [70, 118, 22]), (.up 86 [85, 82, 22]), (.up 86 [88, 82, 22]), (.up 86 [82, 94, 22]), (.up 86 [82, 118, 22]), (.up 86 [85, 88, 22]), (.up 86 [85, 94, 22]), (.up 86 [85, 118, 22]), (.up 86 [88, 94, 22]), (.up 86 [88, 118, 22]), (.up 86 [94, 118, 22]), (.pair 22 0 25 0), (.low 31 [32, 29, 27, 23, 63, 95]), (.pair 22 0 26 0)] else (if page < 37 then [(.pair 22 0 31 0), (.pair 22 0 32 0), (.pair 22 0 35 0), (.pair 22 0 37 0), (.low 55 [56, 53, 51, 39, 23, 119]), (.low 55 [53, 51, 63, 39, 23, 119]), (.pair 22 0 38 0), (.pair 22 0 41 0), (.pair 22 0 42 0), (.pair 22 0 47 0), (.low 55 [56, 53, 51, 63, 23, 119]), (.pair 22 0 55 0), (.pair 22 0 59 0), (.pair 22 0 61 0), (.pair 22 0 62 0), (.pair 4 1 22 0), (.low 87 [88, 85, 83, 95, 71, 23]), (.low 87 [88, 85, 83, 71, 119, 23]), (.low 87 [85, 83, 95, 71, 119, 23]), (.low 87 [88, 83, 95, 71, 119, 23]), (.low 87 [88, 85, 95, 71, 119, 23]), (.pair 8 1 22 0), (.pair 16 1 22 0), (.low 87 [88, 85, 83, 95, 119, 23]), (.pair 22 0 32 1), (.hole 22), (.dbl 22 0), (.up 23 [24, 55, 87]), (.nth 22 24 31), (.nth 22 24 33), (.nth 22 24 36), (.nth 22 24 37), (.nth 22 24 55), (.nth 22 24 61), (.nth 22 25 26), (.nth 22 25 31), (.nth 22 25 33), (.nth 22 25 38), (.nth 22 25 40), (.nth 22 25 55), (.nth 22 25 60), (.nth 22 25 61), (.up 31 [29, 27, 23]), (.up 31 [32, 27, 23]), (.up 31 [27, 23, 63]), (.up 31 [27, 23, 95]), (.nth 22 26 31), (.nth 22 26 59), (.nth 22 26 60), (.nth 22 26 62), (.nth 22 27 35), (.nth 22 27 38), (.nth 22 27 61), (.up 31 [32, 29, 23]), (.up 31 [29, 23, 63]), (.up 31 [29, 23, 95]), (.up 31 [32, 23, 63]), (.up 31 [32, 23, 95]), (.cycle [23, 31, 55, 63]), (.up 23 [31, 55, 87]), (.up 31 [23, 63, 95]), (.cycle [23, 31, 87, 95]), (.nth 22 31 35), (.nth 22 31 38)] else [(.nth 22 31 39), (.nth 22 31 41), (.nth 22 31 43), (.nth 22 31 46), (.nth 22 31 47), (.nth 22 31 51), (.nth 22 31 55), (.nth 22 31 57), (.nth 22 31 58), (.nth 22 31 59), (.nth 22 31 60), (.nth 22 31 61), (.nth 22 31 62), (.nth 22 33 47), (.nth 22 33 55), (.nth 22 34 55), (.nth 22 34 62), (.nth 22 35 36), (.nth 22 35 37), (.nth 22 35 38), (.nth 22 35 42), (.nth 22 35 55), (.nth 22 35 59), (.nth 22 35 61), (.nth 22 35 62), (.nth 22 36 40), (.nth 22 36 41), (.nth 22 36 55), (.nth 22 36 60), (.nth 22 36 61), (.nth 22 37 38), (.nth 22 37 55), (.nth 22 37 60), (.nth 22 37 61), (.nth 22 38 45), (.nth 22 38 47), (.up 55 [51, 39, 23]), (.up 55 [53, 39, 23]), (.up 55 [56, 39, 23]), (.up 55 [63, 39, 23]), (.up 55 [39, 23, 119]), (.nth 22 38 55), (.nth 22 38 58), (.nth 22 38 60), (.nth 22 38 61), (.nth 22 38 62), (.nth 22 40 47), (.nth 22 40 61), (.nth 22 40 62), (.nth 22 41 59), (.nth 22 41 60), (.nth 22 41 61), (.nth 22 42 60), (.nth 22 46 55), (.nth 22 47 55), (.nth 22 47 59), (.nth 22 47 60), (.nth 22 47 61), (.nth 22 47 62), (.up 55 [56, 51, 23]), (.up 55 [51, 63, 23]), (.up 55 [51, 23, 119]), (.nth 22 51 62), (.up 55 [56, 53, 23])])) else (if page < 40 then (if page < 39 then [(.up 55 [53, 63, 23]), (.up 55 [53, 23, 119]), (.up 55 [56, 63, 23]), (.up 55 [56, 23, 119]), (.up 55 [63, 23, 119]), (.cycle [23, 55, 87, 119]), (.nth 22 55 58), (.nth 22 55 59), (.nth 22 55 61), (.nth 22 55 62), (.nth 22 59 60), (.nth 22 59 61), (.nth 22 59 62), (.nth 22 61 62), (.up 87 [83, 71, 23]), (.up 87 [85, 71, 23]), (.up 87 [88, 71, 23]), (.up 87 [95, 71, 23]), (.up 87 [71, 119, 23]), (.up 87 [85, 83, 23]), (.up 87 [88, 83, 23]), (.up 87 [83, 95, 23]), (.up 87 [83, 119, 23]), (.up 87 [85, 95, 23]), (.up 87 [85, 119, 23]), (.up 87 [88, 95, 23]), (.up 87 [88, 119, 23]), (.up 87 [95, 119, 23]), (.low 32 [31, 30, 28, 24, 64, 96]), (.low 56 [55, 54, 52, 64, 40, 24]), (.low 56 [55, 54, 52, 40, 24, 120]), (.low 56 [54, 52, 64, 40, 24, 120]), (.low 56 [55, 52, 64, 40, 24, 120]), (.low 56 [55, 54, 64, 40, 24, 120]), (.low 56 [55, 54, 52, 64, 24, 120]), (.low 88 [87, 84, 96, 72, 120, 24]), (.hole 23), (.up 32 [31, 28, 24]), (.up 32 [28, 24, 64]), (.up 32 [28, 24, 96]), (.cycle [24, 32, 56, 64]), (.up 32 [24, 64, 96]), (.up 56 [52, 40, 24]), (.up 56 [55, 40, 24]), (.up 56 [40, 24, 120]), (.up 56 [55, 52, 24]), (.up 56 [52, 64, 24]), (.up 56 [52, 24, 120]), (.up 56 [55, 64, 24]), (.up 56 [55, 24, 120]), (.up 56 [64, 24, 120]), (.low 57 [58, 59, 61, 41, 25, 121]), (.low 89 [90, 91, 93, 81, 73, 25]), (.low 89 [90, 91, 81, 73, 121, 25]), (.low 89 [90, 93, 81, 73, 121, 25]), (.low 89 [91, 93, 81, 73, 121, 25]), (.hole 24), (.dbl 24 0), (.cycle [25, 26, 27, 28]), (.up 25 [26, 27, 29]), (.up 25 [26, 27, 57]), (.up 25 [26, 27, 89]), (.up 26 [25, 28, 30]), (.up 26 [25, 28, 58])] else [(.up 26 [25, 28, 90]), (.up 25 [26, 29, 57]), (.up 25 [26, 29, 89]), (.up 26 [25, 30, 58]), (.up 26 [25, 30, 90]), (.up 25 [26, 57, 89]), (.up 26 [25, 58, 90]), (.cycle [25, 26, 89, 90]), (.up 27 [28, 25, 31]), (.up 27 [28, 25, 59]), (.up 25 [27, 29, 57]), (.up 25 [27, 29, 89]), (.up 27 [25, 31, 59]), (.up 27 [25, 31, 91]), (.up 25 [27, 57, 89]), (.up 27 [25, 59, 91]), (.cycle [25, 27, 89, 91]), (.up 25 [29, 57, 89]), (.nth 24 30 36), (.nth 24 30 47), (.nth 24 31 35), (.nth 24 31 37), (.nth 24 31 40), (.nth 24 31 41), (.nth 24 31 42), (.nth 24 31 47), (.nth 24 31 55), (.nth 24 31 57), (.nth 24 31 58), (.nth 24 31 59), (.nth 24 31 60), (.nth 24 31 61), (.nth 24 31 62), (.nth 24 33 55), (.nth 24 33 59), (.nth 24 33 60), (.nth 24 33 62), (.nth 24 34 55), (.nth 24 35 37), (.nth 24 35 40), (.nth 24 35 41), (.nth 24 35 42), (.nth 24 35 47), (.nth 24 35 55), (.nth 24 35 59), (.nth 24 35 61), (.nth 24 36 40), (.nth 24 36 42), (.nth 24 36 55), (.nth 24 36 57), (.nth 24 36 60), (.nth 24 36 61), (.nth 24 36 62), (.nth 24 37 47), (.nth 24 37 55), (.nth 24 37 59), (.nth 24 37 60), (.nth 24 37 61), (.nth 24 37 62), (.nth 24 38 40), (.nth 24 38 55), (.nth 24 38 60), (.nth 24 38 61), (.nth 24 39 61)]) else (if page < 41 then [(.nth 24 40 47), (.up 57 [49, 41, 25]), (.nth 24 40 51), (.nth 24 40 55), (.nth 24 40 59), (.nth 24 40 60), (.nth 24 40 61), (.nth 24 41 47), (.nth 24 41 55), (.nth 24 41 59), (.nth 24 41 61), (.nth 24 42 60), (.nth 24 43 55), (.nth 24 46 61), (.nth 24 47 55), (.nth 24 47 57), (.nth 24 47 59), (.nth 24 47 61), (.nth 24 47 62), (.up 57 [58, 49, 25]), (.up 57 [59, 49, 25]), (.up 57 [61, 49, 25]), (.nth 24 51 61), (.nth 24 54 59), (.nth 24 54 61), (.nth 24 55 58), (.nth 24 55 59), (.nth 24 55 60), (.nth 24 55 61), (.nth 24 55 62), (.nth 24 57 62), (.nth 24 59 60), (.nth 24 59 61), (.nth 24 61 62), (.up 89 [90, 91, 25]), (.up 89 [90, 93, 25]), (.up 89 [90, 121, 25]), (.up 89 [91, 93, 25]), (.up 89 [91, 121, 25]), (.up 89 [93, 121, 25]), (.pair 25 0 26 0), (.pair 25 0 31 0), (.pair 25 0 32 0), (.pair 25 0 35 0), (.pair 25 0 37 0), (.pair 25 0 38 0), (.low 58 [57, 60, 50, 42, 26, 122]), (.low 58 [57, 62, 50, 42, 26, 122]), (.low 58 [60, 62, 50, 42, 26, 122]), (.low 58 [57, 60, 62, 42, 26, 122]), (.pair 25 0 41 0), (.pair 25 0 42 0), (.pair 25 0 47 0), (.low 58 [57, 60, 62, 50, 26, 122]), (.pair 25 0 55 0), (.pair 25 0 59 0), (.pair 25 0 61 0), (.pair 25 0 62 0), (.pair 4 1 25 0), (.pair 8 1 25 0), (.low 90 [89, 92, 94, 82, 74, 26]), (.low 90 [89, 92, 82, 74, 122, 26]), (.low 90 [89, 94, 82, 74, 122, 26]), (.low 90 [92, 94, 82, 74, 122, 26])] else [(.low 90 [89, 92, 94, 74, 122, 26]), (.pair 16 1 25 0), (.low 90 [89, 92, 94, 82, 122, 26]), (.pair 25 0 32 1), (.hole 25), (.dbl 25 0), (.up 28 [27, 26, 32]), (.up 28 [27, 26, 60]), (.up 28 [27, 26, 92]), (.nth 25 26 31), (.nth 25 26 35), (.nth 25 26 37), (.nth 25 26 40), (.nth 25 26 41), (.nth 25 26 47), (.nth 25 26 55), (.nth 25 26 59), (.nth 25 26 61), (.up 26 [28, 30, 58]), (.up 26 [28, 30, 90]), (.up 28 [26, 32, 60]), (.up 28 [26, 32, 92]), (.cycle [26, 28, 58, 60]), (.up 26 [28, 58, 90]), (.up 28 [26, 60, 92]), (.up 26 [30, 58, 90]), (.nth 25 30 47), (.nth 25 30 55), (.nth 25 30 59), (.nth 25 31 34), (.nth 25 31 35), (.nth 25 31 36), (.nth 25 31 37), (.nth 25 31 38), (.nth 25 31 40), (.nth 25 31 41), (.nth 25 31 42), (.nth 25 31 45), (.nth 25 31 46), (.nth 25 31 47), (.nth 25 31 51), (.nth 25 31 54), (.nth 25 31 55), (.nth 25 31 58), (.nth 25 31 59), (.nth 25 31 60), (.nth 25 31 61), (.nth 25 31 62), (.nth 25 33 47), (.nth 25 33 55), (.nth 25 33 59), (.nth 25 33 61), (.nth 25 34 55), (.nth 25 34 59), (.nth 25 34 61), (.nth 25 35 36), (.nth 25 35 37), (.nth 25 35 41), (.nth 25 35 47), (.nth 25 35 55), (.nth 25 35 58), (.nth 25 35 59), (.nth 25 35 61), (.nth 25 35 62)])))) else (if page < 49 then (if page < 45 then (if page < 43 then [(.nth 25 36 40), (.nth 25 36 41), (.nth 25 36 47), (.nth 25 36 55), (.nth 25 36 59), (.nth 25 36 60), (.nth 25 36 61), (.nth 25 36 62), (.nth 25 37 38), (.nth 25 37 41), (.nth 25 37 47), (.nth 25 37 55), (.nth 25 37 59), (.nth 25 37 60), (.nth 25 37 61), (.nth 25 38 55), (.nth 25 38 60), (.nth 25 38 61), (.nth 25 40 55), (.nth 25 40 59), (.nth 25 40 60), (.nth 25 40 61), (.nth 25 41 47), (.up 58 [50, 42, 26]), (.nth 25 41 55), (.up 58 [57, 42, 26]), (.up 58 [60, 42, 26]), (.up 58 [62, 42, 26]), (.up 58 [42, 26, 122]), (.nth 25 41 59), (.nth 25 41 61), (.nth 25 41 62), (.nth 25 41 63), (.nth 25 42 60), (.nth 25 43 61), (.nth 25 45 55), (.nth 25 45 59), (.nth 25 45 62), (.nth 25 46 55), (.nth 25 46 59), (.nth 25 46 61), (.nth 25 47 51), (.nth 25 47 55), (.nth 25 47 57), (.nth 25 47 59), (.nth 25 47 61), (.up 58 [60, 50, 26]), (.up 58 [62, 50, 26]), (.nth 25 51 61), (.nth 25 55 58), (.nth 25 55 59), (.nth 25 55 60), (.nth 25 55 61), (.nth 25 55 62), (.up 58 [57, 60, 26]), (.up 58 [57, 62, 26]), (.up 58 [57, 26, 122]), (.up 58 [60, 62, 26]), (.up 58 [60, 26, 122]), (.up 58 [62, 26, 122]), (.cycle [26, 58, 90, 122]), (.nth 25 58 61), (.nth 25 59 60), (.nth 25 59 61)] else (if page < 44 then [(.nth 25 61 62), (.up 90 [82, 74, 26]), (.up 90 [89, 74, 26]), (.up 90 [92, 74, 26]), (.up 90 [94, 74, 26]), (.up 90 [74, 122, 26]), (.up 90 [89, 82, 26]), (.up 90 [92, 82, 26]), (.up 90 [82, 122, 26]), (.up 90 [89, 92, 26]), (.up 90 [89, 94, 26]), (.up 90 [89, 122, 26]), (.up 90 [92, 94, 26]), (.up 90 [92, 122, 26]), (.up 90 [94, 122, 26]), (.pair 26 0 31 0), (.pair 26 0 32 0), (.pair 26 0 35 0), (.pair 26 0 37 0), (.pair 26 0 38 0), (.pair 26 0 41 0), (.low 59 [60, 57, 63, 51, 43, 27]), (.low 59 [60, 57, 51, 43, 27, 123]), (.low 59 [57, 63, 51, 43, 27, 123]), (.pair 26 0 42 0), (.pair 26 0 47 0), (.low 59 [60, 57, 63, 51, 27, 123]), (.pair 26 0 55 0), (.pair 26 0 59 0), (.pair 26 0 61 0), (.pair 26 0 62 0), (.pair 4 1 26 0), (.pair 8 1 26 0), (.low 91 [92, 89, 95, 83, 75, 27]), (.low 91 [92, 89, 83, 75, 123, 27]), (.low 91 [89, 95, 83, 75, 123, 27]), (.low 91 [92, 95, 83, 75, 123, 27]), (.low 91 [92, 89, 95, 75, 123, 27]), (.pair 16 1 26 0), (.low 91 [92, 89, 95, 83, 123, 27]), (.pair 26 0 32 1), (.hole 26), (.dbl 26 0), (.cycle [27, 28, 31, 32]), (.up 27 [28, 31, 59]), (.up 27 [28, 31, 91]), (.up 28 [27, 32, 60]), (.up 28 [27, 32, 92]), (.cycle [27, 28, 59, 60]), (.up 27 [28, 59, 91]), (.up 28 [27, 60, 92]), (.up 31 [32, 29, 27]), (.up 31 [29, 27, 63]), (.up 31 [29, 27, 95]), (.up 31 [32, 27, 63]), (.up 31 [32, 27, 95]), (.cycle [27, 31, 59, 63]), (.up 27 [31, 59, 91]), (.up 31 [27, 63, 95]), (.cycle [27, 31, 91, 95]), (.nth 26 31 37), (.nth 26 31 47), (.nth 26 31 51), (.nth 26 31 55)] else [(.nth 26 31 59), (.nth 26 31 60), (.nth 26 31 61), (.nth 26 31 62), (.nth 26 35 55), (.nth 26 35 59), (.nth 26 35 62), (.nth 26 36 60), (.nth 26 37 55), (.nth 26 37 60), (.nth 26 37 61), (.nth 26 39 62), (.nth 26 40 60), (.nth 26 40 61), (.nth 26 41 55), (.up 59 [51, 43, 27]), (.up 59 [57, 43, 27]), (.up 59 [60, 43, 27]), (.up 59 [63, 43, 27]), (.up 59 [43, 27, 123]), (.nth 26 47 51), (.nth 26 47 55), (.nth 26 47 59), (.up 59 [60, 51, 27]), (.up 59 [63, 51, 27]), (.up 59 [51, 27, 123]), (.nth 26 55 59), (.nth 26 55 61), (.up 59 [60, 57, 27]), (.up 59 [57, 63, 27]), (.up 59 [57, 27, 123]), (.up 59 [60, 63, 27]), (.up 59 [60, 27, 123]), (.up 59 [63, 27, 123]), (.cycle [27, 59, 91, 123]), (.nth 26 59 61), (.up 91 [83, 75, 27]), (.up 91 [89, 75, 27]), (.up 91 [92, 75, 27]), (.up 91 [95, 75, 27]), (.up 91 [75, 123, 27]), (.up 91 [89, 83, 27]), (.up 91 [92, 83, 27]), (.up 91 [95, 83, 27]), (.up 91 [83, 123, 27]), (.up 91 [92, 89, 27]), (.up 91 [89, 95, 27]), (.up 91 [89, 123, 27]), (.up 91 [92, 95, 27]), (.up 91 [92, 123, 27]), (.up 91 [95, 123, 27]), (.low 60 [59, 58, 64, 52, 44, 28]), (.low 60 [59, 58, 52, 44, 28, 124]), (.low 60 [58, 64, 52, 44, 28, 124]), (.low 60 [59, 64, 52, 44, 28, 124]), (.low 60 [59, 58, 64, 44, 28, 124]), (.low 60 [59, 58, 64, 52, 28, 124]), (.low 92 [91, 90, 96, 84, 76, 28]), (.low 92 [91, 90, 84, 76, 124, 28]), (.low 92 [90, 96, 84, 76, 124, 28]), (.low 92 [91, 96, 84, 76, 124, 28]), (.low 92 [91, 90, 96, 76, 124, 28]), (.low 92 [91, 90, 96, 84, 124, 28]), (.hole 27)])) else (if page < 47 then (if page < 46 then [(.dbl 27 0), (.up 32 [31, 30, 28]), (.up 32 [30, 28, 96]), (.up 32 [31, 28, 64]), (.up 32 [31, 28, 96]), (.nth 27 31 55), (.cycle [28, 32, 60, 64]), (.up 28 [32, 60, 92]), (.up 32 [28, 64, 96]), (.cycle [28, 32, 92, 96]), (.nth 27 35 37), (.nth 27 35 41), (.nth 27 35 47), (.nth 27 35 55), (.nth 27 36 55), (.nth 27 37 47), (.nth 27 37 55), (.nth 27 37 61), (.nth 27 41 62), (.up 60 [52, 44, 28]), (.up 60 [58, 44, 28]), (.up 60 [59, 44, 28]), (.up 60 [64, 44, 28]), (.up 60 [44, 28, 124]), (.nth 27 47 55), (.up 60 [58, 52, 28]), (.up 60 [59, 52, 28]), (.up 60 [64, 52, 28]), (.up 60 [52, 28, 124]), (.nth 27 55 61), (.up 60 [59, 58, 28]), (.up 60 [58, 64, 28]), (.up 60 [58, 28, 124]), (.up 60 [59, 64, 28]), (.up 60 [59, 28, 124]), (.up 60 [64, 28, 124]), (.cycle [28, 60, 92, 124]), (.up 92 [84, 76, 28]), (.up 92 [90, 76, 28]), (.up 92 [91, 76, 28]), (.up 92 [96, 76, 28]), (.up 92 [76, 124, 28]), (.up 92 [90, 84, 28]), (.up 92 [91, 84, 28]), (.up 92 [96, 84, 28]), (.up 92 [84, 124, 28]), (.up 92 [91, 90, 28]), (.up 92 [90, 96, 28]), (.up 92 [90, 124, 28]), (.up 92 [91, 96, 28]), (.up 92 [91, 124, 28]), (.up 92 [96, 124, 28]), (.low 61 [62, 63, 57, 53, 45, 29]), (.low 61 [62, 57, 53, 45, 29, 125]), (.low 61 [63, 57, 53, 45, 29, 125]), (.low 61 [62, 63, 53, 45, 29, 125]), (.low 61 [62, 63, 57, 45, 29, 125]), (.low 61 [62, 63, 57, 53, 29, 125]), (.low 93 [94, 95, 89, 85, 125, 29]), (.hole 28), (.up 31 [32, 29, 63]), (.up 31 [32, 29, 95]), (.up 31 [29, 63, 95]), (.up 61 [62, 53, 29])] else [(.up 61 [63, 53, 29]), (.up 61 [53, 29, 125]), (.up 61 [62, 57, 29]), (.up 61 [63, 57, 29]), (.up 61 [57, 29, 125]), (.up 61 [62, 63, 29]), (.up 61 [62, 29, 125]), (.up 61 [63, 29, 125]), (.low 62 [61, 64, 58, 54, 46, 30]), (.low 62 [61, 58, 54, 46, 30, 126]), (.low 62 [64, 58, 54, 46, 30, 126]), (.low 62 [61, 64, 54, 46, 30, 126]), (.low 62 [61, 64, 58, 46, 30, 126]), (.low 62 [61, 64, 58, 54, 30, 126]), (.low 94 [93, 96, 90, 78, 126, 30]), (.hole 29), (.up 32 [31, 30, 64]), (.up 32 [31, 30, 96]), (.up 32 [30, 64, 96]), (.up 62 [58, 46, 30]), (.up 62 [61, 46, 30]), (.up 62 [64, 46, 30]), (.up 62 [46, 30, 126]), (.up 62 [61, 58, 30]), (.up 62 [64, 58, 30]), (.up 62 [58, 30, 126]), (.up 62 [61, 64, 30]), (.up 62 [61, 30, 126]), (.up 62 [64, 30, 126]), (.low 63 [64, 61, 59, 55, 47, 31]), (.low 63 [61, 59, 55, 47, 31, 127]), (.low 63 [64, 59, 55, 47, 31, 127]), (.low 63 [64, 61, 55, 47, 31, 127]), (.low 63 [64, 61, 59, 47, 31, 127]), (.low 63 [64, 61, 59, 55, 31, 127]), (.low 95 [96, 93, 91, 87, 79, 31]), (.low 95 [93, 91, 87, 79, 127, 31]), (.low 95 [96, 91, 87, 79, 127, 31]), (.low 95 [96, 93, 87, 79, 127, 31]), (.low 95 [96, 93, 91, 79, 127, 31]), (.low 95 [96, 93, 91, 87, 127, 31]), (.hole 30), (.dbl 30 0), (.cycle [31, 32, 63, 64]), (.up 31 [32, 63, 95]), (.up 32 [31, 64, 96]), (.cycle [31, 32, 95, 96]), (.nth 30 35 40), (.nth 30 35 41), (.nth 30 35 47), (.nth 30 35 55), (.nth 30 35 59), (.nth 30 36 55), (.nth 30 37 55), (.nth 30 37 59), (.nth 30 37 60), (.nth 30 37 61), (.nth 30 38 61), (.nth 30 40 55), (.nth 30 41 47), (.nth 30 41 61), (.nth 30 42 47), (.up 63 [55, 47, 31]), (.up 63 [59, 47, 31])]) else (if page < 48 then [(.up 63 [61, 47, 31]), (.up 63 [64, 47, 31]), (.up 63 [47, 31, 127]), (.nth 30 47 55), (.nth 30 47 59), (.nth 30 47 61), (.up 63 [59, 55, 31]), (.up 63 [61, 55, 31]), (.up 63 [64, 55, 31]), (.up 63 [55, 31, 127]), (.nth 30 55 58), (.nth 30 55 59), (.nth 30 55 61), (.up 63 [61, 59, 31]), (.up 63 [64, 59, 31]), (.up 63 [59, 31, 127]), (.nth 30 59 61), (.nth 30 60 61), (.up 63 [64, 61, 31]), (.up 63 [61, 31, 127]), (.up 63 [64, 31, 127]), (.cycle [31, 63, 95, 127]), (.up 95 [87, 79, 31]), (.up 95 [91, 79, 31]), (.up 95 [96, 79, 31]), (.up 95 [79, 127, 31]), (.up 95 [91, 87, 31]), (.up 95 [93, 87, 31]), (.up 95 [96, 87, 31]), (.up 95 [87, 127, 31]), (.up 95 [93, 91, 31]), (.up 95 [96, 91, 31]), (.up 95 [91, 127, 31]), (.up 95 [96, 93, 31]), (.up 95 [93, 127, 31]), (.up 95 [96, 127, 31]), (.pair 31 0 32 0), (.pair 31 0 35 0), (.pair 31 0 37 0), (.pair 31 0 38 0), (.pair 31 0 41 0), (.pair 31 0 42 0), (.low 64 [62, 60, 56, 48, 32, 128]), (.low 64 [63, 60, 56, 48, 32, 128]), (.low 64 [63, 62, 56, 48, 32, 128]), (.low 64 [63, 62, 60, 48, 32, 128]), (.pair 31 0 47 0), (.low 64 [63, 62, 60, 56, 32, 128]), (.pair 31 0 55 0), (.pair 31 0 59 0), (.pair 31 0 61 0), (.pair 31 0 62 0), (.pair 4 1 31 0), (.pair 8 1 31 0), (.low 96 [95, 94, 92, 88, 80, 32]), (.low 96 [94, 92, 88, 80, 128, 32]), (.low 96 [95, 92, 88, 80, 128, 32]), (.low 96 [95, 94, 88, 80, 128, 32]), (.low 96 [95, 94, 92, 80, 128, 32]), (.pair 16 1 31 0), (.low 96 [95, 94, 92, 88, 128, 32]), (.pair 31 0 32 1), (.hole 31), (.dbl 31 0)] else [(.nth 31 33 47), (.nth 31 33 55), (.nth 31 33 59), (.nth 31 33 61), (.nth 31 34 37), (.nth 31 34 47), (.nth 31 34 55), (.nth 31 34 59), (.nth 31 34 61), (.nth 31 34 62), (.nth 31 35 36), (.nth 31 35 37), (.nth 31 35 38), (.nth 31 35 40), (.nth 31 35 41), (.nth 31 35 42), (.nth 31 35 45), (.nth 31 35 46), (.nth 31 35 47), (.nth 31 35 54), (.nth 31 35 55), (.nth 31 35 57), (.nth 31 35 58), (.nth 31 35 59), (.nth 31 35 61), (.nth 31 35 62), (.nth 31 36 40), (.nth 31 36 41), (.nth 31 36 45), (.nth 31 36 47), (.nth 31 36 55), (.nth 31 36 58), (.nth 31 36 59), (.nth 31 36 60), (.nth 31 36 61), (.nth 31 36 62), (.nth 31 37 38), (.nth 31 37 40), (.nth 31 37 41), (.nth 31 37 46), (.nth 31 37 47), (.nth 31 37 51), (.nth 31 37 54), (.nth 31 37 55), (.nth 31 37 57), (.nth 31 37 58), (.nth 31 37 59), (.nth 31 37 60), (.nth 31 37 61), (.nth 31 37 62), (.nth 31 38 41), (.nth 31 38 47), (.nth 31 38 55), (.nth 31 38 59), (.nth 31 38 61), (.nth 31 38 62), (.nth 31 39 54), (.nth 31 39 59), (.nth 31 39 61), (.nth 31 39 62), (.nth 31 40 46), (.nth 31 40 47), (.nth 31 40 55), (.nth 31 40 59)]))) else (if page < 52 then (if page < 50 then [(.nth 31 40 61), (.nth 31 40 62), (.nth 31 41 42), (.nth 31 41 46), (.nth 31 41 47), (.nth 31 41 51), (.nth 31 41 55), (.nth 31 41 58), (.nth 31 41 59), (.nth 31 41 60), (.nth 31 41 61), (.nth 31 41 62), (.nth 31 42 47), (.nth 31 42 55), (.nth 31 42 59), (.nth 31 42 60), (.nth 31 42 61), (.nth 31 43 55), (.nth 31 43 61), (.nth 31 43 62), (.nth 31 45 55), (.nth 31 45 59), (.nth 31 45 62), (.nth 31 46 47), (.nth 31 46 55), (.nth 31 46 59), (.nth 31 46 61), (.nth 31 47 51), (.nth 31 47 54), (.up 64 [56, 48, 32]), (.nth 31 47 55), (.nth 31 47 57), (.nth 31 47 58), (.up 64 [60, 48, 32]), (.nth 31 47 59), (.nth 31 47 60), (.up 64 [62, 48, 32]), (.nth 31 47 61), (.up 64 [63, 48, 32]), (.nth 31 47 62), (.up 64 [48, 32, 128]), (.nth 31 51 61), (.nth 31 51 62), (.nth 31 54 59), (.nth 31 54 60), (.nth 31 54 61), (.nth 31 55 57), (.nth 31 55 58), (.up 64 [60, 56, 32]), (.nth 31 55 59), (.nth 31 55 60), (.up 64 [62, 56, 32]), (.nth 31 55 61), (.up 64 [63, 56, 32]), (.nth 31 55 62), (.up 64 [56, 32, 128]), (.nth 31 57 62), (.nth 31 58 61), (.nth 31 59 60), (.up 64 [62, 60, 32]), (.nth 31 59 61), (.up 64 [63, 60, 32]), (.nth 31 59 62), (.up 64 [60, 32, 128])] else (if page < 51 then [(.up 64 [63, 62, 32]), (.nth 31 61 62), (.up 64 [62, 32, 128]), (.up 64 [63, 32, 128]), (.cycle [32, 64, 96, 128]), (.up 96 [88, 80, 32]), (.up 96 [92, 80, 32]), (.up 96 [94, 80, 32]), (.up 96 [95, 80, 32]), (.up 96 [80, 128, 32]), (.up 96 [92, 88, 32]), (.up 96 [95, 88, 32]), (.up 96 [88, 128, 32]), (.up 96 [94, 92, 32]), (.up 96 [95, 92, 32]), (.up 96 [92, 128, 32]), (.up 96 [95, 94, 32]), (.up 96 [94, 128, 32]), (.up 96 [95, 128, 32]), (.low 34 [33, 36, 38, 42, 50, 98]), (.low 35 [36, 33, 39, 43, 51, 99]), (.hole 32), (.pair 32 0 35 0), (.pair 32 0 37 0), (.pair 32 0 38 0), (.pair 32 0 41 0), (.pair 32 0 42 0), (.pair 32 0 47 0), (.up 49 [50, 33, 113]), (.up 49 [51, 33, 113]), (.up 49 [53, 33, 113]), (.up 49 [57, 33, 113]), (.pair 32 0 55 0), (.pair 32 0 59 0), (.pair 32 0 61 0), (.pair 32 0 62 0), (.pair 4 1 32 0), (.pair 8 1 32 0), (.pair 16 1 32 0), (.low 36 [35, 34, 40, 44, 52, 100]), (.low 38 [37, 40, 34, 46, 54, 102]), (.low 42 [41, 44, 46, 34, 58, 106]), (.low 98 [97, 100, 102, 106, 66, 34]), (.low 98 [97, 100, 102, 114, 66, 34]), (.low 98 [97, 100, 106, 114, 66, 34]), (.low 98 [97, 102, 106, 114, 66, 34]), (.low 98 [97, 100, 102, 106, 114, 34]), (.hole 33), (.dbl 33 0), (.up 36 [35, 34, 40]), (.up 36 [35, 34, 44]), (.up 36 [35, 34, 52]), (.up 36 [35, 34, 100]), (.cycle [34, 36, 38, 40]), (.up 34 [36, 38, 42]), (.up 34 [36, 38, 50]), (.up 34 [36, 38, 98]), (.up 36 [34, 40, 44]), (.up 36 [34, 40, 52]), (.up 36 [34, 40, 100]), (.cycle [34, 36, 42, 44]), (.up 34 [36, 42, 50]), (.up 34 [36, 42, 98]), (.up 36 [34, 44, 52])] else [(.up 36 [34, 44, 100]), (.up 34 [36, 50, 98]), (.up 36 [34, 52, 100]), (.cycle [34, 36, 98, 100]), (.up 38 [37, 40, 34]), (.up 38 [37, 34, 46]), (.up 38 [37, 34, 54]), (.up 38 [37, 34, 102]), (.nth 33 37 38), (.up 38 [40, 34, 46]), (.up 38 [40, 34, 54]), (.up 38 [40, 34, 102]), (.cycle [34, 38, 42, 46]), (.up 34 [38, 42, 50]), (.up 34 [38, 42, 98]), (.up 38 [34, 46, 54]), (.up 38 [34, 46, 102]), (.nth 33 37 47), (.up 34 [38, 50, 98]), (.up 38 [34, 54, 102]), (.cycle [34, 38, 98, 102]), (.up 42 [41, 44, 34]), (.up 42 [41, 46, 34]), (.up 42 [41, 34, 58]), (.up 42 [41, 34, 106]), (.up 42 [44, 46, 34]), (.up 42 [44, 34, 58]), (.up 42 [44, 34, 106]), (.up 42 [46, 34, 58]), (.up 42 [46, 34, 106]), (.nth 33 41 47), (.up 34 [42, 50, 98]), (.up 42 [34, 58, 106]), (.cycle [34, 42, 98, 106]), (.nth 33 42 55), (.nth 33 46 61), (.nth 33 47 55), (.nth 33 47 59), (.nth 33 47 61), (.up 50 [49, 52, 34]), (.up 50 [49, 58, 34]), (.nth 33 55 59), (.nth 33 55 61), (.nth 33 55 62), (.nth 33 59 61), (.nth 33 59 62), (.up 98 [100, 66, 34]), (.up 98 [102, 66, 34]), (.up 98 [106, 66, 34]), (.up 98 [114, 66, 34]), (.up 98 [100, 102, 34]), (.up 98 [100, 106, 34]), (.up 98 [100, 114, 34]), (.up 98 [102, 106, 34]), (.up 98 [102, 114, 34]), (.up 98 [106, 114, 34]), (.low 39 [40, 37, 35, 47, 55, 103]), (.low 43 [44, 41, 47, 35, 59, 107]), (.low 99 [100, 97, 103, 107, 67, 35]), (.low 99 [100, 97, 103, 115, 67, 35]), (.low 99 [100, 97, 107, 115, 67, 35]), (.low 99 [97, 103, 107, 115, 67, 35]), (.low 99 [100, 97, 103, 107, 115, 35]), (.hole 34)])) else (if page < 54 then (if page < 53 then [(.dbl 34 0), (.cycle [35, 36, 39, 40]), (.up 35 [36, 39, 43]), (.up 35 [36, 39, 51]), (.up 35 [36, 39, 99]), (.up 36 [35, 40, 44]), (.up 36 [35, 40, 52]), (.up 36 [35, 40, 100]), (.cycle [35, 36, 43, 44]), (.up 35 [36, 43, 51]), (.up 35 [36, 43, 99]), (.up 36 [35, 44, 52]), (.up 36 [35, 44, 100]), (.up 35 [36, 51, 99]), (.up 36 [35, 52, 100]), (.cycle [35, 36, 99, 100]), (.up 39 [40, 37, 35]), (.up 39 [37, 35, 47]), (.up 39 [37, 35, 55]), (.up 39 [37, 35, 103]), (.nth 34 36 55), (.nth 34 37 47), (.nth 34 37 55), (.nth 34 37 59), (.nth 34 37 60), (.nth 34 37 61), (.up 39 [40, 35, 55]), (.cycle [35, 39, 43, 47]), (.up 35 [39, 43, 51]), (.up 35 [39, 43, 99]), (.up 39 [35, 47, 55]), (.up 39 [35, 47, 103]), (.up 35 [39, 51, 99]), (.up 39 [35, 55, 103]), (.cycle [35, 39, 99, 103]), (.up 43 [44, 41, 35]), (.up 43 [41, 47, 35]), (.up 43 [41, 35, 59]), (.up 43 [41, 35, 107]), (.nth 34 41 61), (.up 43 [44, 47, 35]), (.up 43 [44, 35, 59]), (.up 43 [44, 35, 107]), (.up 43 [47, 35, 59]), (.up 43 [47, 35, 107]), (.up 43 [35, 59, 107]), (.cycle [35, 43, 99, 107]), (.nth 34 45 55), (.nth 34 47 55), (.nth 34 47 59), (.nth 34 47 61), (.up 51 [52, 49, 35]), (.up 51 [49, 55, 35]), (.up 51 [49, 59, 35]), (.nth 34 55 59), (.nth 34 55 60), (.nth 34 55 61), (.nth 34 55 62), (.nth 34 59 61), (.up 99 [100, 67, 35]), (.up 99 [103, 67, 35]), (.up 99 [107, 67, 35]), (.up 99 [115, 67, 35]), (.up 99 [100, 103, 35])] else [(.up 99 [100, 107, 35]), (.up 99 [100, 115, 35]), (.up 99 [103, 107, 35]), (.up 99 [103, 115, 35]), (.up 99 [107, 115, 35]), (.low 40 [39, 38, 36, 48, 56, 104]), (.pair 35 0 37 0), (.pair 35 0 38 0), (.low 44 [43, 42, 48, 36, 60, 108]), (.pair 35 0 41 0), (.pair 35 0 42 0), (.pair 35 0 47 0), (.low 52 [51, 50, 56, 60, 36, 116]), (.pair 35 0 55 0), (.pair 35 0 59 0), (.pair 35 0 61 0), (.pair 35 0 62 0), (.low 100 [99, 98, 104, 108, 68, 36]), (.low 100 [99, 98, 104, 116, 68, 36]), (.low 100 [99, 98, 108, 116, 68, 36]), (.low 100 [98, 104, 108, 116, 68, 36]), (.low 100 [99, 104, 108, 116, 68, 36]), (.pair 4 1 35 0), (.pair 8 1 35 0), (.pair 16 1 35 0), (.pair 32 1 35 0), (.low 100 [99, 98, 104, 108, 116, 36]), (.hole 35), (.dbl 35 0), (.nth 35 36 41), (.nth 35 36 42), (.nth 35 36 45), (.nth 35 36 47), (.nth 35 36 55), (.nth 35 36 59), (.nth 35 36 60), (.nth 35 36 61), (.up 40 [39, 38, 36]), (.nth 35 37 38), (.up 40 [38, 36, 48]), (.up 40 [38, 36, 56]), (.up 40 [38, 36, 104]), (.nth 35 37 40), (.nth 35 37 41), (.nth 35 37 46), (.nth 35 37 47), (.nth 35 37 54), (.nth 35 37 55), (.nth 35 37 57), (.nth 35 37 58), (.nth 35 37 59), (.nth 35 37 60), (.nth 35 37 61), (.nth 35 37 62), (.nth 35 37 63), (.up 40 [39, 36, 48]), (.up 40 [39, 36, 56]), (.up 40 [39, 36, 104]), (.nth 35 38 40), (.nth 35 38 41), (.nth 35 38 47), (.nth 35 38 55), (.nth 35 38 59), (.nth 35 38 61)]) else (if page < 55 then [(.cycle [36, 40, 44, 48]), (.up 36 [40, 44, 52]), (.up 36 [40, 44, 100]), (.up 40 [36, 48, 56]), (.up 40 [36, 48, 104]), (.cycle [36, 40, 52, 56]), (.up 36 [40, 52, 100]), (.up 40 [36, 56, 104]), (.cycle [36, 40, 100, 104]), (.nth 35 40 47), (.nth 35 40 55), (.nth 35 40 61), (.up 44 [43, 42, 36]), (.up 44 [42, 48, 36]), (.up 44 [42, 36, 60]), (.up 44 [42, 36, 108]), (.nth 35 41 46), (.nth 35 41 47), (.nth 35 41 54), (.nth 35 41 55), (.nth 35 41 58), (.nth 35 41 59), (.nth 35 41 61), (.nth 35 41 63), (.up 44 [43, 48, 36]), (.up 44 [43, 36, 60]), (.up 44 [43, 36, 108]), (.nth 35 42 47), (.nth 35 42 54), (.nth 35 42 55), (.nth 35 42 61), (.up 44 [48, 36, 60]), (.up 44 [48, 36, 108]), (.cycle [36, 44, 52, 60]), (.up 36 [44, 52, 100]), (.up 44 [36, 60, 108]), (.cycle [36, 44, 100, 108]), (.nth 35 45 55), (.nth 35 45 59), (.nth 35 45 62), (.nth 35 46 55), (.nth 35 46 59), (.nth 35 46 61), (.nth 35 47 54), (.nth 35 47 55), (.nth 35 47 57), (.nth 35 47 58), (.nth 35 47 59), (.nth 35 47 60), (.nth 35 47 61), (.nth 35 47 62), (.up 52 [50, 56, 36]), (.up 52 [50, 60, 36]), (.up 52 [51, 56, 36]), (.up 52 [51, 60, 36]), (.up 52 [56, 60, 36]), (.up 52 [56, 36, 116]), (.up 52 [60, 36, 116]), (.nth 35 51 62), (.cycle [36, 52, 100, 116]), (.nth 35 54 59), (.nth 35 54 61), (.nth 35 55 57), (.nth 35 55 58)] else [(.nth 35 55 59), (.nth 35 55 60), (.nth 35 55 61), (.nth 35 55 62), (.nth 35 57 62), (.nth 35 58 61), (.nth 35 59 60), (.nth 35 59 61), (.nth 35 59 62), (.nth 35 61 62), (.up 100 [98, 68, 36]), (.up 100 [99, 68, 36]), (.up 100 [104, 68, 36]), (.up 100 [108, 68, 36]), (.up 100 [116, 68, 36]), (.up 100 [99, 98, 36]), (.up 100 [98, 104, 36]), (.up 100 [98, 108, 36]), (.up 100 [98, 116, 36]), (.up 100 [99, 104, 36]), (.up 100 [99, 108, 36]), (.up 100 [99, 116, 36]), (.up 100 [104, 108, 36]), (.up 100 [104, 116, 36]), (.up 100 [108, 116, 36]), (.low 45 [46, 47, 41, 37, 61, 109]), (.low 101 [102, 103, 97, 109, 69, 37]), (.low 101 [102, 103, 97, 117, 69, 37]), (.low 101 [102, 97, 109, 117, 69, 37]), (.low 101 [103, 97, 109, 117, 69, 37]), (.hole 36), (.dbl 36 0), (.cycle [37, 38, 39, 40]), (.up 37 [38, 39, 45]), (.up 37 [38, 39, 53]), (.up 37 [38, 39, 101]), (.up 38 [37, 40, 46]), (.up 38 [37, 40, 54]), (.up 38 [37, 40, 102]), (.up 37 [38, 45, 53]), (.up 37 [38, 45, 101]), (.up 38 [37, 46, 54]), (.up 38 [37, 46, 102]), (.up 37 [38, 53, 101]), (.cycle [37, 38, 101, 102]), (.up 39 [40, 37, 47]), (.up 39 [40, 37, 103]), (.cycle [37, 39, 45, 47]), (.up 37 [39, 45, 53]), (.up 37 [39, 45, 101]), (.up 39 [37, 47, 55]), (.up 39 [37, 47, 103]), (.up 37 [39, 53, 101]), (.up 39 [37, 55, 103]), (.cycle [37, 39, 101, 103]), (.nth 36 40 47), (.nth 36 40 59), (.nth 36 40 60), (.nth 36 40 61), (.nth 36 41 47), (.nth 36 41 55), (.nth 36 42 55), (.nth 36 42 60), (.up 37 [45, 53, 101])])))))) else (if page < 84 then (if page < 70 then (if page < 63 then (if page < 59 then (if page < 57 then [(.nth 36 45 55), (.nth 36 46 55), (.nth 36 46 59), (.nth 36 46 61), (.nth 36 47 55), (.nth 36 47 59), (.nth 36 47 60), (.nth 36 47 61), (.up 53 [54, 49, 37]), (.up 53 [55, 49, 37]), (.up 53 [49, 61, 37]), (.nth 36 55 59), (.nth 36 55 60), (.nth 36 55 61), (.nth 36 58 61), (.nth 36 59 60), (.nth 36 59 61), (.nth 36 59 62), (.nth 36 61 62), (.up 101 [102, 103, 37]), (.up 101 [102, 109, 37]), (.up 101 [102, 117, 37]), (.up 101 [103, 109, 37]), (.up 101 [103, 117, 37]), (.up 101 [109, 117, 37]), (.pair 37 0 38 0), (.low 46 [45, 48, 42, 38, 62, 110]), (.pair 37 0 41 0), (.pair 37 0 42 0), (.pair 37 0 47 0), (.low 54 [53, 56, 50, 62, 38, 118]), (.pair 37 0 55 0), (.pair 37 0 59 0), (.pair 37 0 61 0), (.pair 37 0 62 0), (.pair 4 1 37 0), (.low 102 [101, 104, 98, 110, 70, 38]), (.low 102 [101, 104, 98, 118, 70, 38]), (.low 102 [101, 98, 110, 118, 70, 38]), (.low 102 [104, 98, 110, 118, 70, 38]), (.low 102 [101, 104, 110, 118, 70, 38]), (.pair 8 1 37 0), (.pair 16 1 37 0), (.pair 32 1 37 0), (.low 102 [101, 104, 98, 110, 118, 38]), (.hole 37), (.dbl 37 0), (.up 40 [39, 38, 48]), (.up 40 [39, 38, 56]), (.up 40 [39, 38, 104]), (.nth 37 38 43), (.nth 37 38 47), (.nth 37 38 55), (.nth 37 38 61), (.cycle [38, 40, 46, 48]), (.up 38 [40, 46, 54]), (.up 38 [40, 46, 102]), (.up 40 [38, 48, 56]), (.up 40 [38, 48, 104]), (.up 38 [40, 54, 102]), (.up 40 [38, 56, 104]), (.cycle [38, 40, 102, 104]), (.nth 37 40 47), (.nth 37 40 55)] else (if page < 58 then [(.nth 37 40 57), (.nth 37 40 59), (.nth 37 40 60), (.nth 37 40 61), (.up 46 [45, 42, 38]), (.up 46 [48, 42, 38]), (.up 46 [42, 38, 62]), (.up 46 [42, 38, 110]), (.nth 37 41 47), (.nth 37 41 55), (.nth 37 41 57), (.nth 37 41 59), (.nth 37 41 61), (.nth 37 41 63), (.nth 37 42 47), (.nth 37 42 62), (.nth 37 43 55), (.nth 37 43 61), (.nth 37 43 62), (.up 46 [45, 48, 38]), (.up 46 [45, 38, 62]), (.up 46 [45, 38, 110]), (.up 46 [48, 38, 62]), (.up 46 [48, 38, 110]), (.up 38 [46, 54, 102]), (.up 46 [38, 62, 110]), (.cycle [38, 46, 102, 110]), (.nth 37 46 54), (.nth 37 46 55), (.nth 37 46 59), (.nth 37 46 61), (.nth 37 47 51), (.nth 37 47 54), (.nth 37 47 55), (.nth 37 47 57), (.nth 37 47 58), (.nth 37 47 59), (.nth 37 47 60), (.nth 37 47 61), (.nth 37 47 62), (.nth 37 51 61), (.nth 37 51 62), (.nth 37 54 59), (.nth 37 55 57), (.nth 37 55 58), (.nth 37 55 59), (.nth 37 55 60), (.nth 37 55 61), (.nth 37 55 62), (.nth 37 58 61), (.nth 37 59 60), (.nth 37 59 61), (.nth 37 59 62), (.nth 37 61 62), (.up 102 [98, 70, 38]), (.up 102 [101, 70, 38]), (.up 102 [104, 70, 38]), (.up 102 [110, 70, 38]), (.up 102 [101, 98, 38]), (.up 102 [104, 98, 38]), (.up 102 [98, 110, 38]), (.up 102 [98, 118, 38]), (.up 102 [101, 104, 38]), (.up 102 [101, 110, 38])] else [(.up 102 [104, 110, 38]), (.up 102 [104, 118, 38]), (.up 102 [110, 118, 38]), (.pair 38 0 41 0), (.low 47 [48, 45, 43, 39, 63, 111]), (.pair 38 0 42 0), (.pair 38 0 47 0), (.low 55 [56, 53, 51, 63, 39, 119]), (.pair 38 0 55 0), (.pair 38 0 59 0), (.pair 38 0 61 0), (.pair 38 0 62 0), (.pair 4 1 38 0), (.low 103 [104, 101, 99, 111, 71, 39]), (.low 103 [104, 101, 99, 119, 71, 39]), (.low 103 [101, 99, 111, 119, 71, 39]), (.low 103 [104, 99, 111, 119, 71, 39]), (.low 103 [104, 101, 111, 119, 71, 39]), (.pair 8 1 38 0), (.pair 16 1 38 0), (.pair 32 1 38 0), (.low 103 [104, 101, 99, 111, 119, 39]), (.hole 38), (.dbl 38 0), (.cycle [39, 40, 47, 48]), (.up 39 [40, 47, 55]), (.up 39 [40, 47, 103]), (.up 40 [39, 48, 56]), (.up 40 [39, 48, 104]), (.cycle [39, 40, 55, 56]), (.up 39 [40, 55, 103]), (.up 40 [39, 56, 104]), (.nth 38 40 60), (.nth 38 41 55), (.up 47 [45, 43, 39]), (.up 47 [48, 43, 39]), (.up 47 [43, 39, 63]), (.up 47 [43, 39, 111]), (.nth 38 42 60), (.nth 38 42 61), (.up 47 [48, 45, 39]), (.up 47 [45, 39, 63]), (.up 47 [45, 39, 111]), (.nth 38 45 55), (.up 47 [48, 39, 63]), (.up 47 [48, 39, 111]), (.cycle [39, 47, 55, 63]), (.up 39 [47, 55, 103]), (.up 47 [39, 63, 111]), (.cycle [39, 47, 103, 111]), (.nth 38 47 51), (.nth 38 47 55), (.nth 38 47 59), (.nth 38 47 61), (.nth 38 47 62), (.up 55 [56, 51, 39]), (.up 55 [51, 63, 39]), (.up 55 [56, 53, 39]), (.up 55 [53, 63, 39]), (.up 55 [53, 39, 119]), (.up 55 [56, 63, 39]), (.up 55 [56, 39, 119]), (.up 55 [63, 39, 119]), (.cycle [39, 55, 103, 119])])) else (if page < 61 then (if page < 60 then [(.nth 38 55 59), (.nth 38 55 61), (.nth 38 55 62), (.nth 38 58 60), (.nth 38 61 62), (.up 103 [99, 71, 39]), (.up 103 [101, 71, 39]), (.up 103 [104, 71, 39]), (.up 103 [111, 71, 39]), (.up 103 [119, 71, 39]), (.up 103 [101, 99, 39]), (.up 103 [104, 99, 39]), (.up 103 [99, 111, 39]), (.up 103 [99, 119, 39]), (.up 103 [104, 101, 39]), (.up 103 [101, 111, 39]), (.up 103 [101, 119, 39]), (.up 103 [104, 111, 39]), (.up 103 [104, 119, 39]), (.up 103 [111, 119, 39]), (.low 48 [47, 46, 44, 40, 64, 112]), (.low 56 [55, 54, 52, 64, 40, 120]), (.low 104 [103, 102, 100, 112, 72, 40]), (.low 104 [103, 102, 100, 120, 72, 40]), (.low 104 [102, 100, 112, 120, 72, 40]), (.low 104 [103, 100, 112, 120, 72, 40]), (.low 104 [103, 102, 112, 120, 72, 40]), (.low 104 [103, 102, 100, 112, 120, 40]), (.hole 39), (.dbl 39 0), (.up 48 [46, 44, 40]), (.up 48 [47, 44, 40]), (.up 48 [44, 40, 64]), (.up 48 [44, 40, 112]), (.up 48 [47, 46, 40]), (.up 48 [46, 40, 64]), (.up 48 [46, 40, 112]), (.up 48 [47, 40, 64]), (.up 48 [47, 40, 112]), (.cycle [40, 48, 56, 64]), (.up 40 [48, 56, 104]), (.up 48 [40, 64, 112]), (.cycle [40, 48, 104, 112]), (.up 56 [54, 52, 40]), (.up 56 [55, 52, 40]), (.up 56 [52, 64, 40]), (.up 56 [52, 40, 120]), (.up 56 [55, 54, 40]), (.up 56 [54, 64, 40]), (.up 56 [54, 40, 120]), (.up 56 [55, 64, 40]), (.up 56 [55, 40, 120]), (.up 56 [64, 40, 120]), (.cycle [40, 56, 104, 120]), (.up 104 [100, 72, 40]), (.up 104 [102, 72, 40]), (.up 104 [103, 72, 40]), (.up 104 [112, 72, 40]), (.up 104 [120, 72, 40]), (.up 104 [102, 100, 40]), (.up 104 [103, 100, 40]), (.up 104 [100, 112, 40]), (.up 104 [100, 120, 40]), (.up 104 [103, 102, 40])] else [(.up 104 [102, 112, 40]), (.up 104 [102, 120, 40]), (.up 104 [103, 112, 40]), (.up 104 [103, 120, 40]), (.up 104 [112, 120, 40]), (.low 105 [106, 107, 109, 97, 73, 41]), (.low 105 [106, 107, 97, 121, 73, 41]), (.low 105 [106, 109, 97, 121, 73, 41]), (.low 105 [107, 109, 97, 121, 73, 41]), (.hole 40), (.dbl 40 0), (.cycle [41, 42, 43, 44]), (.up 41 [42, 43, 45]), (.up 41 [42, 43, 57]), (.up 41 [42, 43, 105]), (.up 42 [41, 44, 46]), (.up 42 [41, 44, 58]), (.up 41 [42, 45, 57]), (.up 41 [42, 45, 105]), (.up 42 [41, 46, 58]), (.up 41 [42, 57, 105]), (.up 42 [41, 58, 106]), (.cycle [41, 42, 105, 106]), (.up 43 [44, 41, 47]), (.up 43 [44, 41, 59]), (.up 41 [43, 45, 57]), (.up 41 [43, 45, 105]), (.up 43 [41, 47, 59]), (.up 43 [41, 47, 107]), (.nth 40 42 55), (.up 41 [43, 57, 105]), (.up 43 [41, 59, 107]), (.cycle [41, 43, 105, 107]), (.up 41 [45, 57, 105]), (.nth 40 46 55), (.nth 40 47 55), (.nth 40 47 58), (.nth 40 47 59), (.nth 40 47 61), (.up 57 [58, 49, 41]), (.up 57 [59, 49, 41]), (.up 57 [61, 49, 41]), (.nth 40 55 58), (.nth 40 55 59), (.nth 40 55 61), (.nth 40 59 61), (.up 105 [106, 107, 41]), (.up 105 [106, 109, 41]), (.up 105 [106, 121, 41]), (.up 105 [107, 109, 41]), (.up 105 [107, 121, 41]), (.up 105 [109, 121, 41]), (.pair 41 0 42 0), (.pair 41 0 47 0), (.low 58 [57, 60, 62, 50, 42, 122]), (.pair 41 0 55 0), (.pair 41 0 59 0), (.pair 41 0 61 0), (.pair 41 0 62 0), (.pair 4 1 41 0), (.pair 8 1 41 0), (.low 106 [105, 108, 110, 98, 74, 42]), (.low 106 [105, 108, 98, 122, 74, 42]), (.low 106 [105, 110, 98, 122, 74, 42])]) else (if page < 62 then [(.low 106 [108, 110, 98, 122, 74, 42]), (.low 106 [105, 108, 110, 122, 74, 42]), (.pair 16 1 41 0), (.pair 32 1 41 0), (.low 106 [105, 108, 110, 98, 122, 42]), (.hole 41), (.dbl 41 0), (.up 44 [43, 42, 48]), (.up 44 [43, 42, 60]), (.up 44 [43, 42, 108]), (.nth 41 42 59), (.nth 41 42 61), (.cycle [42, 44, 46, 48]), (.up 42 [44, 46, 58]), (.up 42 [44, 46, 106]), (.up 44 [42, 48, 60]), (.up 44 [42, 48, 108]), (.cycle [42, 44, 58, 60]), (.up 42 [44, 58, 106]), (.up 44 [42, 60, 108]), (.cycle [42, 44, 106, 108]), (.up 46 [45, 48, 42]), (.up 46 [45, 42, 62]), (.up 46 [45, 42, 110]), (.up 46 [48, 42, 62]), (.up 46 [48, 42, 110]), (.cycle [42, 46, 58, 62]), (.up 42 [46, 58, 106]), (.up 46 [42, 62, 110]), (.nth 41 46 55), (.nth 41 47 55), (.nth 41 47 59), (.nth 41 47 60), (.nth 41 47 61), (.nth 41 47 62), (.up 58 [60, 50, 42]), (.up 58 [62, 50, 42]), (.nth 41 51 62), (.nth 41 54 59), (.nth 41 55 59), (.nth 41 55 60), (.nth 41 55 61), (.up 58 [57, 60, 42]), (.up 58 [57, 62, 42]), (.up 58 [57, 42, 122]), (.up 58 [60, 62, 42]), (.up 58 [60, 42, 122]), (.up 58 [62, 42, 122]), (.cycle [42, 58, 106, 122]), (.nth 41 59 60), (.nth 41 59 61), (.nth 41 59 62), (.nth 41 61 62), (.up 106 [98, 74, 42]), (.up 106 [105, 74, 42]), (.up 106 [108, 74, 42]), (.up 106 [110, 74, 42]), (.up 106 [122, 74, 42]), (.up 106 [105, 98, 42]), (.up 106 [108, 98, 42]), (.up 106 [110, 98, 42]), (.up 106 [98, 122, 42]), (.up 106 [105, 110, 42]), (.up 106 [105, 122, 42])] else [(.up 106 [108, 110, 42]), (.up 106 [108, 122, 42]), (.up 106 [110, 122, 42]), (.pair 42 0 47 0), (.low 59 [60, 57, 63, 51, 43, 123]), (.pair 42 0 55 0), (.pair 42 0 59 0), (.pair 42 0 61 0), (.pair 42 0 62 0), (.pair 4 1 42 0), (.pair 8 1 42 0), (.low 107 [108, 105, 111, 99, 75, 43]), (.low 107 [108, 105, 99, 123, 75, 43]), (.low 107 [105, 111, 99, 123, 75, 43]), (.low 107 [108, 111, 99, 123, 75, 43]), (.low 107 [108, 105, 111, 123, 75, 43]), (.pair 16 1 42 0), (.pair 32 1 42 0), (.low 107 [108, 105, 111, 99, 123, 43]), (.hole 42), (.dbl 42 0), (.cycle [43, 44, 47, 48]), (.up 43 [44, 47, 59]), (.up 43 [44, 47, 107]), (.up 44 [43, 48, 60]), (.up 44 [43, 48, 108]), (.cycle [43, 44, 59, 60]), (.up 43 [44, 59, 107]), (.up 44 [43, 60, 108]), (.up 47 [48, 45, 43]), (.up 47 [45, 43, 63]), (.up 47 [45, 43, 111]), (.up 47 [48, 43, 63]), (.up 47 [48, 43, 111]), (.cycle [43, 47, 59, 63]), (.up 43 [47, 59, 107]), (.up 47 [43, 63, 111]), (.nth 42 47 51), (.nth 42 47 54), (.nth 42 47 55), (.nth 42 47 57), (.nth 42 47 59), (.nth 42 47 60), (.nth 42 47 61), (.nth 42 47 62), (.up 59 [60, 51, 43]), (.up 59 [63, 51, 43]), (.nth 42 55 59), (.nth 42 55 61), (.nth 42 55 62), (.up 59 [60, 57, 43]), (.up 59 [57, 63, 43]), (.up 59 [57, 43, 123]), (.up 59 [60, 63, 43]), (.up 59 [60, 43, 123]), (.up 59 [63, 43, 123]), (.nth 42 59 61), (.nth 42 59 62), (.nth 42 61 62), (.up 107 [99, 75, 43]), (.up 107 [105, 75, 43]), (.up 107 [108, 75, 43]), (.up 107 [111, 75, 43]), (.up 107 [123, 75, 43])]))) else (if page < 66 then (if page < 64 then [(.up 107 [105, 99, 43]), (.up 107 [108, 99, 43]), (.up 107 [111, 99, 43]), (.up 107 [99, 123, 43]), (.up 107 [105, 111, 43]), (.up 107 [105, 123, 43]), (.up 107 [108, 111, 43]), (.up 107 [108, 123, 43]), (.up 107 [111, 123, 43]), (.low 60 [59, 58, 64, 52, 44, 124]), (.low 108 [107, 106, 112, 100, 76, 44]), (.low 108 [107, 106, 100, 124, 76, 44]), (.low 108 [106, 112, 100, 124, 76, 44]), (.low 108 [107, 112, 100, 124, 76, 44]), (.low 108 [107, 106, 112, 124, 76, 44]), (.low 108 [107, 106, 112, 100, 124, 44]), (.hole 43), (.dbl 43 0), (.up 48 [47, 46, 44]), (.up 48 [46, 44, 64]), (.up 48 [46, 44, 112]), (.up 48 [47, 44, 64]), (.up 48 [47, 44, 112]), (.cycle [44, 48, 60, 64]), (.up 44 [48, 60, 108]), (.up 48 [44, 64, 112]), (.cycle [44, 48, 108, 112]), (.up 60 [58, 52, 44]), (.up 60 [59, 52, 44]), (.up 60 [64, 52, 44]), (.up 60 [52, 44, 124]), (.nth 43 55 60), (.nth 43 55 61), (.up 60 [59, 58, 44]), (.up 60 [58, 64, 44]), (.up 60 [58, 44, 124]), (.up 60 [59, 64, 44]), (.up 60 [59, 44, 124]), (.up 60 [64, 44, 124]), (.cycle [44, 60, 108, 124]), (.up 108 [100, 76, 44]), (.up 108 [106, 76, 44]), (.up 108 [107, 76, 44]), (.up 108 [112, 76, 44]), (.up 108 [124, 76, 44]), (.up 108 [106, 100, 44]), (.up 108 [107, 100, 44]), (.up 108 [112, 100, 44]), (.up 108 [100, 124, 44]), (.up 108 [107, 106, 44]), (.up 108 [106, 112, 44]), (.up 108 [106, 124, 44]), (.up 108 [107, 112, 44]), (.up 108 [107, 124, 44]), (.up 108 [112, 124, 44]), (.low 61 [62, 63, 57, 53, 45, 125]), (.low 109 [110, 111, 105, 101, 125, 45]), (.hole 44), (.up 46 [45, 48, 62]), (.up 46 [45, 48, 110]), (.up 46 [45, 62, 110]), (.up 47 [48, 45, 63]), (.up 47 [48, 45, 111]), (.up 47 [45, 63, 111])] else (if page < 65 then [(.up 61 [62, 53, 45]), (.up 61 [63, 53, 45]), (.up 61 [53, 45, 125]), (.up 61 [62, 57, 45]), (.up 61 [63, 57, 45]), (.up 61 [57, 45, 125]), (.up 61 [62, 63, 45]), (.up 61 [62, 45, 125]), (.up 61 [63, 45, 125]), (.low 62 [61, 64, 58, 54, 46, 126]), (.low 110 [109, 112, 106, 102, 78, 46]), (.low 110 [109, 106, 102, 126, 78, 46]), (.low 110 [112, 106, 102, 126, 78, 46]), (.low 110 [109, 112, 102, 126, 78, 46]), (.low 110 [109, 112, 106, 126, 78, 46]), (.low 110 [109, 112, 106, 102, 126, 46]), (.hole 45), (.dbl 45 0), (.up 48 [47, 46, 64]), (.up 48 [47, 46, 112]), (.cycle [46, 48, 62, 64]), (.up 46 [48, 62, 110]), (.up 48 [46, 64, 112]), (.cycle [46, 48, 110, 112]), (.up 62 [58, 54, 46]), (.up 62 [61, 54, 46]), (.up 62 [64, 54, 46]), (.up 62 [54, 46, 126]), (.nth 45 55 59), (.nth 45 55 61), (.nth 45 55 62), (.up 62 [61, 58, 46]), (.up 62 [64, 58, 46]), (.up 62 [58, 46, 126]), (.up 62 [61, 64, 46]), (.up 62 [61, 46, 126]), (.up 62 [64, 46, 126]), (.cycle [46, 62, 110, 126]), (.up 110 [102, 78, 46]), (.up 110 [106, 78, 46]), (.up 110 [112, 78, 46]), (.up 110 [126, 78, 46]), (.up 110 [106, 102, 46]), (.up 110 [109, 102, 46]), (.up 110 [112, 102, 46]), (.up 110 [102, 126, 46]), (.up 110 [109, 106, 46]), (.up 110 [112, 106, 46]), (.up 110 [106, 126, 46]), (.up 110 [109, 112, 46]), (.up 110 [109, 126, 46]), (.up 110 [112, 126, 46]), (.low 63 [64, 61, 59, 55, 47, 127]), (.low 111 [112, 109, 107, 103, 79, 47]), (.low 111 [109, 107, 103, 127, 79, 47]), (.low 111 [112, 107, 103, 127, 79, 47]), (.low 111 [112, 109, 103, 127, 79, 47]), (.low 111 [112, 109, 107, 127, 79, 47]), (.low 111 [112, 109, 107, 103, 127, 47]), (.hole 46), (.dbl 46 0), (.cycle [47, 48, 63, 64]), (.up 47 [48, 63, 111]), (.up 48 [47, 64, 112])] else [(.cycle [47, 48, 111, 112]), (.up 63 [59, 55, 47]), (.up 63 [61, 55, 47]), (.up 63 [64, 55, 47]), (.up 63 [55, 47, 127]), (.nth 46 55 59), (.nth 46 55 61), (.up 63 [61, 59, 47]), (.up 63 [64, 59, 47]), (.up 63 [59, 47, 127]), (.nth 46 59 60), (.nth 46 59 61), (.up 63 [64, 61, 47]), (.up 63 [61, 47, 127]), (.up 63 [64, 47, 127]), (.cycle [47, 63, 111, 127]), (.up 111 [103, 79, 47]), (.up 111 [107, 79, 47]), (.up 111 [112, 79, 47]), (.up 111 [127, 79, 47]), (.up 111 [107, 103, 47]), (.up 111 [109, 103, 47]), (.up 111 [112, 103, 47]), (.up 111 [103, 127, 47]), (.up 111 [109, 107, 47]), (.up 111 [112, 107, 47]), (.up 111 [107, 127, 47]), (.up 111 [112, 109, 47]), (.up 111 [109, 127, 47]), (.up 111 [112, 127, 47]), (.low 64 [63, 62, 60, 56, 48, 128]), (.pair 47 0 55 0), (.pair 47 0 59 0), (.pair 47 0 61 0), (.pair 47 0 62 0), (.pair 4 1 47 0), (.pair 8 1 47 0), (.low 112 [111, 110, 108, 104, 80, 48]), (.low 112 [110, 108, 104, 128, 80, 48]), (.low 112 [111, 108, 104, 128, 80, 48]), (.low 112 [111, 110, 104, 128, 80, 48]), (.low 112 [111, 110, 108, 128, 80, 48]), (.pair 16 1 47 0), (.pair 32 1 47 0), (.low 112 [111, 110, 108, 104, 128, 48]), (.hole 47), (.dbl 47 0), (.nth 47 51 61), (.nth 47 54 58), (.nth 47 54 59), (.nth 47 54 60), (.nth 47 54 61), (.nth 47 55 57), (.nth 47 55 58), (.up 64 [60, 56, 48]), (.nth 47 55 59), (.nth 47 55 60), (.up 64 [62, 56, 48]), (.nth 47 55 61), (.up 64 [63, 56, 48]), (.nth 47 55 62), (.up 64 [56, 48, 128]), (.nth 47 57 62), (.nth 47 58 61)])) else (if page < 68 then (if page < 67 then [(.nth 47 59 60), (.up 64 [62, 60, 48]), (.nth 47 59 61), (.up 64 [63, 60, 48]), (.nth 47 59 62), (.up 64 [60, 48, 128]), (.up 64 [63, 62, 48]), (.nth 47 61 62), (.up 64 [62, 48, 128]), (.up 64 [63, 48, 128]), (.cycle [48, 64, 112, 128]), (.up 112 [104, 80, 48]), (.up 112 [108, 80, 48]), (.up 112 [110, 80, 48]), (.up 112 [111, 80, 48]), (.up 112 [128, 80, 48]), (.up 112 [108, 104, 48]), (.up 112 [110, 104, 48]), (.up 112 [111, 104, 48]), (.up 112 [104, 128, 48]), (.up 112 [110, 108, 48]), (.up 112 [111, 108, 48]), (.up 112 [108, 128, 48]), (.up 112 [111, 110, 48]), (.up 112 [110, 128, 48]), (.up 112 [111, 128, 48]), (.pin 48 0), (.up 49 [50, 51, 113]), (.up 50 [49, 52, 54]), (.up 50 [49, 52, 58]), (.up 49 [50, 53, 113]), (.up 49 [50, 57, 113]), (.cycle [49, 50, 113, 114]), (.up 51 [52, 49, 55]), (.up 51 [52, 49, 59]), (.up 49 [51, 53, 113]), (.up 51 [49, 55, 59]), (.up 49 [51, 57, 113]), (.cycle [49, 51, 113, 115]), (.up 53 [54, 55, 49]), (.up 53 [54, 49, 61]), (.up 53 [55, 49, 61]), (.up 49 [53, 57, 113]), (.cycle [49, 53, 113, 117]), (.up 57 [58, 59, 49]), (.up 57 [58, 61, 49]), (.up 57 [59, 61, 49]), (.cycle [49, 57, 113, 121]), (.up 113 [114, 81, 49]), (.up 113 [115, 81, 49]), (.up 113 [117, 81, 49]), (.up 113 [121, 81, 49]), (.up 113 [114, 97, 49]), (.up 113 [115, 97, 49]), (.up 113 [117, 97, 49]), (.up 113 [121, 97, 49]), (.up 113 [114, 115, 49]), (.up 113 [114, 117, 49]), (.up 113 [114, 121, 49]), (.up 113 [115, 117, 49]), (.up 113 [115, 121, 49]), (.up 113 [117, 121, 49]), (.low 114 [116, 118, 122, 98, 82, 50]), (.hole 49)] else [(.up 52 [50, 56, 60]), (.up 52 [50, 56, 116]), (.up 52 [50, 60, 116]), (.up 58 [60, 62, 50]), (.low 115 [116, 119, 123, 99, 83, 51]), (.hole 50), (.up 52 [51, 56, 60]), (.up 52 [51, 56, 116]), (.up 55 [56, 51, 63]), (.up 55 [56, 51, 119]), (.up 59 [60, 63, 51]), (.up 59 [60, 51, 123]), (.up 59 [63, 51, 123]), (.low 116 [115, 114, 120, 100, 84, 52]), (.low 116 [115, 114, 124, 100, 84, 52]), (.low 116 [114, 120, 124, 100, 84, 52]), (.low 116 [115, 120, 124, 100, 84, 52]), (.low 116 [115, 114, 120, 124, 84, 52]), (.low 116 [115, 114, 120, 124, 100, 52]), (.hole 51), (.dbl 51 0), (.up 56 [55, 54, 52]), (.up 56 [54, 52, 64]), (.up 56 [54, 52, 120]), (.up 56 [55, 52, 64]), (.up 56 [55, 52, 120]), (.cycle [52, 56, 60, 64]), (.up 52 [56, 60, 116]), (.up 56 [52, 64, 120]), (.cycle [52, 56, 116, 120]), (.up 60 [59, 58, 52]), (.up 60 [58, 64, 52]), (.up 60 [58, 52, 124]), (.nth 51 57 62), (.up 60 [59, 64, 52]), (.up 60 [59, 52, 124]), (.up 60 [64, 52, 124]), (.cycle [52, 60, 116, 124]), (.up 116 [100, 84, 52]), (.up 116 [115, 84, 52]), (.up 116 [120, 84, 52]), (.up 116 [124, 84, 52]), (.up 116 [115, 100, 52]), (.up 116 [120, 100, 52]), (.up 116 [124, 100, 52]), (.up 116 [114, 120, 52]), (.up 116 [114, 124, 52]), (.up 116 [115, 120, 52]), (.up 116 [115, 124, 52]), (.up 116 [120, 124, 52]), (.low 117 [118, 119, 125, 101, 85, 53]), (.hole 52), (.up 55 [56, 53, 63]), (.up 55 [56, 53, 119]), (.up 55 [53, 63, 119]), (.up 61 [62, 63, 53]), (.up 61 [62, 53, 125]), (.up 61 [63, 53, 125]), (.low 118 [117, 120, 114, 126, 102, 54]), (.hole 53), (.up 56 [55, 54, 64]), (.up 56 [55, 54, 120]), (.up 56 [54, 64, 120]), (.up 62 [61, 58, 54])]) else (if page < 69 then [(.up 62 [64, 58, 54]), (.up 62 [58, 54, 126]), (.up 62 [61, 64, 54]), (.up 62 [61, 54, 126]), (.up 62 [64, 54, 126]), (.low 119 [120, 117, 115, 103, 87, 55]), (.low 119 [117, 115, 127, 103, 87, 55]), (.low 119 [120, 115, 127, 103, 87, 55]), (.low 119 [120, 117, 127, 103, 87, 55]), (.low 119 [120, 117, 115, 127, 87, 55]), (.low 119 [120, 117, 115, 127, 103, 55]), (.hole 54), (.dbl 54 0), (.cycle [55, 56, 63, 64]), (.up 55 [56, 63, 119]), (.up 56 [55, 64, 120]), (.cycle [55, 56, 119, 120]), (.up 63 [61, 59, 55]), (.up 63 [64, 59, 55]), (.up 63 [59, 55, 127]), (.nth 54 59 60), (.nth 54 59 61), (.up 63 [64, 61, 55]), (.up 63 [61, 55, 127]), (.up 63 [64, 55, 127]), (.cycle [55, 63, 119, 127]), (.up 119 [103, 87, 55]), (.up 119 [115, 87, 55]), (.up 119 [117, 87, 55]), (.up 119 [120, 87, 55]), (.up 119 [127, 87, 55]), (.up 119 [115, 103, 55]), (.up 119 [117, 103, 55]), (.up 119 [120, 103, 55]), (.up 119 [127, 103, 55]), (.up 119 [120, 115, 55]), (.up 119 [115, 127, 55]), (.up 119 [120, 117, 55]), (.up 119 [117, 127, 55]), (.up 119 [120, 127, 55]), (.pair 55 0 59 0), (.pair 55 0 61 0), (.pair 55 0 62 0), (.pair 4 1 55 0), (.pair 8 1 55 0), (.pair 16 1 55 0), (.low 120 [119, 118, 116, 104, 88, 56]), (.low 120 [118, 116, 128, 104, 88, 56]), (.low 120 [119, 116, 128, 104, 88, 56]), (.low 120 [119, 118, 128, 104, 88, 56]), (.low 120 [119, 118, 116, 128, 88, 56]), (.pair 32 1 55 0), (.low 120 [119, 118, 116, 128, 104, 56]), (.hole 55), (.dbl 55 0), (.nth 55 57 60), (.nth 55 58 61), (.nth 55 59 60), (.up 64 [62, 60, 56]), (.nth 55 59 61), (.up 64 [63, 60, 56]), (.nth 55 59 62), (.up 64 [60, 56, 128]), (.up 64 [63, 62, 56])] else [(.nth 55 61 62), (.up 64 [62, 56, 128]), (.up 64 [63, 56, 128]), (.cycle [56, 64, 120, 128]), (.up 120 [104, 88, 56]), (.up 120 [116, 88, 56]), (.up 120 [119, 88, 56]), (.up 120 [128, 88, 56]), (.up 120 [116, 104, 56]), (.up 120 [118, 104, 56]), (.up 120 [119, 104, 56]), (.up 120 [128, 104, 56]), (.up 120 [118, 116, 56]), (.up 120 [119, 116, 56]), (.up 120 [116, 128, 56]), (.up 120 [119, 118, 56]), (.up 120 [118, 128, 56]), (.up 120 [119, 128, 56]), (.low 121 [122, 123, 125, 105, 89, 57]), (.hole 56), (.up 58 [57, 60, 62]), (.up 58 [57, 60, 122]), (.up 59 [60, 57, 63]), (.up 59 [60, 57, 123]), (.up 59 [57, 63, 123]), (.up 61 [62, 63, 57]), (.up 61 [62, 57, 125]), (.up 61 [63, 57, 125]), (.low 122 [121, 124, 114, 106, 90, 58]), (.low 122 [121, 126, 114, 106, 90, 58]), (.low 122 [124, 126, 114, 106, 90, 58]), (.low 122 [121, 124, 126, 106, 90, 58]), (.low 122 [121, 124, 126, 114, 90, 58]), (.low 122 [121, 124, 126, 114, 106, 58]), (.hole 57), (.dbl 57 0), (.up 60 [59, 58, 64]), (.up 60 [59, 58, 124]), (.cycle [58, 60, 62, 64]), (.up 58 [60, 62, 122]), (.up 60 [58, 64, 124]), (.cycle [58, 60, 122, 124]), (.up 62 [61, 64, 58]), (.up 62 [61, 58, 126]), (.up 62 [64, 58, 126]), (.cycle [58, 62, 122, 126]), (.up 122 [106, 90, 58]), (.up 122 [114, 90, 58]), (.up 122 [121, 90, 58]), (.up 122 [124, 90, 58]), (.up 122 [126, 90, 58]), (.up 122 [114, 106, 58]), (.up 122 [121, 106, 58]), (.up 122 [124, 106, 58]), (.up 122 [126, 106, 58]), (.up 122 [124, 114, 58]), (.up 122 [126, 114, 58]), (.up 122 [121, 124, 58]), (.up 122 [121, 126, 58]), (.up 122 [124, 126, 58]), (.low 123 [124, 121, 115, 107, 91, 59]), (.low 123 [121, 127, 115, 107, 91, 59]), (.low 123 [124, 127, 115, 107, 91, 59]), (.low 123 [124, 121, 127, 107, 91, 59])])))) else (if page < 77 then (if page < 73 then (if page < 71 then [(.low 123 [124, 121, 127, 115, 91, 59]), (.low 123 [124, 121, 127, 115, 107, 59]), (.hole 58), (.dbl 58 0), (.cycle [59, 60, 63, 64]), (.up 59 [60, 63, 123]), (.up 60 [59, 64, 124]), (.cycle [59, 60, 123, 124]), (.up 63 [64, 61, 59]), (.up 63 [61, 59, 127]), (.up 63 [64, 59, 127]), (.cycle [59, 63, 123, 127]), (.up 123 [107, 91, 59]), (.up 123 [115, 91, 59]), (.up 123 [121, 91, 59]), (.up 123 [124, 91, 59]), (.up 123 [127, 91, 59]), (.up 123 [115, 107, 59]), (.up 123 [121, 107, 59]), (.up 123 [124, 107, 59]), (.up 123 [127, 107, 59]), (.up 123 [124, 115, 59]), (.up 123 [127, 115, 59]), (.up 123 [124, 121, 59]), (.up 123 [121, 127, 59]), (.up 123 [124, 127, 59]), (.pair 59 0 61 0), (.pair 59 0 62 0), (.pair 4 1 59 0), (.pair 8 1 59 0), (.pair 16 1 59 0), (.low 124 [123, 122, 116, 108, 92, 60]), (.low 124 [122, 128, 116, 108, 92, 60]), (.low 124 [123, 128, 116, 108, 92, 60]), (.low 124 [123, 122, 128, 108, 92, 60]), (.low 124 [123, 122, 128, 116, 92, 60]), (.pair 32 1 59 0), (.low 124 [123, 122, 128, 116, 108, 60]), (.hole 59), (.dbl 59 0), (.up 64 [63, 62, 60]), (.nth 59 61 62), (.up 64 [62, 60, 128]), (.up 64 [63, 60, 128]), (.cycle [60, 64, 124, 128]), (.up 124 [108, 92, 60]), (.up 124 [116, 92, 60]), (.up 124 [122, 92, 60]), (.up 124 [123, 92, 60]), (.up 124 [128, 92, 60]), (.up 124 [116, 108, 60]), (.up 124 [122, 108, 60]), (.up 124 [123, 108, 60]), (.up 124 [128, 108, 60]), (.up 124 [122, 116, 60]), (.up 124 [123, 116, 60]), (.up 124 [128, 116, 60]), (.up 124 [123, 122, 60]), (.up 124 [122, 128, 60]), (.up 124 [123, 128, 60]), (.low 125 [126, 121, 117, 109, 93, 61]), (.low 125 [127, 121, 117, 109, 93, 61]), (.low 125 [126, 127, 117, 109, 93, 61]), (.low 125 [126, 127, 121, 109, 93, 61])] else (if page < 72 then [(.low 125 [126, 127, 121, 117, 93, 61]), (.low 125 [126, 127, 121, 117, 109, 61]), (.hole 60), (.dbl 60 0), (.cycle [61, 62, 63, 64]), (.up 61 [62, 63, 125]), (.cycle [61, 62, 125, 126]), (.up 63 [64, 61, 127]), (.cycle [61, 63, 125, 127]), (.up 125 [117, 93, 61]), (.up 125 [121, 93, 61]), (.up 125 [126, 93, 61]), (.up 125 [127, 93, 61]), (.up 125 [117, 109, 61]), (.up 125 [126, 109, 61]), (.up 125 [127, 109, 61]), (.up 125 [126, 117, 61]), (.up 125 [127, 117, 61]), (.up 125 [126, 121, 61]), (.up 125 [127, 121, 61]), (.up 125 [126, 127, 61]), (.pair 61 0 62 0), (.pair 4 1 61 0), (.pair 8 1 61 0), (.pair 16 1 61 0), (.low 126 [125, 122, 118, 110, 94, 62]), (.low 126 [128, 122, 118, 110, 94, 62]), (.low 126 [125, 128, 118, 110, 94, 62]), (.low 126 [125, 128, 122, 110, 94, 62]), (.low 126 [125, 128, 122, 118, 94, 62]), (.pair 32 1 61 0), (.low 126 [125, 128, 122, 118, 110, 62]), (.hole 61), (.dbl 61 0), (.up 64 [63, 62, 128]), (.cycle [62, 64, 126, 128]), (.up 126 [110, 94, 62]), (.up 126 [122, 94, 62]), (.up 126 [125, 94, 62]), (.up 126 [128, 94, 62]), (.up 126 [118, 110, 62]), (.up 126 [122, 110, 62]), (.up 126 [125, 110, 62]), (.up 126 [128, 110, 62]), (.up 126 [122, 118, 62]), (.up 126 [125, 118, 62]), (.up 126 [128, 118, 62]), (.up 126 [125, 122, 62]), (.up 126 [128, 122, 62]), (.up 126 [125, 128, 62]), (.pair 4 1 62 0), (.pair 8 1 62 0), (.pair 16 1 62 0), (.low 127 [125, 123, 119, 111, 95, 63]), (.low 127 [128, 123, 119, 111, 95, 63]), (.low 127 [128, 125, 119, 111, 95, 63]), (.low 127 [128, 125, 123, 111, 95, 63]), (.low 127 [128, 125, 123, 119, 95, 63]), (.pair 32 1 62 0), (.low 127 [128, 125, 123, 119, 111, 63]), (.hole 62), (.dbl 62 0), (.cycle [63, 64, 127, 128]), (.up 127 [111, 95, 63])] else [(.up 127 [119, 95, 63]), (.up 127 [123, 95, 63]), (.up 127 [125, 95, 63]), (.up 127 [128, 95, 63]), (.up 127 [119, 111, 63]), (.up 127 [123, 111, 63]), (.up 127 [125, 111, 63]), (.up 127 [128, 111, 63]), (.up 127 [123, 119, 63]), (.up 127 [125, 119, 63]), (.up 127 [128, 119, 63]), (.up 127 [125, 123, 63]), (.up 127 [128, 123, 63]), (.up 127 [128, 125, 63]), (.low 128 [126, 124, 120, 112, 96, 64]), (.low 128 [127, 124, 120, 112, 96, 64]), (.low 128 [127, 126, 120, 112, 96, 64]), (.low 128 [127, 126, 124, 112, 96, 64]), (.low 128 [127, 126, 124, 120, 96, 64]), (.low 128 [127, 126, 124, 120, 112, 64]), (.hole 63), (.dbl 63 0), (.up 128 [112, 96, 64]), (.up 128 [120, 96, 64]), (.up 128 [124, 96, 64]), (.up 128 [126, 96, 64]), (.up 128 [127, 96, 64]), (.up 128 [120, 112, 64]), (.up 128 [124, 112, 64]), (.up 128 [126, 112, 64]), (.up 128 [127, 112, 64]), (.up 128 [124, 120, 64]), (.up 128 [126, 120, 64]), (.up 128 [127, 120, 64]), (.up 128 [126, 124, 64]), (.up 128 [127, 124, 64]), (.up 128 [127, 126, 64]), (.low 65 [66, 67, 69, 73, 81, 97]), (.up 66 [65, 68, 70]), (.up 66 [65, 68, 74]), (.up 66 [65, 68, 82]), (.up 66 [65, 68, 98]), (.up 66 [65, 70, 74]), (.up 66 [65, 70, 98]), (.up 66 [65, 74, 82]), (.up 66 [65, 74, 98]), (.up 66 [65, 82, 98]), (.up 67 [68, 65, 71]), (.up 67 [68, 65, 75]), (.up 67 [68, 65, 83]), (.up 67 [68, 65, 99]), (.up 67 [65, 71, 75]), (.up 67 [65, 71, 83]), (.up 67 [65, 71, 99]), (.up 67 [65, 75, 83]), (.up 67 [65, 75, 99]), (.up 67 [65, 83, 99]), (.up 69 [70, 65, 77]), (.up 69 [71, 65, 77]), (.up 69 [65, 77, 85]), (.up 69 [65, 77, 101]), (.up 73 [74, 77, 65]), (.up 73 [75, 77, 65]), (.up 73 [77, 65, 89])])) else (if page < 75 then (if page < 74 then [(.up 73 [77, 65, 105]), (.up 81 [82, 65, 113]), (.up 81 [83, 65, 113]), (.up 81 [85, 65, 113]), (.up 81 [89, 65, 113]), (.up 97 [98, 113, 65]), (.up 97 [99, 113, 65]), (.up 97 [101, 113, 65]), (.up 97 [105, 113, 65]), (.low 68 [67, 66, 72, 76, 84, 100]), (.low 74 [73, 76, 78, 66, 90, 106]), (.low 98 [97, 100, 102, 106, 114, 66]), (.up 68 [66, 72, 76]), (.up 68 [66, 72, 84]), (.up 68 [66, 72, 100]), (.up 68 [66, 76, 84]), (.up 68 [66, 76, 100]), (.up 68 [66, 84, 100]), (.up 70 [72, 66, 86]), (.up 70 [66, 78, 86]), (.up 70 [66, 86, 102]), (.up 74 [76, 78, 66]), (.up 74 [76, 66, 90]), (.up 74 [76, 66, 106]), (.up 74 [78, 66, 90]), (.up 74 [78, 66, 106]), (.up 74 [66, 90, 106]), (.up 82 [84, 86, 66]), (.up 82 [86, 90, 66]), (.up 82 [86, 66, 114]), (.up 98 [100, 102, 66]), (.up 98 [100, 106, 66]), (.up 98 [100, 114, 66]), (.up 98 [102, 106, 66]), (.up 98 [102, 114, 66]), (.up 98 [106, 114, 66]), (.low 71 [72, 69, 67, 79, 87, 103]), (.low 75 [76, 73, 79, 67, 91, 107]), (.low 83 [84, 81, 87, 91, 67, 115]), (.low 99 [100, 97, 103, 107, 115, 67]), (.up 68 [67, 72, 76]), (.up 68 [67, 72, 84]), (.up 68 [67, 72, 100]), (.up 68 [67, 76, 84]), (.up 68 [67, 76, 100]), (.up 68 [67, 84, 100]), (.up 71 [72, 67, 79]), (.up 71 [72, 67, 87]), (.up 71 [72, 67, 103]), (.up 71 [67, 79, 87]), (.up 71 [67, 79, 103]), (.up 71 [67, 87, 103]), (.up 75 [76, 79, 67]), (.up 75 [76, 67, 91]), (.up 75 [76, 67, 107]), (.up 75 [79, 67, 91]), (.up 75 [79, 67, 107]), (.up 75 [67, 91, 107]), (.up 83 [84, 87, 67]), (.up 83 [84, 91, 67]), (.up 83 [84, 67, 115]), (.up 83 [87, 91, 67]), (.up 83 [87, 67, 115]), (.up 83 [91, 67, 115])] else [(.up 99 [100, 103, 67]), (.up 99 [100, 107, 67]), (.up 99 [100, 115, 67]), (.up 99 [103, 107, 67]), (.up 99 [103, 115, 67]), (.up 99 [107, 115, 67]), (.low 72 [71, 70, 68, 80, 88, 104]), (.low 76 [75, 74, 80, 68, 92, 108]), (.low 84 [83, 82, 88, 92, 68, 116]), (.low 100 [99, 98, 104, 108, 116, 68]), (.dbl 3 1), (.up 72 [71, 70, 68]), (.up 72 [70, 68, 80]), (.up 72 [70, 68, 104]), (.up 72 [71, 68, 80]), (.up 72 [71, 68, 88]), (.up 72 [71, 68, 104]), (.cycle [68, 72, 76, 80]), (.up 68 [72, 76, 84]), (.up 68 [72, 76, 100]), (.up 72 [68, 80, 88]), (.up 72 [68, 80, 104]), (.up 68 [72, 84, 100]), (.up 72 [68, 88, 104]), (.cycle [68, 72, 100, 104]), (.up 76 [75, 74, 68]), (.up 76 [74, 80, 68]), (.up 76 [74, 68, 92]), (.up 76 [74, 68, 108]), (.up 76 [75, 80, 68]), (.up 76 [75, 68, 92]), (.up 76 [75, 68, 108]), (.up 76 [80, 68, 92]), (.up 76 [80, 68, 108]), (.cycle [68, 76, 84, 92]), (.up 68 [76, 84, 100]), (.up 76 [68, 92, 108]), (.cycle [68, 76, 100, 108]), (.up 84 [83, 82, 68]), (.up 84 [82, 92, 68]), (.up 84 [82, 68, 116]), (.up 84 [83, 88, 68]), (.up 84 [83, 92, 68]), (.up 84 [83, 68, 116]), (.up 84 [88, 92, 68]), (.up 84 [88, 68, 116]), (.up 84 [92, 68, 116]), (.cycle [68, 84, 100, 116]), (.up 100 [99, 98, 68]), (.up 100 [98, 104, 68]), (.up 100 [98, 108, 68]), (.up 100 [98, 116, 68]), (.up 100 [99, 104, 68]), (.up 100 [99, 108, 68]), (.up 100 [99, 116, 68]), (.up 100 [104, 108, 68]), (.up 100 [104, 116, 68]), (.up 100 [108, 116, 68]), (.low 77 [78, 79, 73, 69, 93, 109]), (.low 101 [102, 103, 97, 109, 117, 69]), (.pair 4 1 8 1), (.pair 4 1 16 1), (.pair 4 1 32 1), (.low 86 [85, 88, 82, 94, 70, 118])]) else (if page < 76 then [(.low 102 [101, 104, 98, 110, 118, 70]), (.up 72 [71, 70, 80]), (.up 72 [71, 70, 104]), (.up 70 [72, 78, 86]), (.up 72 [70, 80, 104]), (.up 70 [72, 86, 102]), (.up 78 [77, 74, 70]), (.up 78 [77, 80, 70]), (.up 78 [77, 70, 110]), (.up 70 [78, 86, 102]), (.cycle [70, 86, 102, 118]), (.up 102 [101, 98, 70]), (.up 102 [104, 98, 70]), (.up 102 [98, 110, 70]), (.up 102 [101, 104, 70]), (.up 102 [101, 110, 70]), (.up 102 [104, 110, 70]), (.low 87 [88, 85, 83, 95, 71, 119]), (.low 103 [104, 101, 99, 111, 119, 71]), (.dbl 6 1), (.up 71 [72, 79, 87]), (.up 71 [72, 79, 103]), (.up 72 [71, 80, 88]), (.up 72 [71, 80, 104]), (.up 71 [72, 87, 103]), (.up 72 [71, 88, 104]), (.cycle [71, 72, 103, 104]), (.up 79 [77, 75, 71]), (.up 79 [80, 77, 71]), (.up 79 [77, 71, 95]), (.up 79 [77, 71, 111]), (.up 71 [79, 87, 103]), (.up 87 [85, 83, 71]), (.up 87 [88, 83, 71]), (.up 87 [83, 95, 71]), (.up 87 [83, 71, 119]), (.up 87 [85, 95, 71]), (.up 87 [85, 71, 119]), (.up 87 [88, 71, 119]), (.up 87 [95, 71, 119]), (.cycle [71, 87, 103, 119]), (.up 103 [101, 99, 71]), (.up 103 [104, 99, 71]), (.up 103 [99, 111, 71]), (.up 103 [99, 119, 71]), (.up 103 [104, 101, 71]), (.up 103 [101, 111, 71]), (.up 103 [101, 119, 71]), (.up 103 [104, 111, 71]), (.up 103 [104, 119, 71]), (.up 103 [111, 119, 71]), (.dbl 7 1), (.up 80 [78, 76, 72]), (.up 80 [79, 76, 72]), (.up 80 [76, 72, 96]), (.up 80 [76, 72, 112]), (.up 80 [78, 72, 96]), (.up 80 [78, 72, 112]), (.up 80 [79, 72, 96]), (.up 80 [79, 72, 112]), (.up 72 [80, 88, 104]), (.up 80 [72, 96, 112]), (.cycle [72, 80, 104, 112]), (.up 88 [86, 84, 72])] else [(.up 88 [87, 86, 72]), (.up 88 [86, 96, 72]), (.up 88 [86, 72, 120]), (.up 104 [102, 100, 72]), (.up 104 [103, 100, 72]), (.up 104 [100, 112, 72]), (.up 104 [100, 120, 72]), (.up 104 [103, 102, 72]), (.up 104 [102, 112, 72]), (.up 104 [102, 120, 72]), (.up 104 [103, 112, 72]), (.up 104 [103, 120, 72]), (.up 104 [112, 120, 72]), (.choose5 72), (.diff5 80 72 104 0), (.diff5 80 72 104 1), (.diff5 80 72 104 2), (.diff5 80 72 104 3), (.diff5 80 72 104 4), (.low 89 [90, 91, 93, 81, 73, 121]), (.low 105 [106, 107, 109, 97, 121, 73]), (.pair 8 1 16 1), (.pair 8 1 32 1), (.low 90 [89, 92, 94, 82, 74, 122]), (.low 106 [105, 108, 110, 98, 122, 74]), (.dbl 9 1), (.up 76 [75, 74, 80]), (.up 76 [75, 74, 92]), (.up 76 [75, 74, 108]), (.up 74 [76, 78, 90]), (.up 74 [76, 78, 106]), (.up 76 [74, 80, 92]), (.up 76 [74, 80, 108]), (.cycle [74, 76, 90, 92]), (.up 74 [76, 90, 106]), (.up 76 [74, 92, 108]), (.cycle [74, 76, 106, 108]), (.up 78 [77, 80, 74]), (.up 78 [77, 74, 94]), (.up 78 [77, 74, 110]), (.up 74 [78, 90, 106]), (.up 90 [89, 82, 74]), (.up 90 [92, 82, 74]), (.up 90 [82, 74, 122]), (.up 90 [89, 92, 74]), (.up 90 [89, 94, 74]), (.up 90 [89, 74, 122]), (.up 90 [92, 94, 74]), (.up 90 [92, 74, 122]), (.up 90 [94, 74, 122]), (.cycle [74, 90, 106, 122]), (.up 106 [105, 98, 74]), (.up 106 [108, 98, 74]), (.up 106 [110, 98, 74]), (.up 106 [98, 122, 74]), (.up 106 [105, 108, 74]), (.up 106 [105, 110, 74]), (.up 106 [105, 122, 74]), (.up 106 [108, 110, 74]), (.up 106 [108, 122, 74]), (.up 106 [110, 122, 74]), (.choose3 74), (.diff3 76 74 90 0), (.diff3 76 74 106 0)]))) else (if page < 80 then (if page < 78 then [(.diff3 76 74 90 1), (.diff3 76 74 106 1), (.diff3 76 74 106 2), (.choose5 74), (.diff5 76 74 106 0), (.diff5 76 74 106 1), (.diff5 90 74 106 1), (.diff5 76 74 106 2), (.diff5 90 74 106 2), (.diff5 76 74 106 3), (.diff5 90 74 106 3), (.diff5 76 74 106 4), (.diff5 90 74 106 4), (.low 91 [92, 89, 95, 83, 75, 123]), (.low 107 [108, 105, 111, 99, 123, 75]), (.dbl 10 1), (.cycle [75, 76, 79, 80]), (.up 75 [76, 79, 91]), (.up 75 [76, 79, 107]), (.up 76 [75, 80, 92]), (.up 76 [75, 80, 108]), (.cycle [75, 76, 91, 92]), (.up 75 [76, 91, 107]), (.up 76 [75, 92, 108]), (.cycle [75, 76, 107, 108]), (.up 79 [80, 77, 75]), (.up 79 [77, 75, 95]), (.up 79 [77, 75, 111]), (.up 75 [79, 91, 107]), (.up 91 [89, 83, 75]), (.up 91 [92, 83, 75]), (.up 91 [95, 83, 75]), (.up 91 [83, 75, 123]), (.up 91 [92, 89, 75]), (.up 91 [89, 95, 75]), (.up 91 [89, 75, 123]), (.up 91 [92, 95, 75]), (.up 91 [92, 75, 123]), (.up 91 [95, 75, 123]), (.cycle [75, 91, 107, 123]), (.up 107 [105, 99, 75]), (.up 107 [108, 99, 75]), (.up 107 [111, 99, 75]), (.up 107 [99, 123, 75]), (.up 107 [108, 105, 75]), (.up 107 [105, 111, 75]), (.up 107 [105, 123, 75]), (.up 107 [108, 111, 75]), (.up 107 [108, 123, 75]), (.up 107 [111, 123, 75]), (.dbl 11 1), (.up 80 [78, 76, 96]), (.up 80 [78, 76, 112]), (.up 80 [79, 76, 96]), (.up 80 [79, 76, 112]), (.cycle [76, 80, 92, 96]), (.up 76 [80, 92, 108]), (.up 80 [76, 96, 112]), (.cycle [76, 80, 108, 112]), (.up 92 [90, 84, 76]), (.up 92 [91, 84, 76]), (.up 92 [96, 84, 76]), (.up 92 [84, 76, 124]), (.up 92 [91, 90, 76])] else (if page < 79 then [(.up 92 [90, 96, 76]), (.up 92 [90, 76, 124]), (.up 92 [91, 96, 76]), (.up 92 [91, 76, 124]), (.up 92 [96, 76, 124]), (.cycle [76, 92, 108, 124]), (.up 108 [106, 100, 76]), (.up 108 [107, 100, 76]), (.up 108 [112, 100, 76]), (.up 108 [100, 124, 76]), (.up 108 [107, 106, 76]), (.up 108 [106, 112, 76]), (.up 108 [106, 124, 76]), (.up 108 [107, 112, 76]), (.up 108 [107, 124, 76]), (.up 108 [112, 124, 76]), (.diff3 74 76 80 0), (.choose3 76), (.diff3 74 76 80 1), (.diff3 74 76 80 2), (.diff5 74 76 80 0), (.choose5 76), (.diff5 74 76 80 1), (.diff5 74 76 80 2), (.diff5 74 76 80 3), (.diff5 74 76 80 4), (.pin 12 1), (.up 78 [77, 80, 94]), (.up 78 [77, 80, 110]), (.up 78 [77, 94, 110]), (.up 79 [80, 77, 95]), (.up 79 [80, 77, 111]), (.up 79 [77, 95, 111]), (.up 93 [89, 85, 77]), (.up 93 [95, 85, 77]), (.up 93 [85, 77, 125]), (.up 93 [94, 89, 77]), (.up 93 [95, 89, 77]), (.up 93 [89, 77, 125]), (.up 93 [94, 95, 77]), (.up 93 [94, 77, 125]), (.up 93 [95, 77, 125]), (.up 109 [105, 101, 77]), (.up 109 [110, 101, 77]), (.up 109 [111, 101, 77]), (.up 109 [101, 125, 77]), (.up 109 [110, 105, 77]), (.up 109 [111, 105, 77]), (.up 109 [105, 125, 77]), (.up 109 [110, 111, 77]), (.up 109 [110, 125, 77]), (.up 109 [111, 125, 77]), (.up 80 [78, 96, 112]), (.up 94 [90, 86, 78]), (.up 94 [96, 86, 78]), (.up 94 [86, 78, 126]), (.up 110 [106, 102, 78]), (.up 110 [112, 102, 78]), (.up 110 [102, 126, 78]), (.up 110 [112, 106, 78]), (.up 110 [106, 126, 78]), (.up 110 [112, 126, 78]), (.low 95 [96, 93, 91, 87, 79, 127]), (.low 111 [112, 109, 107, 103, 127, 79])] else [(.up 80 [79, 96, 112]), (.up 95 [91, 87, 79]), (.up 95 [96, 87, 79]), (.up 95 [87, 79, 127]), (.up 95 [96, 91, 79]), (.up 95 [91, 79, 127]), (.up 95 [96, 79, 127]), (.up 111 [107, 103, 79]), (.up 111 [112, 103, 79]), (.up 111 [103, 127, 79]), (.up 111 [112, 107, 79]), (.up 111 [107, 127, 79]), (.up 111 [112, 127, 79]), (.low 96 [95, 94, 92, 88, 80, 128]), (.low 112 [111, 110, 108, 104, 128, 80]), (.dbl 15 1), (.up 96 [92, 88, 80]), (.up 96 [95, 88, 80]), (.up 96 [88, 80, 128]), (.up 96 [94, 92, 80]), (.up 96 [95, 92, 80]), (.up 96 [92, 80, 128]), (.up 96 [95, 94, 80]), (.up 96 [94, 80, 128]), (.up 96 [95, 80, 128]), (.cycle [80, 96, 112, 128]), (.up 112 [108, 104, 80]), (.up 112 [110, 104, 80]), (.up 112 [111, 104, 80]), (.up 112 [104, 128, 80]), (.up 112 [110, 108, 80]), (.up 112 [111, 108, 80]), (.up 112 [108, 128, 80]), (.up 112 [111, 110, 80]), (.up 112 [110, 128, 80]), (.up 112 [111, 128, 80]), (.diff3 76 80 96 0), (.diff3 76 80 112 0), (.choose3 80), (.diff3 76 80 96 1), (.diff3 76 80 112 1), (.diff3 76 80 96 2), (.diff3 76 80 112 2), (.diff5 76 80 72 0), (.choose5 80), (.diff5 76 80 72 1), (.diff5 76 80 72 2), (.diff5 76 80 72 3), (.diff5 76 80 72 4), (.low 113 [114, 115, 117, 121, 97, 81]), (.pair 16 1 32 1), (.up 84 [83, 82, 92]), (.up 84 [83, 82, 116]), (.up 82 [84, 86, 90]), (.up 82 [84, 86, 114]), (.up 84 [82, 92, 116]), (.up 82 [86, 90, 114]), (.up 90 [89, 92, 82]), (.up 90 [89, 82, 122]), (.up 90 [92, 82, 122]), (.up 114 [113, 98, 82]), (.up 114 [113, 116, 82]), (.up 114 [113, 122, 82]), (.dbl 18 1)])) else (if page < 82 then (if page < 81 then [(.up 83 [84, 87, 91]), (.up 83 [84, 87, 115]), (.up 84 [83, 88, 92]), (.up 84 [83, 88, 116]), (.cycle [83, 84, 91, 92]), (.up 83 [84, 91, 115]), (.up 84 [83, 92, 116]), (.up 87 [85, 83, 95]), (.up 87 [85, 83, 119]), (.up 87 [88, 83, 95]), (.up 87 [88, 83, 119]), (.cycle [83, 87, 91, 95]), (.up 83 [87, 91, 115]), (.up 87 [83, 95, 119]), (.up 91 [92, 89, 83]), (.up 91 [89, 95, 83]), (.up 91 [89, 83, 123]), (.up 91 [92, 95, 83]), (.up 91 [92, 83, 123]), (.up 91 [95, 83, 123]), (.up 115 [113, 99, 83]), (.up 115 [116, 113, 83]), (.up 115 [113, 119, 83]), (.up 115 [113, 123, 83]), (.low 116 [115, 114, 120, 124, 100, 84]), (.dbl 19 1), (.up 88 [87, 86, 84]), (.up 88 [86, 84, 96]), (.up 88 [86, 84, 120]), (.up 84 [88, 92, 116]), (.up 92 [91, 90, 84]), (.up 92 [90, 96, 84]), (.up 92 [90, 84, 124]), (.up 92 [91, 96, 84]), (.up 92 [91, 84, 124]), (.up 92 [96, 84, 124]), (.cycle [84, 92, 116, 124]), (.up 116 [114, 100, 84]), (.up 116 [115, 100, 84]), (.up 116 [120, 100, 84]), (.up 116 [124, 100, 84]), (.up 116 [114, 120, 84]), (.up 116 [114, 124, 84]), (.up 116 [115, 120, 84]), (.up 116 [115, 124, 84]), (.up 116 [120, 124, 84]), (.choose5 84), (.diff5 92 84 116 0), (.diff5 92 84 116 1), (.diff5 92 84 116 2), (.diff5 92 84 116 3), (.diff5 92 84 116 4), (.up 85 [86, 87, 93]), (.up 85 [86, 87, 117]), (.up 85 [86, 93, 117]), (.up 87 [85, 95, 119]), (.up 117 [113, 101, 85]), (.up 117 [119, 113, 85]), (.up 117 [113, 125, 85]), (.pin 21 1), (.up 88 [87, 86, 96]), (.up 88 [87, 86, 120]), (.up 88 [86, 96, 120]), (.up 94 [93, 90, 86])] else [(.up 94 [96, 90, 86]), (.up 94 [90, 86, 126]), (.up 94 [93, 96, 86]), (.up 94 [93, 86, 126]), (.up 94 [96, 86, 126]), (.up 118 [114, 102, 86]), (.up 118 [117, 102, 86]), (.up 118 [120, 102, 86]), (.up 118 [126, 102, 86]), (.up 118 [120, 114, 86]), (.up 118 [114, 126, 86]), (.up 118 [117, 120, 86]), (.up 118 [117, 126, 86]), (.up 118 [120, 126, 86]), (.low 119 [120, 117, 115, 127, 103, 87]), (.dbl 22 1), (.up 87 [88, 95, 119]), (.up 95 [93, 91, 87]), (.up 95 [96, 91, 87]), (.up 95 [91, 87, 127]), (.up 95 [96, 93, 87]), (.up 95 [93, 87, 127]), (.up 95 [96, 87, 127]), (.cycle [87, 95, 119, 127]), (.up 119 [115, 103, 87]), (.up 119 [117, 103, 87]), (.up 119 [120, 103, 87]), (.up 119 [127, 103, 87]), (.up 119 [120, 115, 87]), (.up 119 [115, 127, 87]), (.up 119 [120, 117, 87]), (.up 119 [117, 127, 87]), (.up 119 [120, 127, 87]), (.low 120 [119, 118, 116, 128, 104, 88]), (.up 96 [95, 92, 88]), (.up 96 [92, 88, 128]), (.up 96 [95, 88, 128]), (.up 120 [116, 104, 88]), (.up 120 [119, 104, 88]), (.up 120 [128, 104, 88]), (.up 120 [119, 116, 88]), (.up 120 [116, 128, 88]), (.up 120 [119, 128, 88]), (.dbl 24 1), (.cycle [89, 90, 91, 92]), (.up 89 [90, 91, 93]), (.up 89 [90, 91, 121]), (.up 90 [89, 92, 122]), (.up 89 [90, 93, 121]), (.up 90 [89, 94, 122]), (.cycle [89, 90, 121, 122]), (.up 91 [92, 89, 95]), (.up 91 [92, 89, 123]), (.up 89 [91, 93, 121]), (.up 91 [89, 95, 123]), (.up 121 [113, 105, 89]), (.up 121 [122, 113, 89]), (.up 121 [123, 113, 89]), (.up 121 [125, 113, 89]), (.dbl 25 1), (.up 92 [91, 90, 96]), (.up 92 [91, 90, 124]), (.up 90 [92, 94, 122]), (.up 92 [90, 96, 124])]) else (if page < 83 then [(.cycle [90, 92, 122, 124]), (.up 122 [114, 106, 90]), (.up 122 [121, 106, 90]), (.up 122 [124, 106, 90]), (.up 122 [126, 106, 90]), (.up 122 [124, 114, 90]), (.up 122 [126, 114, 90]), (.up 122 [121, 124, 90]), (.up 122 [121, 126, 90]), (.up 122 [124, 126, 90]), (.diff3 74 90 122 0), (.choose3 90), (.diff3 74 90 122 1), (.diff3 74 90 122 2), (.choose5 90), (.diff5 92 90 74 1), (.diff5 92 90 74 2), (.low 123 [124, 121, 127, 115, 107, 91]), (.dbl 26 1), (.cycle [91, 92, 95, 96]), (.up 91 [92, 95, 123]), (.up 92 [91, 96, 124]), (.cycle [91, 92, 123, 124]), (.up 95 [96, 93, 91]), (.up 95 [93, 91, 127]), (.up 95 [96, 91, 127]), (.cycle [91, 95, 123, 127]), (.up 123 [115, 107, 91]), (.up 123 [121, 107, 91]), (.up 123 [124, 107, 91]), (.up 123 [127, 107, 91]), (.up 123 [124, 115, 91]), (.up 123 [127, 115, 91]), (.up 123 [124, 121, 91]), (.up 123 [121, 127, 91]), (.up 123 [124, 127, 91]), (.low 124 [123, 122, 128, 116, 108, 92]), (.dbl 27 1), (.up 96 [95, 94, 92]), (.up 96 [94, 92, 128]), (.up 96 [95, 92, 128]), (.cycle [92, 96, 124, 128]), (.up 124 [116, 108, 92]), (.up 124 [122, 108, 92]), (.up 124 [123, 108, 92]), (.up 124 [128, 108, 92]), (.up 124 [122, 116, 92]), (.up 124 [123, 116, 92]), (.up 124 [128, 116, 92]), (.up 124 [123, 122, 92]), (.up 124 [122, 128, 92]), (.up 124 [123, 128, 92]), (.diff5 90 92 84 0), (.choose5 92), (.diff5 90 92 84 1), (.diff5 90 92 84 2), (.diff5 90 92 84 3), (.diff5 90 92 84 4), (.low 125 [126, 127, 121, 117, 109, 93]), (.up 95 [96, 93, 127]), (.up 125 [126, 117, 93]), (.up 125 [127, 117, 93]), (.up 125 [126, 121, 93]), (.up 125 [127, 121, 93])] else [(.up 125 [126, 127, 93]), (.low 126 [125, 128, 122, 118, 110, 94]), (.up 96 [95, 94, 128]), (.up 126 [122, 110, 94]), (.up 126 [125, 110, 94]), (.up 126 [128, 110, 94]), (.up 126 [125, 122, 94]), (.up 126 [128, 122, 94]), (.up 126 [125, 128, 94]), (.low 127 [128, 125, 123, 119, 111, 95]), (.dbl 30 1), (.cycle [95, 96, 127, 128]), (.up 127 [119, 111, 95]), (.up 127 [123, 111, 95]), (.up 127 [125, 111, 95]), (.up 127 [128, 111, 95]), (.up 127 [123, 119, 95]), (.up 127 [125, 119, 95]), (.up 127 [128, 119, 95]), (.up 127 [125, 123, 95]), (.up 127 [128, 123, 95]), (.up 127 [128, 125, 95]), (.dbl 31 1), (.up 128 [120, 112, 96]), (.up 128 [124, 112, 96]), (.up 128 [126, 112, 96]), (.up 128 [127, 112, 96]), (.up 128 [124, 120, 96]), (.up 128 [126, 120, 96]), (.up 128 [127, 120, 96]), (.up 128 [126, 124, 96]), (.up 128 [127, 124, 96]), (.up 128 [127, 126, 96]), (.diff3 80 96 128 0), (.choose3 96), (.diff3 80 96 128 1), (.diff3 80 96 128 2), (.dbl 33 1), (.up 100 [99, 98, 104]), (.up 100 [99, 98, 108]), (.up 100 [99, 98, 116]), (.cycle [98, 100, 102, 104]), (.up 98 [100, 102, 106]), (.up 98 [100, 102, 114]), (.up 100 [98, 104, 108]), (.up 100 [98, 104, 116]), (.cycle [98, 100, 106, 108]), (.up 98 [100, 106, 114]), (.up 100 [98, 108, 116]), (.cycle [98, 100, 114, 116]), (.up 102 [101, 104, 98]), (.up 102 [101, 98, 110]), (.up 102 [101, 98, 118]), (.up 102 [104, 98, 110]), (.up 102 [104, 98, 118]), (.cycle [98, 102, 106, 110]), (.up 98 [102, 106, 114]), (.up 102 [98, 110, 118]), (.up 106 [105, 108, 98]), (.up 106 [105, 110, 98]), (.up 106 [105, 98, 122]), (.up 106 [108, 110, 98]), (.up 106 [108, 98, 122]), (.up 106 [110, 98, 122])]))))) else (if page < 98 then (if page < 91 then (if page < 87 then (if page < 85 then [(.up 114 [113, 116, 98]), (.up 114 [113, 118, 98]), (.up 114 [113, 122, 98]), (.choose3 98), (.diff3 100 98 106 0), (.diff3 100 98 106 1), (.diff3 100 98 106 2), (.choose5 98), (.diff5 100 98 102 0), (.diff5 100 98 106 0), (.diff5 102 98 106 0), (.diff5 100 98 102 1), (.diff5 100 98 106 1), (.diff5 102 98 106 1), (.diff5 100 98 102 2), (.diff5 100 98 106 2), (.diff5 102 98 106 2), (.diff5 100 98 102 3), (.diff5 100 98 106 3), (.diff5 102 98 106 3), (.diff5 100 98 102 4), (.diff5 100 98 106 4), (.diff5 102 98 106 4), (.dbl 34 1), (.cycle [99, 100, 103, 104]), (.up 99 [100, 103, 107]), (.up 99 [100, 103, 115]), (.up 100 [99, 104, 108]), (.up 100 [99, 104, 116]), (.cycle [99, 100, 107, 108]), (.up 99 [100, 107, 115]), (.up 100 [99, 108, 116]), (.cycle [99, 100, 115, 116]), (.up 103 [104, 101, 99]), (.up 103 [101, 99, 111]), (.up 103 [101, 99, 119]), (.up 103 [104, 99, 111]), (.up 103 [104, 99, 119]), (.cycle [99, 103, 107, 111]), (.up 99 [103, 107, 115]), (.up 103 [99, 111, 119]), (.up 107 [108, 105, 99]), (.up 107 [105, 111, 99]), (.up 107 [105, 99, 123]), (.up 107 [108, 111, 99]), (.up 107 [108, 99, 123]), (.up 107 [111, 99, 123]), (.up 115 [116, 113, 99]), (.up 115 [113, 119, 99]), (.up 115 [113, 123, 99]), (.dbl 35 1), (.up 104 [103, 102, 100]), (.up 104 [102, 100, 112]), (.up 104 [102, 100, 120]), (.up 104 [103, 100, 112]), (.up 104 [103, 100, 120]), (.cycle [100, 104, 108, 112]), (.up 100 [104, 108, 116]), (.up 104 [100, 112, 120]), (.cycle [100, 104, 116, 120]), (.up 108 [107, 106, 100]), (.up 108 [106, 112, 100]), (.up 108 [106, 100, 124]), (.up 108 [107, 112, 100])] else (if page < 86 then [(.up 108 [107, 100, 124]), (.up 108 [112, 100, 124]), (.cycle [100, 108, 116, 124]), (.up 116 [114, 120, 100]), (.up 116 [114, 124, 100]), (.up 116 [115, 120, 100]), (.up 116 [115, 124, 100]), (.up 116 [120, 124, 100]), (.diff3 98 100 116 0), (.choose3 100), (.diff3 98 100 116 1), (.diff3 98 100 116 2), (.diff5 98 100 116 0), (.choose5 100), (.diff5 98 100 116 1), (.diff5 98 100 116 2), (.diff5 98 100 116 3), (.diff5 98 100 116 4), (.dbl 36 1), (.cycle [101, 102, 103, 104]), (.up 101 [102, 103, 109]), (.up 101 [102, 103, 117]), (.up 102 [101, 104, 110]), (.up 102 [101, 104, 118]), (.cycle [101, 102, 109, 110]), (.up 101 [102, 109, 117]), (.up 102 [101, 110, 118]), (.up 103 [104, 101, 111]), (.up 103 [104, 101, 119]), (.up 101 [103, 109, 117]), (.up 103 [101, 111, 119]), (.up 117 [118, 113, 101]), (.up 117 [119, 113, 101]), (.up 117 [113, 125, 101]), (.dbl 37 1), (.up 104 [103, 102, 112]), (.up 104 [103, 102, 120]), (.cycle [102, 104, 110, 112]), (.up 102 [104, 110, 118]), (.up 104 [102, 112, 120]), (.up 110 [109, 106, 102]), (.up 110 [112, 106, 102]), (.up 110 [106, 102, 126]), (.up 110 [109, 112, 102]), (.up 110 [109, 102, 126]), (.up 110 [112, 102, 126]), (.up 118 [117, 126, 102]), (.diff5 98 102 110 0), (.choose5 102), (.diff5 104 102 98 1), (.diff5 98 102 110 1), (.diff5 104 102 98 2), (.diff5 98 102 110 2), (.diff5 98 102 110 3), (.diff5 104 102 98 4), (.dbl 38 1), (.cycle [103, 104, 111, 112]), (.up 103 [104, 111, 119]), (.up 104 [103, 112, 120]), (.cycle [103, 104, 119, 120]), (.up 111 [109, 107, 103]), (.up 111 [112, 107, 103]), (.up 111 [107, 103, 127]), (.up 111 [112, 109, 103])] else [(.up 111 [109, 103, 127]), (.up 111 [112, 103, 127]), (.cycle [103, 111, 119, 127]), (.up 119 [120, 115, 103]), (.up 119 [115, 127, 103]), (.up 119 [120, 117, 103]), (.up 119 [117, 127, 103]), (.up 119 [120, 127, 103]), (.dbl 39 1), (.up 112 [110, 108, 104]), (.up 112 [111, 108, 104]), (.up 112 [108, 104, 128]), (.up 112 [111, 110, 104]), (.up 112 [110, 104, 128]), (.up 112 [111, 104, 128]), (.cycle [104, 112, 120, 128]), (.up 120 [118, 116, 104]), (.up 120 [119, 116, 104]), (.up 120 [116, 128, 104]), (.up 120 [119, 118, 104]), (.up 120 [118, 128, 104]), (.up 120 [119, 128, 104]), (.diff5 102 104 72 0), (.choose5 104), (.diff5 102 104 72 2), (.diff5 102 104 72 4), (.dbl 40 1), (.cycle [105, 106, 107, 108]), (.up 105 [106, 107, 109]), (.up 105 [106, 107, 121]), (.up 106 [105, 108, 110]), (.up 106 [105, 108, 122]), (.up 105 [106, 109, 121]), (.up 106 [105, 110, 122]), (.up 107 [108, 105, 111]), (.up 107 [108, 105, 123]), (.up 105 [107, 109, 121]), (.up 107 [105, 111, 123]), (.cycle [105, 107, 121, 123]), (.up 121 [122, 113, 105]), (.up 121 [123, 113, 105]), (.up 121 [125, 113, 105]), (.dbl 41 1), (.up 108 [107, 106, 112]), (.up 108 [107, 106, 124]), (.cycle [106, 108, 110, 112]), (.up 106 [108, 110, 122]), (.up 108 [106, 112, 124]), (.cycle [106, 108, 122, 124]), (.up 110 [109, 112, 106]), (.up 110 [109, 106, 126]), (.up 110 [112, 106, 126]), (.cycle [106, 110, 122, 126]), (.up 122 [124, 114, 106]), (.up 122 [126, 114, 106]), (.up 122 [121, 124, 106]), (.up 122 [121, 126, 106]), (.up 122 [124, 126, 106]), (.diff3 122 106 74 0), (.diff3 110 106 98 0), (.choose3 106), (.diff3 122 106 74 1), (.diff3 110 106 98 1), (.diff3 110 106 98 2)])) else (if page < 89 then (if page < 88 then [(.diff5 98 106 74 0), (.choose5 106), (.diff5 98 106 74 1), (.diff5 98 106 74 2), (.diff5 98 106 74 3), (.diff5 98 106 74 4), (.dbl 42 1), (.cycle [107, 108, 111, 112]), (.up 107 [108, 111, 123]), (.up 108 [107, 112, 124]), (.cycle [107, 108, 123, 124]), (.up 111 [112, 109, 107]), (.up 111 [109, 107, 127]), (.up 111 [112, 107, 127]), (.cycle [107, 111, 123, 127]), (.up 123 [124, 115, 107]), (.up 123 [127, 115, 107]), (.up 123 [124, 121, 107]), (.up 123 [121, 127, 107]), (.up 123 [124, 127, 107]), (.dbl 43 1), (.up 112 [111, 110, 108]), (.up 112 [110, 108, 128]), (.up 112 [111, 108, 128]), (.cycle [108, 112, 124, 128]), (.up 124 [122, 116, 108]), (.up 124 [123, 116, 108]), (.up 124 [128, 116, 108]), (.up 124 [123, 122, 108]), (.up 124 [122, 128, 108]), (.up 124 [123, 128, 108]), (.up 110 [109, 112, 126]), (.up 111 [112, 109, 127]), (.up 125 [126, 117, 109]), (.up 125 [127, 117, 109]), (.up 125 [126, 121, 109]), (.up 125 [127, 121, 109]), (.up 125 [126, 127, 109]), (.dbl 45 1), (.up 112 [111, 110, 128]), (.cycle [110, 112, 126, 128]), (.up 126 [122, 118, 110]), (.up 126 [125, 118, 110]), (.up 126 [128, 118, 110]), (.up 126 [125, 122, 110]), (.up 126 [128, 122, 110]), (.up 126 [125, 128, 110]), (.choose3 110), (.diff3 106 110 126 1), (.diff3 106 110 126 2), (.choose5 110), (.diff5 102 110 126 1), (.diff5 102 110 126 2), (.diff5 102 110 126 4), (.dbl 46 1), (.cycle [111, 112, 127, 128]), (.up 127 [123, 119, 111]), (.up 127 [125, 119, 111]), (.up 127 [128, 119, 111]), (.up 127 [125, 123, 111]), (.up 127 [128, 123, 111]), (.up 127 [128, 125, 111]), (.dbl 47 1), (.up 128 [124, 120, 112])] else [(.up 128 [126, 120, 112]), (.up 128 [127, 120, 112]), (.up 128 [126, 124, 112]), (.up 128 [127, 124, 112]), (.up 128 [127, 126, 112]), (.diff3 128 112 80 0), (.choose3 112), (.diff3 128 112 80 1), (.diff3 128 112 80 2), (.pin 48 1), (.up 114 [113, 116, 118]), (.up 114 [113, 116, 122]), (.up 114 [113, 118, 122]), (.up 115 [116, 113, 119]), (.up 115 [116, 113, 123]), (.up 115 [113, 119, 123]), (.up 117 [118, 119, 113]), (.up 117 [118, 113, 125]), (.up 117 [119, 113, 125]), (.up 121 [122, 123, 113]), (.up 121 [122, 125, 113]), (.up 121 [123, 125, 113]), (.up 116 [114, 120, 124]), (.up 122 [124, 126, 114]), (.up 116 [115, 120, 124]), (.up 119 [120, 115, 127]), (.up 123 [124, 127, 115]), (.dbl 51 1), (.up 120 [119, 118, 116]), (.up 120 [118, 116, 128]), (.up 120 [119, 116, 128]), (.cycle [116, 120, 124, 128]), (.up 124 [123, 122, 116]), (.up 124 [122, 128, 116]), (.up 124 [123, 128, 116]), (.diff3 120 116 100 0), (.choose3 116), (.diff3 120 116 100 1), (.diff3 120 116 100 2), (.diff5 124 116 100 0), (.choose5 116), (.diff5 100 116 84 1), (.diff5 124 116 100 1), (.diff5 100 116 84 2), (.diff5 124 116 100 2), (.diff5 100 116 84 3), (.diff5 124 116 100 3), (.diff5 100 116 84 4), (.diff5 124 116 100 4), (.up 119 [120, 117, 127]), (.up 125 [126, 127, 117]), (.up 120 [119, 118, 128]), (.up 126 [125, 122, 118]), (.up 126 [128, 122, 118]), (.up 126 [125, 128, 118]), (.dbl 54 1), (.cycle [119, 120, 127, 128]), (.up 127 [125, 123, 119]), (.up 127 [128, 123, 119]), (.up 127 [128, 125, 119]), (.dbl 55 1), (.up 128 [126, 124, 120]), (.up 128 [127, 124, 120]), (.up 128 [127, 126, 120])]) else (if page < 90 then [(.choose3 120), (.diff3 116 120 128 2), (.up 122 [121, 124, 126]), (.up 123 [124, 121, 127]), (.up 125 [126, 127, 121]), (.dbl 57 1), (.up 124 [123, 122, 128]), (.cycle [122, 124, 126, 128]), (.up 126 [125, 128, 122]), (.diff3 126 122 106 0), (.choose3 122), (.diff3 126 122 90 1), (.diff3 126 122 106 1), (.diff3 126 122 90 2), (.diff3 126 122 106 2), (.dbl 58 1), (.cycle [123, 124, 127, 128]), (.up 127 [128, 125, 123]), (.dbl 59 1), (.up 128 [127, 126, 124]), (.diff5 128 124 116 0), (.choose5 124), (.diff5 128 124 116 1), (.diff5 128 124 116 2), (.diff5 128 124 116 3), (.diff5 128 124 116 4), (.dbl 60 1), (.cycle [125, 126, 127, 128]), (.dbl 61 1), (.diff3 128 126 110 0), (.diff3 128 126 122 0), (.choose3 126), (.diff3 128 126 110 1), (.diff3 128 126 122 1), (.diff3 128 126 110 2), (.diff3 128 126 122 2), (.diff5 128 126 110 0), (.choose5 126), (.diff5 128 126 110 1), (.diff5 128 126 110 2), (.diff5 128 126 110 3), (.diff5 128 126 110 4), (.dbl 62 1), (.dbl 63 1), (.diff3 126 128 96 0), (.diff3 126 128 112 0), (.diff3 126 128 120 0), (.choose3 128), (.diff3 126 128 96 1), (.diff3 126 128 112 1), (.diff3 126 128 120 1), (.diff3 126 128 96 2), (.diff3 126 128 112 2), (.diff3 126 128 120 2), (.diff5 126 128 124 0), (.choose5 128), (.diff5 126 128 124 1), (.diff5 126 128 124 2), (.diff5 126 128 124 3), (.diff5 126 128 124 4), (.endpt 3 0), (.endpt 5 0), (.endpt 6 0), (.endpt 9 0)] else [(.endpt 10 0), (.endpt 12 0), (.endpt 15 0), (.endpt 17 0), (.endpt 18 0), (.endpt 20 0), (.endpt 24 0), (.endpt 27 0), (.endpt 30 0), (.endpt 33 0), (.endpt 34 0), (.endpt 36 0), (.endpt 39 0), (.endpt 40 0), (.endpt 43 0), (.endpt 45 0), (.endpt 46 0), (.endpt 48 0), (.endpt 51 0), (.endpt 54 0), (.endpt 57 0), (.endpt 58 0), (.endpt 60 0), (.endpt 63 0), (.endpt 7 1), (.endpt 11 1), (.endpt 13 1), (.endpt 14 1), (.endpt 19 1), (.endpt 21 1), (.endpt 22 1), (.endpt 25 1), (.endpt 26 1), (.endpt 28 1), (.endpt 31 1), (.endpt 35 1), (.endpt 37 1), (.endpt 38 1), (.endpt 41 1), (.endpt 42 1), (.endpt 44 1), (.endpt 47 1), (.endpt 49 1), (.endpt 52 1), (.endpt 55 1), (.endpt 59 1), (.endpt 61 1), (.endpt 62 1), (.endpt 7 2), (.endpt 11 2), (.endpt 14 2), (.endpt 19 2), (.endpt 21 2), (.endpt 22 2), (.endpt 25 2), (.endpt 26 2), (.endpt 28 2), (.endpt 31 2), (.endpt 35 2), (.endpt 37 2), (.endpt 38 2), (.endpt 41 2), (.endpt 42 2), (.endpt 47 2)]))) else (if page < 94 then (if page < 92 then [(.endpt 55 2), (.endpt 59 2), (.endpt 61 2), (.endpt 62 2), (.endpt 5 3), (.endpt 6 3), (.endpt 9 3), (.endpt 10 3), (.endpt 12 3), (.endpt 15 3), (.endpt 18 3), (.endpt 20 3), (.endpt 24 3), (.endpt 33 3), (.endpt 34 3), (.endpt 40 3), (.endpt 45 3), (.endpt 46 3), (.endpt 48 3), (.endpt 51 3), (.endpt 58 3), (.endpt 60 3), (.endpt 9 5), (.endpt 12 5), (.endpt 15 5), (.endpt 48 5), (.endpt 60 5), (.endpt 9 6), (.endpt 10 6), (.endpt 12 6), (.endpt 15 6), (.endpt 18 6), (.endpt 20 6), (.endpt 24 6), (.endpt 27 6), (.endpt 30 6), (.endpt 33 6), (.endpt 34 6), (.endpt 36 6), (.endpt 39 6), (.endpt 40 6), (.endpt 43 6), (.endpt 45 6), (.endpt 46 6), (.endpt 48 6), (.endpt 51 6), (.endpt 54 6), (.endpt 57 6), (.endpt 60 6), (.endpt 11 7), (.endpt 13 7), (.endpt 14 7), (.endpt 19 7), (.endpt 21 7), (.endpt 22 7), (.endpt 25 7), (.endpt 26 7), (.endpt 28 7), (.endpt 31 7), (.endpt 35 7), (.endpt 37 7), (.endpt 38 7), (.endpt 41 7), (.endpt 42 7)] else (if page < 93 then [(.endpt 44 7), (.endpt 47 7), (.endpt 49 7), (.endpt 50 7), (.endpt 52 7), (.endpt 55 7), (.endpt 56 7), (.endpt 59 7), (.endpt 61 7), (.endpt 62 7), (.endpt 10 9), (.endpt 12 9), (.endpt 15 9), (.endpt 17 9), (.endpt 18 9), (.endpt 20 9), (.endpt 24 9), (.endpt 27 9), (.endpt 30 9), (.endpt 33 9), (.endpt 34 9), (.endpt 36 9), (.endpt 39 9), (.endpt 40 9), (.endpt 43 9), (.endpt 45 9), (.endpt 46 9), (.endpt 48 9), (.endpt 54 9), (.endpt 57 9), (.endpt 58 9), (.endpt 60 9), (.endpt 12 10), (.endpt 15 10), (.endpt 18 10), (.endpt 20 10), (.endpt 24 10), (.endpt 27 10), (.endpt 30 10), (.endpt 33 10), (.endpt 34 10), (.endpt 36 10), (.endpt 39 10), (.endpt 40 10), (.endpt 43 10), (.endpt 45 10), (.endpt 46 10), (.endpt 48 10), (.endpt 51 10), (.endpt 54 10), (.endpt 57 10), (.endpt 58 10), (.endpt 13 11), (.endpt 14 11), (.endpt 19 11), (.endpt 21 11), (.endpt 22 11), (.endpt 25 11), (.endpt 26 11), (.endpt 28 11), (.endpt 31 11), (.endpt 35 11), (.endpt 37 11), (.endpt 38 11)] else [(.endpt 41 11), (.endpt 42 11), (.endpt 44 11), (.endpt 47 11), (.endpt 49 11), (.endpt 50 11), (.endpt 52 11), (.endpt 55 11), (.endpt 56 11), (.endpt 59 11), (.endpt 61 11), (.endpt 62 11), (.endpt 15 12), (.endpt 17 12), (.endpt 18 12), (.endpt 20 12), (.endpt 24 12), (.endpt 27 12), (.endpt 29 12), (.endpt 30 12), (.endpt 33 12), (.endpt 34 12), (.endpt 36 12), (.endpt 39 12), (.endpt 40 12), (.endpt 43 12), (.endpt 45 12), (.endpt 46 12), (.endpt 48 12), (.endpt 51 12), (.endpt 54 12), (.endpt 57 12), (.endpt 58 12), (.endpt 60 12), (.endpt 63 12), (.endpt 19 13), (.endpt 21 13), (.endpt 22 13), (.endpt 25 13), (.endpt 26 13), (.endpt 31 13), (.endpt 35 13), (.endpt 37 13), (.endpt 38 13), (.endpt 41 13), (.endpt 47 13), (.endpt 55 13), (.endpt 59 13), (.endpt 61 13), (.endpt 19 14), (.endpt 22 14), (.endpt 25 14), (.endpt 31 14), (.endpt 37 14), (.endpt 38 14), (.endpt 47 14), (.endpt 55 14), (.endpt 59 14), (.endpt 62 14), (.endpt 18 15), (.endpt 20 15), (.endpt 24 15), (.endpt 27 15), (.endpt 29 15)])) else (if page < 96 then (if page < 95 then [(.endpt 30 15), (.endpt 33 15), (.endpt 34 15), (.endpt 40 15), (.endpt 45 15), (.endpt 46 15), (.endpt 48 15), (.endpt 58 15), (.endpt 63 15), (.endpt 46 17), (.endpt 48 17), (.endpt 20 18), (.endpt 24 18), (.endpt 27 18), (.endpt 30 18), (.endpt 33 18), (.endpt 34 18), (.endpt 36 18), (.endpt 39 18), (.endpt 43 18), (.endpt 45 18), (.endpt 48 18), (.endpt 51 18), (.endpt 54 18), (.endpt 57 18), (.endpt 58 18), (.endpt 60 18), (.endpt 21 19), (.endpt 22 19), (.endpt 25 19), (.endpt 26 19), (.endpt 28 19), (.endpt 31 19), (.endpt 35 19), (.endpt 37 19), (.endpt 38 19), (.endpt 41 19), (.endpt 42 19), (.endpt 44 19), (.endpt 47 19), (.endpt 49 19), (.endpt 50 19), (.endpt 52 19), (.endpt 55 19), (.endpt 56 19), (.endpt 59 19), (.endpt 61 19), (.endpt 62 19), (.endpt 24 20), (.endpt 27 20), (.endpt 30 20), (.endpt 33 20), (.endpt 36 20), (.endpt 43 20), (.endpt 45 20), (.endpt 48 20), (.endpt 51 20), (.endpt 54 20), (.endpt 57 20), (.endpt 58 20), (.endpt 60 20), (.endpt 22 21), (.endpt 25 21), (.endpt 26 21)] else [(.endpt 28 21), (.endpt 31 21), (.endpt 35 21), (.endpt 37 21), (.endpt 38 21), (.endpt 41 21), (.endpt 42 21), (.endpt 47 21), (.endpt 50 21), (.endpt 52 21), (.endpt 55 21), (.endpt 59 21), (.endpt 61 21), (.endpt 62 21), (.endpt 25 22), (.endpt 26 22), (.endpt 28 22), (.endpt 31 22), (.endpt 35 22), (.endpt 37 22), (.endpt 38 22), (.endpt 41 22), (.endpt 42 22), (.endpt 47 22), (.endpt 49 22), (.endpt 50 22), (.endpt 52 22), (.endpt 55 22), (.endpt 59 22), (.endpt 61 22), (.endpt 62 22), (.endpt 27 24), (.endpt 30 24), (.endpt 33 24), (.endpt 34 24), (.endpt 39 24), (.endpt 40 24), (.endpt 43 24), (.endpt 45 24), (.endpt 46 24), (.endpt 48 24), (.endpt 51 24), (.endpt 57 24), (.endpt 58 24), (.endpt 60 24), (.endpt 63 24), (.endpt 26 25), (.endpt 28 25), (.endpt 31 25), (.endpt 35 25), (.endpt 37 25), (.endpt 38 25), (.endpt 41 25), (.endpt 42 25), (.endpt 47 25), (.endpt 49 25), (.endpt 52 25), (.endpt 55 25), (.endpt 56 25), (.endpt 59 25), (.endpt 61 25), (.endpt 62 25), (.endpt 28 26), (.endpt 31 26)]) else (if page < 97 then [(.endpt 35 26), (.endpt 37 26), (.endpt 38 26), (.endpt 41 26), (.endpt 42 26), (.endpt 47 26), (.endpt 50 26), (.endpt 52 26), (.endpt 55 26), (.endpt 56 26), (.endpt 59 26), (.endpt 61 26), (.endpt 62 26), (.endpt 30 27), (.endpt 36 27), (.endpt 40 27), (.endpt 43 27), (.endpt 46 27), (.endpt 48 27), (.endpt 51 27), (.endpt 58 27), (.endpt 60 27), (.endpt 31 28), (.endpt 35 28), (.endpt 37 28), (.endpt 38 28), (.endpt 41 28), (.endpt 42 28), (.endpt 47 28), (.endpt 52 28), (.endpt 55 28), (.endpt 56 28), (.endpt 59 28), (.endpt 61 28), (.endpt 62 28), (.endpt 48 29), (.endpt 60 29), (.endpt 33 30), (.endpt 39 30), (.endpt 40 30), (.endpt 43 30), (.endpt 46 30), (.endpt 48 30), (.endpt 51 30), (.endpt 54 30), (.endpt 57 30), (.endpt 58 30), (.endpt 63 30), (.endpt 35 31), (.endpt 37 31), (.endpt 38 31), (.endpt 41 31), (.endpt 42 31), (.endpt 44 31), (.endpt 47 31), (.endpt 49 31), (.endpt 50 31), (.endpt 52 31), (.endpt 55 31), (.endpt 56 31), (.endpt 59 31), (.endpt 61 31), (.endpt 62 31), (.endpt 34 33)] else [(.endpt 36 33), (.endpt 39 33), (.endpt 40 33), (.endpt 43 33), (.endpt 45 33), (.endpt 46 33), (.endpt 48 33), (.endpt 51 33), (.endpt 54 33), (.endpt 57 33), (.endpt 58 33), (.endpt 60 33), (.endpt 36 34), (.endpt 39 34), (.endpt 40 34), (.endpt 43 34), (.endpt 45 34), (.endpt 46 34), (.endpt 48 34), (.endpt 51 34), (.endpt 54 34), (.endpt 57 34), (.endpt 58 34), (.endpt 37 35), (.endpt 38 35), (.endpt 41 35), (.endpt 42 35), (.endpt 44 35), (.endpt 47 35), (.endpt 49 35), (.endpt 50 35), (.endpt 52 35), (.endpt 55 35), (.endpt 59 35), (.endpt 61 35), (.endpt 62 35), (.endpt 39 36), (.endpt 40 36), (.endpt 43 36), (.endpt 45 36), (.endpt 46 36), (.endpt 48 36), (.endpt 51 36), (.endpt 54 36), (.endpt 57 36), (.endpt 58 36), (.endpt 60 36), (.endpt 63 36), (.endpt 38 37), (.endpt 41 37), (.endpt 42 37), (.endpt 44 37), (.endpt 47 37), (.endpt 49 37), (.endpt 52 37), (.endpt 55 37), (.endpt 59 37), (.endpt 61 37), (.endpt 62 37), (.endpt 41 38), (.endpt 42 38), (.endpt 44 38), (.endpt 47 38), (.endpt 52 38)])))) else (if page < 105 then (if page < 101 then (if page < 99 then [(.endpt 55 38), (.endpt 59 38), (.endpt 61 38), (.endpt 62 38), (.endpt 43 39), (.endpt 45 39), (.endpt 46 39), (.endpt 48 39), (.endpt 51 39), (.endpt 53 39), (.endpt 54 39), (.endpt 58 39), (.endpt 60 39), (.endpt 46 40), (.endpt 48 40), (.endpt 54 40), (.endpt 58 40), (.endpt 60 40), (.endpt 42 41), (.endpt 44 41), (.endpt 47 41), (.endpt 49 41), (.endpt 52 41), (.endpt 55 41), (.endpt 56 41), (.endpt 59 41), (.endpt 61 41), (.endpt 62 41), (.endpt 44 42), (.endpt 47 42), (.endpt 55 42), (.endpt 56 42), (.endpt 59 42), (.endpt 61 42), (.endpt 62 42), (.endpt 45 43), (.endpt 46 43), (.endpt 48 43), (.endpt 51 43), (.endpt 54 43), (.endpt 57 43), (.endpt 58 43), (.endpt 60 43), (.endpt 63 43), (.endpt 47 44), (.endpt 52 44), (.endpt 55 44), (.endpt 59 44), (.endpt 61 44), (.endpt 62 44), (.endpt 46 45), (.endpt 48 45), (.endpt 54 45), (.endpt 57 45), (.endpt 58 45), (.endpt 60 45), (.endpt 63 45), (.endpt 48 46), (.endpt 51 46), (.endpt 54 46), (.endpt 57 46), (.endpt 58 46), (.endpt 60 46), (.endpt 49 47)] else (if page < 100 then [(.endpt 50 47), (.endpt 52 47), (.endpt 55 47), (.endpt 56 47), (.endpt 59 47), (.endpt 61 47), (.endpt 62 47), (.endpt 51 48), (.endpt 53 48), (.endpt 54 48), (.endpt 57 48), (.endpt 58 48), (.endpt 60 48), (.endpt 63 48), (.endpt 55 49), (.endpt 59 49), (.endpt 61 49), (.endpt 55 50), (.endpt 59 50), (.endpt 62 50), (.endpt 54 51), (.endpt 57 51), (.endpt 58 51), (.endpt 55 52), (.endpt 59 52), (.endpt 61 52), (.endpt 62 52), (.endpt 58 54), (.endpt 60 54), (.endpt 63 54), (.endpt 56 55), (.endpt 59 55), (.endpt 61 55), (.endpt 62 55), (.endpt 59 56), (.endpt 61 56), (.endpt 62 56), (.endpt 58 57), (.endpt 60 57), (.endpt 60 58), (.endpt 61 59), (.endpt 62 59), (.endpt 62 61), (.extra 63 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62]), (.extra 62 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 63]), (.extra 61 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 62, 63]), (.extra 60 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 61, 62, 63]), (.extra 59 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 60, 61, 62, 63]), (.extra 58 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 59, 60, 61, 62, 63]), (.extra 57 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 58, 59, 60, 61, 62, 63]), (.extra 55 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 57, 58, 59, 60, 61, 62, 63]), (.extra 54 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 51 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 47 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 46 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 45 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 43 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 42 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 41 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 40 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 39 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 38 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 37 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 36 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63])] else [(.extra 35 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 34 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 33 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 31 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 30 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 27 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 26 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 25 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 24 [3, 6, 7, 9, 10, 11, 15, 18, 19, 22, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 22 [3, 6, 7, 9, 10, 11, 15, 18, 19, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 19 [3, 6, 7, 9, 10, 11, 15, 18, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 18 [3, 6, 7, 9, 10, 11, 15, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 11 [3, 6, 7, 9, 10, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 10 [3, 6, 7, 9, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 9 [3, 6, 7, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 7 [3, 6, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 6 [3, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.extra 3 [6, 7, 9, 10, 11, 15, 18, 19, 22, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 51, 54, 55, 57, 58, 59, 60, 61, 62, 63]), (.firstc true 0 1), (.incc true 1 2 2), (.firstc true 1 2), (.firstc false 1 3), (.incc true 2 2 4), (.incc true 2 3 4), (.firstc true 2 4), (.incc false 2 2 5), (.firstc false 2 5), (.incc false 3 2 6), (.incc false 3 3 6), (.firstc false 3 6), (.incc true 3 2 7), (.incc true 3 3 7), (.incc true 4 2 8), (.incc true 4 3 8), (.incc true 4 4 8), (.firstc true 4 8), (.incc false 4 2 9), (.incc false 4 3 9), (.firstc false 4 9), (.incc false 5 2 10), (.incc false 5 3 10), (.incc false 5 4 10), (.firstc false 5 10), (.incc true 5 3 11), (.incc true 5 4 11), (.incc true 6 2 13), (.incc true 6 3 13), (.incc true 6 4 13), (.incc true 6 5 13), (.incc true 7 2 14), (.incc true 7 3 14), (.incc true 7 4 14), (.incc true 7 5 14), (.incc true 7 6 14), (.incc false 7 2 15), (.incc false 7 3 15), (.incc false 7 4 15), (.firstc false 7 15), (.incc true 8 3 16), (.incc true 8 4 16), (.incc true 8 5 16), (.incc true 8 6 16), (.incc true 8 7 16), (.incc false 8 2 17)])) else (if page < 103 then (if page < 102 then [(.incc false 8 3 17), (.incc false 8 4 17), (.incc false 8 5 17), (.firstc false 8 17), (.incc false 9 3 18), (.incc false 9 4 18), (.incc false 9 5 18), (.incc false 9 6 18), (.incc true 9 4 19), (.incc true 9 5 19), (.incc true 9 6 19), (.incc true 9 7 19), (.incc false 10 2 20), (.incc false 10 3 20), (.incc false 10 4 20), (.incc false 10 5 20), (.incc false 10 6 20), (.firstc false 10 20), (.incc true 11 4 22), (.incc true 11 5 22), (.incc true 11 6 22), (.incc true 11 7 22), (.incc false 11 2 23), (.incc false 11 3 23), (.incc false 11 4 23), (.incc false 11 5 23), (.incc false 11 6 23), (.incc false 11 7 23), (.incc false 12 3 24), (.incc false 12 4 24), (.incc false 12 5 24), (.incc false 12 6 24), (.incc true 12 4 25), (.incc true 12 5 25), (.incc true 12 6 25), (.incc true 12 7 25), (.incc true 13 4 26), (.incc true 13 5 26), (.incc true 13 6 26), (.incc true 13 7 26), (.incc true 13 8 26), (.incc false 13 3 27), (.incc false 13 4 27), (.incc false 13 5 27), (.incc false 13 6 27), (.incc false 13 7 27), (.incc true 14 4 28), (.incc true 14 5 28), (.incc true 14 6 28), (.incc true 14 7 28), (.incc true 14 8 28), (.incc false 14 3 29), (.incc false 14 4 29), (.incc false 14 5 29), (.incc false 14 6 29), (.incc false 14 7 29), (.incc false 14 8 29), (.incc false 15 4 30), (.incc false 15 5 30), (.incc false 15 6 30), (.incc false 15 7 30), (.incc false 15 8 30), (.incc true 15 5 31), (.incc true 15 6 31)] else [(.incc true 15 7 31), (.incc true 16 5 32), (.incc true 16 6 32), (.incc true 16 7 32), (.incc true 16 8 32), (.incc false 16 4 33), (.incc false 16 5 33), (.incc false 16 6 33), (.incc false 16 7 33), (.incc false 16 8 33), (.incc false 17 5 34), (.incc false 17 6 34), (.incc false 17 7 34), (.incc false 17 8 34), (.incc true 17 6 35), (.incc true 17 7 35), (.incc true 17 8 35), (.incc false 18 4 36), (.incc false 18 5 36), (.incc false 18 6 36), (.incc false 18 7 36), (.incc false 18 8 36), (.incc true 18 6 37), (.incc true 18 7 37), (.incc true 18 8 37), (.incc true 19 6 38), (.incc true 19 7 38), (.incc true 19 8 38), (.incc false 19 5 39), (.incc false 19 6 39), (.incc false 19 7 39), (.incc false 19 8 39), (.incc false 19 9 39), (.incc false 20 5 40), (.incc false 20 6 40), (.incc false 20 7 40), (.incc false 20 8 40), (.incc false 20 9 40), (.incc true 20 6 41), (.incc true 20 7 41), (.incc true 20 8 41), (.incc true 21 6 42), (.incc true 21 7 42), (.incc true 21 8 42), (.incc false 21 5 43), (.incc false 21 6 43), (.incc false 21 7 43), (.incc false 21 8 43), (.incc false 21 9 43), (.incc false 21 10 43), (.incc true 22 6 44), (.incc true 22 7 44), (.incc true 22 8 44), (.incc false 22 6 45), (.incc false 22 7 45), (.incc false 22 8 45), (.incc false 22 9 45), (.incc false 23 7 46), (.incc false 23 8 46), (.incc false 23 9 46), (.incc true 23 7 47), (.incc true 23 8 47), (.incc true 24 7 49), (.incc true 24 8 49)]) else (if page < 104 then [(.incc true 24 9 49), (.incc true 25 7 50), (.incc true 25 8 50), (.incc true 25 9 50), (.incc true 25 10 50), (.incc false 25 7 51), (.incc false 25 8 51), (.incc false 25 9 51), (.incc false 25 10 51), (.incc true 26 8 52), (.incc true 26 9 52), (.incc true 26 10 52), (.incc false 26 6 53), (.incc false 26 7 53), (.incc false 26 8 53), (.incc false 26 9 53), (.incc false 26 10 53), (.incc false 27 7 54), (.incc false 27 8 54), (.incc false 27 9 54), (.incc false 27 10 54), (.incc true 27 8 55), (.incc true 27 9 55), (.incc true 27 10 55), (.incc true 28 9 56), (.incc true 28 10 56), (.incc false 28 8 57), (.incc false 28 9 57), (.incc false 28 10 57), (.incc false 29 9 58), (.incc false 29 10 58), (.incc true 29 10 59), (.incc false 30 9 60), (.incc false 30 10 60), (.incc true 30 10 61), (.incc true 31 10 62), (.incc false 31 10 63), (.stayc false 2 1), (.stayc false 3 1), (.stayc false 3 2), (.stayc false 4 1), (.stayc false 4 2), (.stayc false 4 3), (.stayc false 5 1), (.stayc false 5 2), (.stayc false 5 3), (.stayc false 6 1), (.stayc false 6 2), (.stayc false 6 3), (.stayc false 6 4), (.stayc false 7 1), (.stayc false 7 2), (.stayc false 7 3), (.stayc false 7 4), (.stayc false 8 1), (.stayc false 8 2), (.stayc false 8 3), (.stayc false 8 4), (.stayc false 9 1), (.stayc false 9 2), (.stayc false 9 3), (.stayc false 9 4), (.stayc false 9 5), (.stayc false 10 1)] else [(.stayc false 10 2), (.stayc false 10 3), (.stayc false 10 4), (.stayc false 10 5), (.stayc false 10 6), (.stayc false 11 2), (.stayc false 11 3), (.stayc false 11 4), (.stayc false 11 5), (.stayc false 11 6), (.stayc false 12 2), (.stayc false 12 3), (.stayc false 12 4), (.stayc false 12 5), (.stayc false 12 6), (.stayc false 12 7), (.stayc false 13 2), (.stayc false 13 3), (.stayc false 13 4), (.stayc false 13 5), (.stayc false 13 6), (.stayc false 13 7), (.stayc false 14 3), (.stayc false 14 4), (.stayc false 14 5), (.stayc false 14 6), (.stayc false 14 7), (.stayc false 15 3), (.stayc false 15 4), (.stayc false 15 5), (.stayc false 15 6), (.stayc false 15 7), (.stayc false 15 8), (.stayc false 16 3), (.stayc false 16 4), (.stayc false 16 5), (.stayc false 16 6), (.stayc false 16 7), (.stayc false 16 8), (.stayc false 17 3), (.stayc false 17 4), (.stayc false 17 5), (.stayc false 17 6), (.stayc false 17 7), (.stayc false 17 8), (.stayc false 18 4), (.stayc false 18 5), (.stayc false 18 6), (.stayc false 18 7), (.stayc false 18 8), (.stayc false 19 4), (.stayc false 19 5), (.stayc false 19 6), (.stayc false 19 7), (.stayc false 19 8), (.stayc false 20 4), (.stayc false 20 5), (.stayc false 20 6), (.stayc false 20 7), (.stayc false 20 8), (.stayc false 20 9), (.stayc false 21 5), (.stayc false 21 6), (.stayc false 21 7)]))) else (if page < 109 then (if page < 107 then (if page < 106 then [(.stayc false 21 8), (.stayc false 21 9), (.stayc false 22 5), (.stayc false 22 6), (.stayc false 22 7), (.stayc false 22 8), (.stayc false 22 9), (.stayc false 22 10), (.stayc false 23 5), (.stayc false 23 6), (.stayc false 23 7), (.stayc false 23 8), (.stayc false 23 9), (.stayc false 23 10), (.stayc false 24 5), (.stayc false 24 6), (.stayc false 24 7), (.stayc false 24 8), (.stayc false 24 9), (.stayc false 24 10), (.stayc false 25 5), (.stayc false 25 6), (.stayc false 25 7), (.stayc false 25 8), (.stayc false 25 9), (.stayc false 25 10), (.stayc false 26 7), (.stayc false 26 8), (.stayc false 26 9), (.stayc false 26 10), (.stayc false 27 8), (.stayc false 27 9), (.stayc false 27 10), (.stayc false 28 8), (.stayc false 28 9), (.stayc false 28 10), (.stayc false 29 8), (.stayc false 29 9), (.stayc false 29 10), (.stayc false 30 9), (.stayc false 30 10), (.stayc false 31 10), (.capc false), (.stayc true 1 1), (.stayc true 2 1), (.stayc true 2 2), (.stayc true 3 1), (.stayc true 3 2), (.stayc true 3 3), (.stayc true 4 1), (.stayc true 4 2), (.stayc true 4 3), (.stayc true 5 1), (.stayc true 5 2), (.stayc true 5 3), (.stayc true 5 4), (.stayc true 6 1), (.stayc true 6 2), (.stayc true 6 3), (.stayc true 6 4), (.stayc true 7 2), (.stayc true 7 3), (.stayc true 7 4), (.stayc true 7 5)] else [(.stayc true 8 3), (.stayc true 8 4), (.stayc true 8 5), (.stayc true 8 6), (.stayc true 9 3), (.stayc true 9 4), (.stayc true 9 5), (.stayc true 9 6), (.stayc true 9 7), (.stayc true 10 3), (.stayc true 10 4), (.stayc true 10 5), (.stayc true 10 6), (.stayc true 10 7), (.stayc true 11 3), (.stayc true 11 4), (.stayc true 11 5), (.stayc true 11 6), (.stayc true 11 7), (.stayc true 12 3), (.stayc true 12 4), (.stayc true 12 5), (.stayc true 12 6), (.stayc true 12 7), (.stayc true 13 3), (.stayc true 13 4), (.stayc true 13 5), (.stayc true 13 6), (.stayc true 13 7), (.stayc true 14 4), (.stayc true 14 5), (.stayc true 14 6), (.stayc true 14 7), (.stayc true 14 8), (.stayc true 15 4), (.stayc true 15 5), (.stayc true 15 6), (.stayc true 15 7), (.stayc true 15 8), (.stayc true 16 5), (.stayc true 16 6), (.stayc true 16 7), (.stayc true 16 8), (.stayc true 17 5), (.stayc true 17 6), (.stayc true 17 7), (.stayc true 17 8), (.stayc true 18 5), (.stayc true 18 6), (.stayc true 18 7), (.stayc true 18 8), (.stayc true 19 5), (.stayc true 19 6), (.stayc true 19 7), (.stayc true 19 8), (.stayc true 20 5), (.stayc true 20 6), (.stayc true 20 7), (.stayc true 20 8), (.stayc true 21 5), (.stayc true 21 6), (.stayc true 21 7), (.stayc true 21 8), (.stayc true 22 6)]) else (if page < 108 then [(.stayc true 22 7), (.stayc true 22 8), (.stayc true 23 6), (.stayc true 23 7), (.stayc true 23 8), (.stayc true 24 6), (.stayc true 24 7), (.stayc true 24 8), (.stayc true 25 7), (.stayc true 25 8), (.stayc true 25 9), (.stayc true 26 7), (.stayc true 26 8), (.stayc true 26 9), (.stayc true 26 10), (.stayc true 27 8), (.stayc true 27 9), (.stayc true 27 10), (.stayc true 28 9), (.stayc true 28 10), (.stayc true 29 9), (.stayc true 29 10), (.stayc true 30 9), (.stayc true 30 10), (.stayc true 31 10), (.capc true), (.adj3 74 76 0 0), (.adj3 74 90 0 0), (.adj3 76 80 0 0), (.adj3 80 96 0 0), (.adj3 80 112 0 0), (.adj3 96 128 0 0), (.adj3 98 100 0 0), (.adj3 98 106 0 0), (.adj3 100 116 0 0), (.adj3 106 110 0 0), (.adj3 106 122 0 0), (.adj3 110 126 0 0), (.adj3 112 128 0 0), (.adj3 116 120 0 0), (.adj3 122 126 0 0), (.adj3 126 128 0 0), (.adj3 74 76 1 1), (.adj3 74 90 1 1), (.adj3 74 106 1 1), (.adj3 76 80 1 1), (.adj3 80 96 1 1), (.adj3 80 112 1 1), (.adj3 96 128 1 1), (.adj3 98 100 1 1), (.adj3 98 106 1 1), (.adj3 100 116 1 1), (.adj3 106 110 1 1), (.adj3 110 126 1 1), (.adj3 112 128 1 1), (.adj3 116 120 1 1), (.adj3 120 128 1 1), (.adj3 122 126 1 1), (.adj3 126 128 1 1), (.adj3 74 76 2 2), (.adj3 76 80 2 2), (.adj3 80 96 2 2), (.adj3 80 112 2 2), (.adj3 90 122 2 2)] else [(.adj3 96 128 2 2), (.adj3 98 100 2 2), (.adj3 98 106 2 2), (.adj3 100 116 2 2), (.adj3 106 110 2 2), (.adj3 106 122 2 2), (.adj3 110 126 2 2), (.adj3 112 128 2 2), (.adj3 116 120 2 2), (.adj3 120 128 2 2), (.adj3 122 126 2 2), (.adj3 126 128 2 2), (.adj5 72 80 0 0), (.adj5 72 104 0 0), (.adj5 72 80 0 2), (.adj5 72 104 0 2), (.adj5 72 80 0 3), (.adj5 72 104 0 3), (.adj5 74 76 0 0), (.adj5 74 90 0 0), (.adj5 74 106 0 0), (.adj5 74 76 0 2), (.adj5 74 90 0 2), (.adj5 74 106 0 2), (.adj5 74 76 0 3), (.adj5 74 90 0 3), (.adj5 74 106 0 3), (.adj5 76 80 0 0), (.adj5 74 76 2 0), (.adj5 76 80 0 2), (.adj5 74 76 3 0), (.adj5 76 80 0 3), (.adj5 72 80 2 0), (.adj5 76 80 2 0), (.adj5 72 80 3 0), (.adj5 76 80 3 0), (.adj5 84 92 0 0), (.adj5 84 116 0 0), (.adj5 84 92 0 2), (.adj5 84 116 0 2), (.adj5 84 92 0 3), (.adj5 84 116 0 3), (.adj5 90 92 0 0), (.adj5 74 90 2 0), (.adj5 90 92 0 2), (.adj5 74 90 3 0), (.adj5 90 92 0 3), (.adj5 84 92 2 0), (.adj5 90 92 2 0), (.adj5 84 92 3 0), (.adj5 90 92 3 0), (.adj5 98 100 0 0), (.adj5 98 102 0 0), (.adj5 98 106 0 0), (.adj5 98 100 0 2), (.adj5 98 102 0 2), (.adj5 98 106 0 2), (.adj5 98 100 0 3), (.adj5 98 102 0 3), (.adj5 98 106 0 3), (.adj5 100 116 0 0), (.adj5 98 100 2 0), (.adj5 100 116 0 2), (.adj5 98 100 3 0)])) else (if page < 111 then (if page < 110 then [(.adj5 100 116 0 3), (.adj5 102 104 0 0), (.adj5 102 110 0 0), (.adj5 98 102 2 0), (.adj5 102 104 0 2), (.adj5 102 110 0 2), (.adj5 98 102 3 0), (.adj5 102 104 0 3), (.adj5 102 110 0 3), (.adj5 72 104 2 0), (.adj5 102 104 2 0), (.adj5 72 104 3 0), (.adj5 102 104 3 0), (.adj5 74 106 2 0), (.adj5 98 106 2 0), (.adj5 74 106 3 0), (.adj5 98 106 3 0), (.adj5 110 126 0 0), (.adj5 102 110 2 0), (.adj5 110 126 0 2), (.adj5 102 110 3 0), (.adj5 110 126 0 3), (.adj5 116 124 0 0), (.adj5 84 116 2 0), (.adj5 100 116 2 0), (.adj5 116 124 0 2), (.adj5 84 116 3 0), (.adj5 100 116 3 0), (.adj5 116 124 0 3), (.adj5 124 128 0 0), (.adj5 116 124 2 0), (.adj5 124 128 0 2), (.adj5 116 124 3 0), (.adj5 124 128 0 3), (.adj5 126 128 0 0), (.adj5 110 126 2 0), (.adj5 126 128 0 2), (.adj5 110 126 3 0), (.adj5 126 128 0 3), (.adj5 124 128 2 0), (.adj5 126 128 2 0), (.adj5 124 128 3 0), (.adj5 126 128 3 0), (.adj5 72 80 1 1), (.adj5 72 80 1 3), (.adj5 72 104 1 3), (.adj5 72 80 1 4), (.adj5 72 104 1 4), (.adj5 74 76 1 1), (.adj5 74 90 1 1), (.adj5 74 106 1 1), (.adj5 74 76 1 3), (.adj5 74 90 1 3), (.adj5 74 106 1 3), (.adj5 74 76 1 4), (.adj5 74 90 1 4), (.adj5 74 106 1 4), (.adj5 76 80 1 1), (.adj5 74 76 3 1), (.adj5 76 80 1 3), (.adj5 74 76 4 1), (.adj5 76 80 1 4), (.adj5 72 80 3 1), (.adj5 76 80 3 1)] else [(.adj5 72 80 4 1), (.adj5 76 80 4 1), (.adj5 84 92 1 1), (.adj5 84 116 1 1), (.adj5 84 92 1 3), (.adj5 84 116 1 3), (.adj5 84 92 1 4), (.adj5 84 116 1 4), (.adj5 90 92 1 1), (.adj5 74 90 3 1), (.adj5 90 92 1 3), (.adj5 74 90 4 1), (.adj5 90 92 1 4), (.adj5 84 92 3 1), (.adj5 90 92 3 1), (.adj5 84 92 4 1), (.adj5 90 92 4 1), (.adj5 98 100 1 1), (.adj5 98 102 1 1), (.adj5 98 106 1 1), (.adj5 98 100 1 3), (.adj5 98 102 1 3), (.adj5 98 106 1 3), (.adj5 98 100 1 4), (.adj5 98 102 1 4), (.adj5 98 106 1 4), (.adj5 100 116 1 1), (.adj5 98 100 3 1), (.adj5 100 116 1 3), (.adj5 98 100 4 1), (.adj5 100 116 1 4), (.adj5 102 104 1 1), (.adj5 102 110 1 1), (.adj5 98 102 3 1), (.adj5 102 104 1 3), (.adj5 102 110 1 3), (.adj5 98 102 4 1), (.adj5 102 104 1 4), (.adj5 102 110 1 4), (.adj5 72 104 3 1), (.adj5 102 104 3 1), (.adj5 72 104 4 1), (.adj5 102 104 4 1), (.adj5 74 106 3 1), (.adj5 98 106 3 1), (.adj5 74 106 4 1), (.adj5 98 106 4 1), (.adj5 110 126 1 1), (.adj5 102 110 3 1), (.adj5 110 126 1 3), (.adj5 102 110 4 1), (.adj5 110 126 1 4), (.adj5 116 124 1 1), (.adj5 84 116 3 1), (.adj5 100 116 3 1), (.adj5 116 124 1 3), (.adj5 84 116 4 1), (.adj5 100 116 4 1), (.adj5 116 124 1 4), (.adj5 124 128 1 1), (.adj5 116 124 3 1), (.adj5 124 128 1 3), (.adj5 116 124 4 1), (.adj5 124 128 1 4)]) else (if page < 112 then [(.adj5 126 128 1 1), (.adj5 110 126 3 1), (.adj5 126 128 1 3), (.adj5 110 126 4 1), (.adj5 126 128 1 4), (.adj5 124 128 3 1), (.adj5 126 128 3 1), (.adj5 124 128 4 1), (.adj5 126 128 4 1), (.adj5 72 80 2 2), (.adj5 72 104 2 2), (.adj5 72 80 2 4), (.adj5 72 104 2 4), (.adj5 74 76 2 2), (.adj5 74 90 2 2), (.adj5 74 106 2 2), (.adj5 74 76 2 4), (.adj5 74 90 2 4), (.adj5 74 106 2 4), (.adj5 76 80 2 2), (.adj5 74 76 4 2), (.adj5 76 80 2 4), (.adj5 72 80 4 2), (.adj5 76 80 4 2), (.adj5 84 92 2 2), (.adj5 84 116 2 2), (.adj5 84 92 2 4), (.adj5 84 116 2 4), (.adj5 90 92 2 2), (.adj5 74 90 4 2), (.adj5 90 92 2 4), (.adj5 84 92 4 2), (.adj5 90 92 4 2), (.adj5 98 100 2 2), (.adj5 98 102 2 2), (.adj5 98 106 2 2), (.adj5 98 100 2 4), (.adj5 98 102 2 4), (.adj5 98 106 2 4), (.adj5 100 116 2 2), (.adj5 98 100 4 2), (.adj5 100 116 2 4), (.adj5 102 104 2 2), (.adj5 102 110 2 2), (.adj5 98 102 4 2), (.adj5 102 104 2 4), (.adj5 102 110 2 4), (.adj5 72 104 4 2), (.adj5 102 104 4 2), (.adj5 74 106 4 2), (.adj5 98 106 4 2), (.adj5 110 126 2 2), (.adj5 102 110 4 2), (.adj5 110 126 2 4), (.adj5 116 124 2 2), (.adj5 84 116 4 2), (.adj5 100 116 4 2), (.adj5 116 124 2 4), (.adj5 124 128 2 2), (.adj5 116 124 4 2), (.adj5 124 128 2 4), (.adj5 110 126 4 2), (.adj5 126 128 2 4), (.adj5 124 128 4 2)] else [(.adj5 126 128 4 2), (.adj5 72 80 3 3), (.adj5 72 104 3 3), (.adj5 74 76 3 3), (.adj5 74 90 3 3), (.adj5 74 106 3 3), (.adj5 76 80 3 3), (.adj5 84 92 3 3), (.adj5 84 116 3 3), (.adj5 90 92 3 3), (.adj5 98 100 3 3), (.adj5 98 102 3 3), (.adj5 98 106 3 3), (.adj5 100 116 3 3), (.adj5 102 104 3 3), (.adj5 102 110 3 3), (.adj5 110 126 3 3), (.adj5 116 124 3 3), (.adj5 124 128 3 3), (.adj5 126 128 3 3), (.adj5 72 80 4 4), (.adj5 72 104 4 4), (.adj5 74 76 4 4), (.adj5 74 106 4 4), (.adj5 76 80 4 4), (.adj5 84 92 4 4), (.adj5 84 116 4 4), (.adj5 98 100 4 4), (.adj5 98 102 4 4), (.adj5 98 106 4 4), (.adj5 100 116 4 4), (.adj5 110 126 4 4), (.adj5 116 124 4 4), (.adj5 124 128 4 4), (.adj5 126 128 4 4)])))))))
def row (i : Nat) : Rule :=
  if i=0 then (.pin 0 0) else if i=1 then (.pin 0 1) else
    (rowsPage ((i-2)/64))[(i-2)%64]?.getD (.pin 0 0)

def validRow (i : Nat) : Prop :=
  (row i).good [0,12,48,21] ∧ (row i).val &&& 3 = 0 ∧
    (row i).val = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank) i

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked0 : ∀ j : Fin 2, validRow (0+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked1 : ∀ j : Fin 64, validRow (2+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked2 : ∀ j : Fin 64, validRow (66+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked3 : ∀ j : Fin 64, validRow (130+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked4 : ∀ j : Fin 64, validRow (194+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked5 : ∀ j : Fin 64, validRow (258+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked6 : ∀ j : Fin 64, validRow (322+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked7 : ∀ j : Fin 64, validRow (386+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked8 : ∀ j : Fin 64, validRow (450+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked9 : ∀ j : Fin 64, validRow (514+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked10 : ∀ j : Fin 64, validRow (578+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked11 : ∀ j : Fin 64, validRow (642+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked12 : ∀ j : Fin 64, validRow (706+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked13 : ∀ j : Fin 64, validRow (770+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked14 : ∀ j : Fin 64, validRow (834+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked15 : ∀ j : Fin 64, validRow (898+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked16 : ∀ j : Fin 64, validRow (962+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked17 : ∀ j : Fin 64, validRow (1026+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked18 : ∀ j : Fin 64, validRow (1090+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked19 : ∀ j : Fin 64, validRow (1154+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked20 : ∀ j : Fin 64, validRow (1218+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked21 : ∀ j : Fin 64, validRow (1282+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked22 : ∀ j : Fin 64, validRow (1346+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked23 : ∀ j : Fin 64, validRow (1410+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked24 : ∀ j : Fin 64, validRow (1474+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked25 : ∀ j : Fin 64, validRow (1538+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked26 : ∀ j : Fin 64, validRow (1602+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked27 : ∀ j : Fin 64, validRow (1666+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked28 : ∀ j : Fin 64, validRow (1730+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked29 : ∀ j : Fin 64, validRow (1794+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked30 : ∀ j : Fin 64, validRow (1858+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked31 : ∀ j : Fin 64, validRow (1922+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked32 : ∀ j : Fin 64, validRow (1986+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked33 : ∀ j : Fin 64, validRow (2050+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked34 : ∀ j : Fin 64, validRow (2114+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked35 : ∀ j : Fin 64, validRow (2178+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked36 : ∀ j : Fin 64, validRow (2242+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked37 : ∀ j : Fin 64, validRow (2306+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked38 : ∀ j : Fin 64, validRow (2370+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked39 : ∀ j : Fin 64, validRow (2434+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked40 : ∀ j : Fin 64, validRow (2498+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked41 : ∀ j : Fin 64, validRow (2562+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked42 : ∀ j : Fin 64, validRow (2626+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked43 : ∀ j : Fin 64, validRow (2690+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked44 : ∀ j : Fin 64, validRow (2754+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked45 : ∀ j : Fin 64, validRow (2818+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked46 : ∀ j : Fin 64, validRow (2882+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked47 : ∀ j : Fin 64, validRow (2946+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked48 : ∀ j : Fin 64, validRow (3010+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked49 : ∀ j : Fin 64, validRow (3074+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked50 : ∀ j : Fin 64, validRow (3138+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked51 : ∀ j : Fin 64, validRow (3202+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked52 : ∀ j : Fin 64, validRow (3266+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked53 : ∀ j : Fin 64, validRow (3330+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked54 : ∀ j : Fin 64, validRow (3394+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked55 : ∀ j : Fin 64, validRow (3458+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked56 : ∀ j : Fin 64, validRow (3522+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked57 : ∀ j : Fin 64, validRow (3586+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked58 : ∀ j : Fin 64, validRow (3650+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked59 : ∀ j : Fin 64, validRow (3714+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked60 : ∀ j : Fin 64, validRow (3778+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked61 : ∀ j : Fin 64, validRow (3842+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked62 : ∀ j : Fin 64, validRow (3906+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked63 : ∀ j : Fin 64, validRow (3970+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked64 : ∀ j : Fin 64, validRow (4034+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked65 : ∀ j : Fin 64, validRow (4098+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked66 : ∀ j : Fin 64, validRow (4162+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked67 : ∀ j : Fin 64, validRow (4226+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked68 : ∀ j : Fin 64, validRow (4290+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked69 : ∀ j : Fin 64, validRow (4354+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked70 : ∀ j : Fin 64, validRow (4418+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked71 : ∀ j : Fin 64, validRow (4482+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked72 : ∀ j : Fin 64, validRow (4546+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked73 : ∀ j : Fin 64, validRow (4610+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked74 : ∀ j : Fin 64, validRow (4674+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked75 : ∀ j : Fin 64, validRow (4738+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked76 : ∀ j : Fin 64, validRow (4802+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked77 : ∀ j : Fin 64, validRow (4866+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked78 : ∀ j : Fin 64, validRow (4930+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked79 : ∀ j : Fin 64, validRow (4994+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked80 : ∀ j : Fin 64, validRow (5058+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked81 : ∀ j : Fin 64, validRow (5122+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked82 : ∀ j : Fin 64, validRow (5186+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked83 : ∀ j : Fin 64, validRow (5250+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked84 : ∀ j : Fin 64, validRow (5314+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked85 : ∀ j : Fin 64, validRow (5378+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked86 : ∀ j : Fin 64, validRow (5442+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked87 : ∀ j : Fin 64, validRow (5506+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked88 : ∀ j : Fin 64, validRow (5570+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked89 : ∀ j : Fin 64, validRow (5634+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked90 : ∀ j : Fin 64, validRow (5698+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked91 : ∀ j : Fin 64, validRow (5762+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked92 : ∀ j : Fin 64, validRow (5826+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked93 : ∀ j : Fin 64, validRow (5890+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked94 : ∀ j : Fin 64, validRow (5954+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked95 : ∀ j : Fin 64, validRow (6018+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked96 : ∀ j : Fin 64, validRow (6082+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked97 : ∀ j : Fin 64, validRow (6146+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked98 : ∀ j : Fin 64, validRow (6210+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked99 : ∀ j : Fin 64, validRow (6274+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked100 : ∀ j : Fin 64, validRow (6338+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked101 : ∀ j : Fin 64, validRow (6402+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked102 : ∀ j : Fin 64, validRow (6466+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked103 : ∀ j : Fin 64, validRow (6530+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked104 : ∀ j : Fin 64, validRow (6594+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked105 : ∀ j : Fin 64, validRow (6658+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked106 : ∀ j : Fin 64, validRow (6722+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked107 : ∀ j : Fin 64, validRow (6786+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked108 : ∀ j : Fin 64, validRow (6850+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked109 : ∀ j : Fin 64, validRow (6914+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked110 : ∀ j : Fin 64, validRow (6978+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked111 : ∀ j : Fin 64, validRow (7042+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked112 : ∀ j : Fin 64, validRow (7106+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem checked113 : ∀ j : Fin 35, validRow (7170+j.val) := by
  unfold validRow
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel
theorem checked (i : Nat) (hi : i<7205) : validRow i := by
  by_cases h0_114 : i<3586
  · by_cases h0_57 : i<1730
    · by_cases h0_28 : i<834
      · by_cases h0_14 : i<386
        · by_cases h0_7 : i<130
          · by_cases h0_3 : i<2
            · have h := checked0 ⟨i-0,by omega⟩
              have e : 0+(i-0)=i := by omega
              simpa only [e] using h
            · by_cases h1_3 : i<66
              · have h := checked1 ⟨i-2,by omega⟩
                have e : 2+(i-2)=i := by omega
                simpa only [e] using h
              · have h := checked2 ⟨i-66,by omega⟩
                have e : 66+(i-66)=i := by omega
                simpa only [e] using h
          · by_cases h3_7 : i<258
            · by_cases h3_5 : i<194
              · have h := checked3 ⟨i-130,by omega⟩
                have e : 130+(i-130)=i := by omega
                simpa only [e] using h
              · have h := checked4 ⟨i-194,by omega⟩
                have e : 194+(i-194)=i := by omega
                simpa only [e] using h
            · by_cases h5_7 : i<322
              · have h := checked5 ⟨i-258,by omega⟩
                have e : 258+(i-258)=i := by omega
                simpa only [e] using h
              · have h := checked6 ⟨i-322,by omega⟩
                have e : 322+(i-322)=i := by omega
                simpa only [e] using h
        · by_cases h7_14 : i<578
          · by_cases h7_10 : i<450
            · have h := checked7 ⟨i-386,by omega⟩
              have e : 386+(i-386)=i := by omega
              simpa only [e] using h
            · by_cases h8_10 : i<514
              · have h := checked8 ⟨i-450,by omega⟩
                have e : 450+(i-450)=i := by omega
                simpa only [e] using h
              · have h := checked9 ⟨i-514,by omega⟩
                have e : 514+(i-514)=i := by omega
                simpa only [e] using h
          · by_cases h10_14 : i<706
            · by_cases h10_12 : i<642
              · have h := checked10 ⟨i-578,by omega⟩
                have e : 578+(i-578)=i := by omega
                simpa only [e] using h
              · have h := checked11 ⟨i-642,by omega⟩
                have e : 642+(i-642)=i := by omega
                simpa only [e] using h
            · by_cases h12_14 : i<770
              · have h := checked12 ⟨i-706,by omega⟩
                have e : 706+(i-706)=i := by omega
                simpa only [e] using h
              · have h := checked13 ⟨i-770,by omega⟩
                have e : 770+(i-770)=i := by omega
                simpa only [e] using h
      · by_cases h14_28 : i<1282
        · by_cases h14_21 : i<1026
          · by_cases h14_17 : i<898
            · have h := checked14 ⟨i-834,by omega⟩
              have e : 834+(i-834)=i := by omega
              simpa only [e] using h
            · by_cases h15_17 : i<962
              · have h := checked15 ⟨i-898,by omega⟩
                have e : 898+(i-898)=i := by omega
                simpa only [e] using h
              · have h := checked16 ⟨i-962,by omega⟩
                have e : 962+(i-962)=i := by omega
                simpa only [e] using h
          · by_cases h17_21 : i<1154
            · by_cases h17_19 : i<1090
              · have h := checked17 ⟨i-1026,by omega⟩
                have e : 1026+(i-1026)=i := by omega
                simpa only [e] using h
              · have h := checked18 ⟨i-1090,by omega⟩
                have e : 1090+(i-1090)=i := by omega
                simpa only [e] using h
            · by_cases h19_21 : i<1218
              · have h := checked19 ⟨i-1154,by omega⟩
                have e : 1154+(i-1154)=i := by omega
                simpa only [e] using h
              · have h := checked20 ⟨i-1218,by omega⟩
                have e : 1218+(i-1218)=i := by omega
                simpa only [e] using h
        · by_cases h21_28 : i<1474
          · by_cases h21_24 : i<1346
            · have h := checked21 ⟨i-1282,by omega⟩
              have e : 1282+(i-1282)=i := by omega
              simpa only [e] using h
            · by_cases h22_24 : i<1410
              · have h := checked22 ⟨i-1346,by omega⟩
                have e : 1346+(i-1346)=i := by omega
                simpa only [e] using h
              · have h := checked23 ⟨i-1410,by omega⟩
                have e : 1410+(i-1410)=i := by omega
                simpa only [e] using h
          · by_cases h24_28 : i<1602
            · by_cases h24_26 : i<1538
              · have h := checked24 ⟨i-1474,by omega⟩
                have e : 1474+(i-1474)=i := by omega
                simpa only [e] using h
              · have h := checked25 ⟨i-1538,by omega⟩
                have e : 1538+(i-1538)=i := by omega
                simpa only [e] using h
            · by_cases h26_28 : i<1666
              · have h := checked26 ⟨i-1602,by omega⟩
                have e : 1602+(i-1602)=i := by omega
                simpa only [e] using h
              · have h := checked27 ⟨i-1666,by omega⟩
                have e : 1666+(i-1666)=i := by omega
                simpa only [e] using h
    · by_cases h28_57 : i<2626
      · by_cases h28_42 : i<2178
        · by_cases h28_35 : i<1922
          · by_cases h28_31 : i<1794
            · have h := checked28 ⟨i-1730,by omega⟩
              have e : 1730+(i-1730)=i := by omega
              simpa only [e] using h
            · by_cases h29_31 : i<1858
              · have h := checked29 ⟨i-1794,by omega⟩
                have e : 1794+(i-1794)=i := by omega
                simpa only [e] using h
              · have h := checked30 ⟨i-1858,by omega⟩
                have e : 1858+(i-1858)=i := by omega
                simpa only [e] using h
          · by_cases h31_35 : i<2050
            · by_cases h31_33 : i<1986
              · have h := checked31 ⟨i-1922,by omega⟩
                have e : 1922+(i-1922)=i := by omega
                simpa only [e] using h
              · have h := checked32 ⟨i-1986,by omega⟩
                have e : 1986+(i-1986)=i := by omega
                simpa only [e] using h
            · by_cases h33_35 : i<2114
              · have h := checked33 ⟨i-2050,by omega⟩
                have e : 2050+(i-2050)=i := by omega
                simpa only [e] using h
              · have h := checked34 ⟨i-2114,by omega⟩
                have e : 2114+(i-2114)=i := by omega
                simpa only [e] using h
        · by_cases h35_42 : i<2370
          · by_cases h35_38 : i<2242
            · have h := checked35 ⟨i-2178,by omega⟩
              have e : 2178+(i-2178)=i := by omega
              simpa only [e] using h
            · by_cases h36_38 : i<2306
              · have h := checked36 ⟨i-2242,by omega⟩
                have e : 2242+(i-2242)=i := by omega
                simpa only [e] using h
              · have h := checked37 ⟨i-2306,by omega⟩
                have e : 2306+(i-2306)=i := by omega
                simpa only [e] using h
          · by_cases h38_42 : i<2498
            · by_cases h38_40 : i<2434
              · have h := checked38 ⟨i-2370,by omega⟩
                have e : 2370+(i-2370)=i := by omega
                simpa only [e] using h
              · have h := checked39 ⟨i-2434,by omega⟩
                have e : 2434+(i-2434)=i := by omega
                simpa only [e] using h
            · by_cases h40_42 : i<2562
              · have h := checked40 ⟨i-2498,by omega⟩
                have e : 2498+(i-2498)=i := by omega
                simpa only [e] using h
              · have h := checked41 ⟨i-2562,by omega⟩
                have e : 2562+(i-2562)=i := by omega
                simpa only [e] using h
      · by_cases h42_57 : i<3074
        · by_cases h42_49 : i<2818
          · by_cases h42_45 : i<2690
            · have h := checked42 ⟨i-2626,by omega⟩
              have e : 2626+(i-2626)=i := by omega
              simpa only [e] using h
            · by_cases h43_45 : i<2754
              · have h := checked43 ⟨i-2690,by omega⟩
                have e : 2690+(i-2690)=i := by omega
                simpa only [e] using h
              · have h := checked44 ⟨i-2754,by omega⟩
                have e : 2754+(i-2754)=i := by omega
                simpa only [e] using h
          · by_cases h45_49 : i<2946
            · by_cases h45_47 : i<2882
              · have h := checked45 ⟨i-2818,by omega⟩
                have e : 2818+(i-2818)=i := by omega
                simpa only [e] using h
              · have h := checked46 ⟨i-2882,by omega⟩
                have e : 2882+(i-2882)=i := by omega
                simpa only [e] using h
            · by_cases h47_49 : i<3010
              · have h := checked47 ⟨i-2946,by omega⟩
                have e : 2946+(i-2946)=i := by omega
                simpa only [e] using h
              · have h := checked48 ⟨i-3010,by omega⟩
                have e : 3010+(i-3010)=i := by omega
                simpa only [e] using h
        · by_cases h49_57 : i<3330
          · by_cases h49_53 : i<3202
            · by_cases h49_51 : i<3138
              · have h := checked49 ⟨i-3074,by omega⟩
                have e : 3074+(i-3074)=i := by omega
                simpa only [e] using h
              · have h := checked50 ⟨i-3138,by omega⟩
                have e : 3138+(i-3138)=i := by omega
                simpa only [e] using h
            · by_cases h51_53 : i<3266
              · have h := checked51 ⟨i-3202,by omega⟩
                have e : 3202+(i-3202)=i := by omega
                simpa only [e] using h
              · have h := checked52 ⟨i-3266,by omega⟩
                have e : 3266+(i-3266)=i := by omega
                simpa only [e] using h
          · by_cases h53_57 : i<3458
            · by_cases h53_55 : i<3394
              · have h := checked53 ⟨i-3330,by omega⟩
                have e : 3330+(i-3330)=i := by omega
                simpa only [e] using h
              · have h := checked54 ⟨i-3394,by omega⟩
                have e : 3394+(i-3394)=i := by omega
                simpa only [e] using h
            · by_cases h55_57 : i<3522
              · have h := checked55 ⟨i-3458,by omega⟩
                have e : 3458+(i-3458)=i := by omega
                simpa only [e] using h
              · have h := checked56 ⟨i-3522,by omega⟩
                have e : 3522+(i-3522)=i := by omega
                simpa only [e] using h
  · by_cases h57_114 : i<5378
    · by_cases h57_85 : i<4482
      · by_cases h57_71 : i<4034
        · by_cases h57_64 : i<3778
          · by_cases h57_60 : i<3650
            · have h := checked57 ⟨i-3586,by omega⟩
              have e : 3586+(i-3586)=i := by omega
              simpa only [e] using h
            · by_cases h58_60 : i<3714
              · have h := checked58 ⟨i-3650,by omega⟩
                have e : 3650+(i-3650)=i := by omega
                simpa only [e] using h
              · have h := checked59 ⟨i-3714,by omega⟩
                have e : 3714+(i-3714)=i := by omega
                simpa only [e] using h
          · by_cases h60_64 : i<3906
            · by_cases h60_62 : i<3842
              · have h := checked60 ⟨i-3778,by omega⟩
                have e : 3778+(i-3778)=i := by omega
                simpa only [e] using h
              · have h := checked61 ⟨i-3842,by omega⟩
                have e : 3842+(i-3842)=i := by omega
                simpa only [e] using h
            · by_cases h62_64 : i<3970
              · have h := checked62 ⟨i-3906,by omega⟩
                have e : 3906+(i-3906)=i := by omega
                simpa only [e] using h
              · have h := checked63 ⟨i-3970,by omega⟩
                have e : 3970+(i-3970)=i := by omega
                simpa only [e] using h
        · by_cases h64_71 : i<4226
          · by_cases h64_67 : i<4098
            · have h := checked64 ⟨i-4034,by omega⟩
              have e : 4034+(i-4034)=i := by omega
              simpa only [e] using h
            · by_cases h65_67 : i<4162
              · have h := checked65 ⟨i-4098,by omega⟩
                have e : 4098+(i-4098)=i := by omega
                simpa only [e] using h
              · have h := checked66 ⟨i-4162,by omega⟩
                have e : 4162+(i-4162)=i := by omega
                simpa only [e] using h
          · by_cases h67_71 : i<4354
            · by_cases h67_69 : i<4290
              · have h := checked67 ⟨i-4226,by omega⟩
                have e : 4226+(i-4226)=i := by omega
                simpa only [e] using h
              · have h := checked68 ⟨i-4290,by omega⟩
                have e : 4290+(i-4290)=i := by omega
                simpa only [e] using h
            · by_cases h69_71 : i<4418
              · have h := checked69 ⟨i-4354,by omega⟩
                have e : 4354+(i-4354)=i := by omega
                simpa only [e] using h
              · have h := checked70 ⟨i-4418,by omega⟩
                have e : 4418+(i-4418)=i := by omega
                simpa only [e] using h
      · by_cases h71_85 : i<4930
        · by_cases h71_78 : i<4674
          · by_cases h71_74 : i<4546
            · have h := checked71 ⟨i-4482,by omega⟩
              have e : 4482+(i-4482)=i := by omega
              simpa only [e] using h
            · by_cases h72_74 : i<4610
              · have h := checked72 ⟨i-4546,by omega⟩
                have e : 4546+(i-4546)=i := by omega
                simpa only [e] using h
              · have h := checked73 ⟨i-4610,by omega⟩
                have e : 4610+(i-4610)=i := by omega
                simpa only [e] using h
          · by_cases h74_78 : i<4802
            · by_cases h74_76 : i<4738
              · have h := checked74 ⟨i-4674,by omega⟩
                have e : 4674+(i-4674)=i := by omega
                simpa only [e] using h
              · have h := checked75 ⟨i-4738,by omega⟩
                have e : 4738+(i-4738)=i := by omega
                simpa only [e] using h
            · by_cases h76_78 : i<4866
              · have h := checked76 ⟨i-4802,by omega⟩
                have e : 4802+(i-4802)=i := by omega
                simpa only [e] using h
              · have h := checked77 ⟨i-4866,by omega⟩
                have e : 4866+(i-4866)=i := by omega
                simpa only [e] using h
        · by_cases h78_85 : i<5122
          · by_cases h78_81 : i<4994
            · have h := checked78 ⟨i-4930,by omega⟩
              have e : 4930+(i-4930)=i := by omega
              simpa only [e] using h
            · by_cases h79_81 : i<5058
              · have h := checked79 ⟨i-4994,by omega⟩
                have e : 4994+(i-4994)=i := by omega
                simpa only [e] using h
              · have h := checked80 ⟨i-5058,by omega⟩
                have e : 5058+(i-5058)=i := by omega
                simpa only [e] using h
          · by_cases h81_85 : i<5250
            · by_cases h81_83 : i<5186
              · have h := checked81 ⟨i-5122,by omega⟩
                have e : 5122+(i-5122)=i := by omega
                simpa only [e] using h
              · have h := checked82 ⟨i-5186,by omega⟩
                have e : 5186+(i-5186)=i := by omega
                simpa only [e] using h
            · by_cases h83_85 : i<5314
              · have h := checked83 ⟨i-5250,by omega⟩
                have e : 5250+(i-5250)=i := by omega
                simpa only [e] using h
              · have h := checked84 ⟨i-5314,by omega⟩
                have e : 5314+(i-5314)=i := by omega
                simpa only [e] using h
    · by_cases h85_114 : i<6274
      · by_cases h85_99 : i<5826
        · by_cases h85_92 : i<5570
          · by_cases h85_88 : i<5442
            · have h := checked85 ⟨i-5378,by omega⟩
              have e : 5378+(i-5378)=i := by omega
              simpa only [e] using h
            · by_cases h86_88 : i<5506
              · have h := checked86 ⟨i-5442,by omega⟩
                have e : 5442+(i-5442)=i := by omega
                simpa only [e] using h
              · have h := checked87 ⟨i-5506,by omega⟩
                have e : 5506+(i-5506)=i := by omega
                simpa only [e] using h
          · by_cases h88_92 : i<5698
            · by_cases h88_90 : i<5634
              · have h := checked88 ⟨i-5570,by omega⟩
                have e : 5570+(i-5570)=i := by omega
                simpa only [e] using h
              · have h := checked89 ⟨i-5634,by omega⟩
                have e : 5634+(i-5634)=i := by omega
                simpa only [e] using h
            · by_cases h90_92 : i<5762
              · have h := checked90 ⟨i-5698,by omega⟩
                have e : 5698+(i-5698)=i := by omega
                simpa only [e] using h
              · have h := checked91 ⟨i-5762,by omega⟩
                have e : 5762+(i-5762)=i := by omega
                simpa only [e] using h
        · by_cases h92_99 : i<6018
          · by_cases h92_95 : i<5890
            · have h := checked92 ⟨i-5826,by omega⟩
              have e : 5826+(i-5826)=i := by omega
              simpa only [e] using h
            · by_cases h93_95 : i<5954
              · have h := checked93 ⟨i-5890,by omega⟩
                have e : 5890+(i-5890)=i := by omega
                simpa only [e] using h
              · have h := checked94 ⟨i-5954,by omega⟩
                have e : 5954+(i-5954)=i := by omega
                simpa only [e] using h
          · by_cases h95_99 : i<6146
            · by_cases h95_97 : i<6082
              · have h := checked95 ⟨i-6018,by omega⟩
                have e : 6018+(i-6018)=i := by omega
                simpa only [e] using h
              · have h := checked96 ⟨i-6082,by omega⟩
                have e : 6082+(i-6082)=i := by omega
                simpa only [e] using h
            · by_cases h97_99 : i<6210
              · have h := checked97 ⟨i-6146,by omega⟩
                have e : 6146+(i-6146)=i := by omega
                simpa only [e] using h
              · have h := checked98 ⟨i-6210,by omega⟩
                have e : 6210+(i-6210)=i := by omega
                simpa only [e] using h
      · by_cases h99_114 : i<6722
        · by_cases h99_106 : i<6466
          · by_cases h99_102 : i<6338
            · have h := checked99 ⟨i-6274,by omega⟩
              have e : 6274+(i-6274)=i := by omega
              simpa only [e] using h
            · by_cases h100_102 : i<6402
              · have h := checked100 ⟨i-6338,by omega⟩
                have e : 6338+(i-6338)=i := by omega
                simpa only [e] using h
              · have h := checked101 ⟨i-6402,by omega⟩
                have e : 6402+(i-6402)=i := by omega
                simpa only [e] using h
          · by_cases h102_106 : i<6594
            · by_cases h102_104 : i<6530
              · have h := checked102 ⟨i-6466,by omega⟩
                have e : 6466+(i-6466)=i := by omega
                simpa only [e] using h
              · have h := checked103 ⟨i-6530,by omega⟩
                have e : 6530+(i-6530)=i := by omega
                simpa only [e] using h
            · by_cases h104_106 : i<6658
              · have h := checked104 ⟨i-6594,by omega⟩
                have e : 6594+(i-6594)=i := by omega
                simpa only [e] using h
              · have h := checked105 ⟨i-6658,by omega⟩
                have e : 6658+(i-6658)=i := by omega
                simpa only [e] using h
        · by_cases h106_114 : i<6978
          · by_cases h106_110 : i<6850
            · by_cases h106_108 : i<6786
              · have h := checked106 ⟨i-6722,by omega⟩
                have e : 6722+(i-6722)=i := by omega
                simpa only [e] using h
              · have h := checked107 ⟨i-6786,by omega⟩
                have e : 6786+(i-6786)=i := by omega
                simpa only [e] using h
            · by_cases h108_110 : i<6914
              · have h := checked108 ⟨i-6850,by omega⟩
                have e : 6850+(i-6850)=i := by omega
                simpa only [e] using h
              · have h := checked109 ⟨i-6914,by omega⟩
                have e : 6914+(i-6914)=i := by omega
                simpa only [e] using h
          · by_cases h110_114 : i<7106
            · by_cases h110_112 : i<7042
              · have h := checked110 ⟨i-6978,by omega⟩
                have e : 6978+(i-6978)=i := by omega
                simpa only [e] using h
              · have h := checked111 ⟨i-7042,by omega⟩
                have e : 7042+(i-7042)=i := by omega
                simpa only [e] using h
            · by_cases h112_114 : i<7170
              · have h := checked112 ⟨i-7106,by omega⟩
                have e : 7106+(i-7106)=i := by omega
                simpa only [e] using h
              · have h := checked113 ⟨i-7170,by omega⟩
                have e : 7170+(i-7170)=i := by omega
                simpa only [e] using h

end C6WholePhysical

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.H1 := by
  classical
  intro z w d h
  dsimp only
  intro f link i hi
  obtain ⟨w',d',hs,hcross,sub⟩ := C6Projection.sheetZ z w d h
  rcases h with ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,sub0⟩
  have wm' : ∀ x,x∈w'↔x∈w := by
    intro x
    rw [hs.seen x,wm x]
    simp only [C6Projection.colOfZ]
  have dm' : ∀ x,x∈d'↔x∈d := by
    intro x
    rw [hs.ports x,dm x]
    unfold Wedge.Double
    simp only [C6Projection.colOfZ,C6Projection.ofZ]
  have eq : ∀ n,0<n → f n=Higher.Six.model (C6Projection.ofZ z) d' w' n := by
    intro n hn
    apply C6Projection.boolAgree
    have lc : f n=true ↔ C6Projection.ACompact z w d n := by
      have e := link n hn
      simp only [C6Projection.ACompact,C6Projection.hitCompact,C6Projection.rankCompact]
      by_cases h128 : n≤128
      · simp only [if_pos h128] at e ⊢
        exact e
      simp only [if_neg h128] at e ⊢
      by_cases h192 : n≤192
      · simp only [if_pos h192] at e ⊢
        exact e
      simp only [if_neg h192] at e ⊢
      by_cases h256 : n≤256
      · simp only [if_pos h256] at e ⊢
        exact e
      simp only [if_neg h256] at e ⊢
      by_cases h320 : n≤320
      · simp only [if_pos h320] at e ⊢
        exact e
      simp only [if_neg h320] at e ⊢
      by_cases h980 : n≤980
      · simp only [if_pos h980] at e ⊢
        exact e
      simp only [if_neg h980] at e ⊢
    
      by_cases h1108 : n≤1108
      · simp only [if_pos h1108] at e ⊢
        refine e.trans ?_
        apply Iff.of_eq
        apply congrArg (fun r : Nat => r/2%2=1)
        apply C6Projection.chooseAgree
        rfl
      simp only [if_neg h1108] at e ⊢
      by_cases h1492 : n≤1492
      · simp only [if_pos h1492] at e ⊢
        refine e.trans ?_
        apply Iff.of_eq
        apply congrArg (fun r : Nat => (∃ i : Fin 52, (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1=(n-1109)%128+1) ∧ r%3=(n-1109)/128)
        apply C6Projection.chooseAgree
        rfl
      simp only [if_neg h1492] at e ⊢
      refine e.trans ?_
      apply Iff.of_eq
      apply congrArg (fun r : Nat => (∃ i : Fin 52, (z i).2.val+64*(if (z i).1=(z 0).1 then 0 else 1)+1=(n-1493)%128+1) ∧ r%5=(n-1493)/128)
      apply C6Projection.chooseAgree
      rfl
    exact lc.trans (C6Projection.modelCompact z w d w' d' wm' dm' n hn).symm
  let r := C6WholePhysical.row i
  have good := C6WholePhysical.checked i hi
  change r.good [0,12,48,21] ∧ r.val &&& 3 = 0 ∧ r.val = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank) i at good
  have sat := DonorSeed.Rule.sound hs hcross sub (by decide) (by decide) rfl r good.1
  have valid := C6Projection.transferMask f _ eq r.val good.2.1 sat
  rw [←good.2.2]
  exact valid
