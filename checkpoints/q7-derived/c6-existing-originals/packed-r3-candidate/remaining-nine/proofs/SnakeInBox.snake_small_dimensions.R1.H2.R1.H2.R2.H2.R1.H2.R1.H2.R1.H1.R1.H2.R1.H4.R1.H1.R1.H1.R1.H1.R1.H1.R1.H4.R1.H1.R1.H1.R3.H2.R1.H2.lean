import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H2_R1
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
def rootWords : List Nat := [0x2,0x82,0x1a,0x9a,0x62,0xe2,0x10,0x90,0x10601c02803,0x2041081101201401802003,0x10a20c02803,0x10e20c03803,0x2a03402803,0x4a03402803,0x8a05402803,0x2082102202402803004005,0x20c2182302602c03804007,0x5204404807,0x9204404807,0x3204404805,0x5204404805,0x9204404805,0x5206408809,0x9206408809,0x920a408809,0x12222408809,0x5a04406805,0x9a04406805,0x9a0740880d,0x9a0b40880d,0x1222340880d,0x5e04407807,0x9e04407807,0x9e0bc0880f,0x12223c0880f,0x12204407809,0x1220840880f,0x12204406809,0x1220840880d,0x12208408809,0x12214408809,0x1220c410811,0x12214410811,0x2201401802002203806008,0x14224410811,0x16224418811,0x1a224428811,0xaa0740c815,0xaa0640a805,0xaa0d40c815,0x12a0d40c815,0x12a1540c815,0xaa0d40a805,0x12a1540a805,0x12a1541a815,0x2282502a03403805409004,0x1322540c815,0xea1541a815,0x8a903,0x6e07c0c817,0x6e0640b807,0xae0dc0c817,0x12e0dc0c817,0x12e15c0c817,0xae0dc0b807,0x12e15c1b817,0x720dc0c817,0x13225c0c817,0x2302602c0380400640a008,0x2302602c0380400640b008,0x2302602c0380320580a008,0x2302602c0380400640b014,0x2302602c0200320580a008,0x2301601c0200320580a008,0x1722641c819,0x1b22642c819,0x8c905,0x8c907,0x8c911,0x13607c0e81b,0x1360ec0e81b,0x1360ec0f81b,0x13616c1d81b,0x2341681d01e03806c0900a,0x13a26c0e81b,0x13e26c0f81b,0x1b626c2d81b,0x8d903,0x3a06c0a80d,0x23c2782f03e04007c0b00e,0x8f919,0xc20840f811,0x420740c811,0xc20840e811,0x820840c811,0xc20840c811,0xc210410811,0x6a0b414825,0x5a0a412805,0xca0b414825,0x14a0b414825,0x6a0a412805,0xca0d414825,0x14a0d414825,0x14a0a412805,0x6a0b412805,0x14a0d416825,0x720d414825,0x15229414825,0x6e0bc14827,0x5e0a413807,0xce0bc14827,0x14e0bc14827,0x6e0a413807,0x14e0dc14827,0x6e0bc13807,0x14e0dc17827,0x720dc14827,0x1521a41c829,0x2502a0340380600a412008,0x2502a0340380600a413008,0x2502a03403005209812008,0x2502a0340380600a413024,0x2502a01c03005209812008,0x2501a01c03005209812008,0x94905,0x94911,0x94919,0x760bc1682b,0x7a0b415825,0x5a0ac1280d,0xda0b415825,0xda0b41580d,0x2582b03603c0600b41200c,0x2582b01e03005a0a81200c,0x96905,0x96911,0x96919,0x96929,0x620bc15827,0x7e0bc1580f,0x25c2b83703e0600bc1300e,0x25c2b83703e0600bc1500e,0x25c2b83703005e0a81300e,0x25c2b81f03005e0a81300e,0x97911,0x97919,0x97929,0x620bc16811,0x620bc14811,0x820c417811,0xe20c417811,0x620b414811,0x820c416811,0xe20c416811,0x820c414811,0xe20c414811,0xe210418811,0x760dc1a833,0x6a0cc12815,0x16a1d41a815,0x2682d03a03c0700d412014,0x2682d03a03806a0c812014,0x2682d03a03c0700d419014,0x9a919,0x9a929,0x16e0fc1c837,0xee0dc19817,0x26c2d83b03e0700dc13016,0x26c2d83b03e0700dc19016,0x26c2d81f03806e0c813016,0x9b919,0x9b929,0x820e41b835,0x720dc1a829,0x720dc1a819,0xf20e41b835,0x820e41b829,0x820e41b819,0xf21041c837,0x720dc14819,0xf20e41b829,0x1720e41b829,0xf20e41b819,0x1720e41b819,0x1721e41c837,0x820e41a829,0x820e41a819,0xf21041c835,0x720d414819,0xf20e41a819,0x1720e41a819,0x820e414819,0x1721041c829,0xf21041c819,0x1721041c819,0xf20e414819,0x1721e41c819,0x760cc1581b,0x820f41d835,0x820f41a82d,0x820f41a81d,0x17a1041e835,0xfa0f41a82d,0x17a0f41a82d,0x17a1f41e835,0x17a1f41e82d,0x820fc1d82f,0x820fc1b82f,0xfe1041f837,0x17e1041f837,0xfe1041f82f,0x7e0ec1b82f,0xfe0fc1b82f,0x17e1fc1f837,0x17e1fc1f82f,0x3042083d,0x1821041c821,0x30420821,0x2803002083e0780e018020,0xa0911,0xa0919,0xaa13424845,0x9a12422805,0xca15424845,0xaa12422805,0xaa13422805,0xae13c24847,0x9e12423807,0xae12423807,0xae13c23807,0x290320340580a012422008,0x290320340580a012423008,0x2903202c05009211822008,0x290320340580a012423044,0x2901a02c05009211822008,0xa4905,0xa4907,0xa4911,0xa4919,0xa4929,0xa492d,0xa492f,0xa4937,0xa4941,0xba13425845,0x9a12c2280d,0x19a1b42684b,0xba1342280d,0x2983303605c0a01342200c,0x2983302e05009a1282200c,0xa6919,0xa6929,0xa692d,0xa692f,0xa6949,0xbe13c25847,0x9e12c2380f,0xbe13c2580f,0xde17c27847,0x29c3383705e0a013c2300e,0x29c3383705e0a013c2500e,0x29c3382f05009e1282300e,0x29c1b82f05009e1282300e,0xa7911,0xa7929,0xa792f,0xa7949,0xa213c26811,0xa213c24811,0xc214427811,0xa213424811,0xc214426811,0xc214424811,0xe214424811,0xe218428811,0xe615c2a853,0x2a43483905a0a814c21012,0xa9903,0xa991b,0xaa14c22815,0xea1742a845,0xba15422815,0x2a83503a05c0b015422014,0x2a83503a05c0b015429014,0x2a83502e0580aa14822014,0x2a83503a05c0b015429044,0xaa905,0xaa919,0xaa929,0xaa949,0x1ae1dc2b853,0x1ae17c2b847,0x1ae1dc2b847,0x1ae15c23817,0x2ac3583b05e0b015c23016,0x2ac3583b05e0b015c29016,0x2ac3582f0580ae14823016,0x2ac1d82f0580ae14823016,0xab919,0xab937,0xab949,0xc21642b855,0xf21642b855,0xb215c2a819,0x1b21642b855,0xc21642b849,0xc21642b819,0xc21642a849,0xf21842c855,0xc21642a819,0x1b21842c855,0xf21642a849,0xb215424819,0x1b21642a849,0xf21642a819,0x1b21e42c855,0x1b21642a819,0xc216424819,0xf21842c819,0x1e430859,0x1f23643c859,0xba16c2981b,0xc21742a84d,0xfa1842e855,0x1ba1842e855,0x1ba1842e84d,0x1ba1f43085d,0xfa1742a84d,0x1ba1f42e855,0x1f43085d,0xc217c2d84f,0xc217c2b84f,0xfe1842f857,0x1be1842f857,0xfe1842f84f,0xc217c2781f,0x1be1842f84f,0x1be1fc3085f,0x1fc3085f,0x1842f85d,0x1842f821,0x1842e821,0x5803085e0b816028020,0xb0905,0xb0907,0xb0911,0xb0919,0xb0929,0xb092d,0xb092f,0xb0937,0xb0941,0xb0949,0xb094d,0xb094f,0xb0955,0xb0957,0x1c619c32863,0x1c61ac32863,0x1c61cc32863,0x1c61ac33863,0x1c61cc33863,0x1c61cc35863,0x2c41c8350660c818c21022,0xb1903,0xb191b,0x2c83903a06c0d019422024,0xb2929,0xd219c24829,0xd219424829,0xf21c434849,0xf21c434829,0x1d21e438869,0xe21a424829,0x1d21c434849,0x1d21c434829,0xf21a424829,0x1d21e434849,0x1d21e434829,0x1d21a424829,0x1e438869,0xde1ac3182b,0xda1ac2682d,0xfa1c43684d,0xfa1c43682d,0x1da1f43886d,0xe21b42682d,0x1da1c43684d,0x1da1c43682d,0xda1942682d,0xfa1b42682d,0x1da1f43684d,0x1da1b42682d,0x1f43886d,0xfe1c43782f,0xe21bc2782f,0x1de1c43782f,0xde1ac2782f,0xfe1bc3382f,0xde19c2782f,0xfe1bc2782f,0x1de1fc3782f,0x1fc3886f,0x1c437869,0x1e21c436869,0x3c43886d,0x3c438869,0x2e03c03886e0d81a028030,0xb8911,0xb8919,0xb8929,0xb892d,0xb892f,0xb8949,0xb894d,0xb8961,0xea1cc31853,0xe618c29833,0xfa1e43a855,0xfa1e43a835,0x1ea1f43c875,0xf21d42a835,0x1ea1e43a835,0xfa1d42a835,0x1ea1f43a855,0x1ea1d42a835,0x1f43c875,0xf21dc39837,0xfe1e43b857,0xfe1e43b837,0xf21dc2b837,0x1ee1e43b857,0x1ee1e43b837,0xee1cc2b837,0xfe1dc2b837,0x1ee1fc3b857,0x1ee1fc3b837,0x1ee1dc2b837,0x3e43c877,0x1e43a869,0x1e434839,0x3e43c869,0x3e43c839,0x2f03e03c8760e81a02c038,0xbc911,0xbc919,0xbc929,0xbc937,0xbc949,0xbc961,0x1fc3e87b,0x2f83f03e87a0e81b02e03c,0xbe919,0xbe949,0x2fc3f83f87a0ec1b82f03e,0xbf961,0x1fc3e861,0x1fc3c861,0x1fc38861,0x1fc30841,0x4043f861,0x1f43c871,0x1f43c861,0x1f438861,0x1f430841,0x4043e861,0x1e438861,0x4043c871,0x1e430841,0x4043c861,0x1c430841,0x40438861,0x40430841,0x6008007e0f81e038060,0xc0903,0x21441803,0x21c41803,0x14a25442883,0x14e25c43883,0x15226448889,0x19226448889,0x1922a448889,0x19a2744888d,0x19a2b44888d,0x3305609c11a2284200c,0x15e27c4888f,0x19e27c4888f,0x19e2bc4888f,0x12223c46811,0x12223c44811,0x14224447811,0x16224447811,0x1a224447811,0x12223444811,0x14224446811,0x16224446811,0x1a224446811,0x14224444811,0x16224444811,0x1a224444811,0x16228448811,0x1a228448811,0x1a22c448811,0x340580a012223846088,0x13625449883,0x13625c49883,0x16a2744c895,0x1aa2744c895,0x1aa2d44c895,0x16a2644a815,0x1aa2d44e895,0x1aa2d44a815,0x3505a09c12a24842014,0x2d04e09812a24842014,0x1b23544c895,0x1ea3545a895,0x1ae27c4c897,0x1ae2dc4c897,0x16e2644b817,0x1ae2644b817,0x1ae2dc4f897,0x1ae27c4b817,0x1ae2dc4b817,0x3585b09e12e24843016,0x3584f09812e24843016,0x2d84f09812e24843016,0x1722dc4c897,0x1b235c4c897,0x1722644b895,0x13225c4a819,0x1b22e44c897,0x1722644b819,0x1b22644b819,0x1422644a819,0x1722644a889,0x13225444819,0x1722644a819,0x1b22844c819,0x1b22e44c889,0x17226444819,0x1b226444819,0x1b22e44c819,0x3605c0a013225044018,0x3605c0a013225844018,0x3605c0a01322584a018,0x3605009912c25044018,0x2e05009912c25044018,0x3605c0a01322584a088,0x1f23645c899,0x13e2744d81b,0x1762744d81b,0x1b62744d81b,0x17627c4d81b,0x1b627c4d81b,0x1b62ec4d81b,0x3685d09e13826c4908a,0x1422744d895,0x17a2744d895,0x1ba2744d895,0x17a2744d88d,0x1ba2f44e89b,0x3705e0a013a2504601c,0x17e27c4d897,0x1be27c4d897,0x17e27c4d88f,0x1be27c4d88f,0x1be2fc4f89b,0x3785f0a013e2584701e,0x1822844f891,0x1822844e891,0x1822844c891,0x1c629451883,0x16a2b4548a5,0x15a2a452825,0x16a2a452825,0x16a2b452825,0x3905a0ac14a28842024,0x3905a0a814a28842024,0x16e2bc548a7,0x15e2a453827,0x16e2a453827,0x3985b0ae14e28843026,0x3985b0a814e28843026,0x398570a814e28843026,0x1d22e4548a7,0x1d22a452829,0x1d22e454829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a0580a914c29044028,0x3a05c0b015229852028,0x2e0580a914c29044028,0x3a05c0b015229852088,0x1f23a45c8a9,0x3a85d0ae1562884502a,0x3a85d0ae1582ac5108a,0x1da2f4568ab,0x1da2f4568a5,0x3b05e0b015a2904602c,0x3b05e0b015a2a84602c,0x1fa3b45e8ad,0x1de2bc5588f,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x3b85f0b015e2a85302e,0x1822c457891,0x1e22c457891,0x1622b454891,0x1822c456891,0x1e22c456891,0x1822c454891,0x1e22c454891,0x1e230458891,0x3c85d0b416628849032,0x3c85d0b61682cc51092,0x1722dc5a8b3,0x17a2d459895,0x1ea2f45a8b3,0x17a2e45a895,0x1722d44a835,0x17a2d452895,0x1ea2f45a8a5,0x1ea2f45a895,0x1ea2d452895,0x3d05e0b816a2904a034,0x3d05e0b51642904a034,0x1822f45c8b5,0x17e2e45b8a7,0x1722dc4b837,0x17e2dc59897,0x17e2dc53897,0x1ee2fc5b8a7,0x1ee2fc5b897,0x17e2dc4b837,0x1ee2fc5b837,0x3d85f0b816e2984b036,0x3d85f0b816e2c84b036,0x3d85f0b816e2c853036,0x1822fc5c8b7,0x1822e45b8b5,0x1f22e45b8b5,0x1822e45b8a9,0x1822e45b899,0x1f23045c8b7,0x1822e45b839,0x1f22e45b8a9,0x1f22e45b899,0x1f22e45b839,0x1822e45a8a9,0x1822e45a899,0x1f23045c8b5,0x1f22e45a8a9,0x1f22e45a899,0x1f22e45a839,0x1822e454899,0x1f23045c8a9,0x1f23045c899,0x1822e44c839,0x1f23045c839,0x1f22e454899,0x3e05c8b61682a04c038,0x17e2f45d89b,0x17a2ec5989b,0x1f62f45d89b,0x1f62fc5d89b,0x1822f45d8b5,0x1822f45d8ad,0x1fa3045e8bb,0x1fa2f45d8b5,0x1fa2f45d8ad,0x1822f45a8ad,0x1822f45a89d,0x1fa3045e8b5,0x1822f45a83d,0x1822f45689d,0x1fa3045e8ad,0x1822f45683d,0x1fa3045e89d,0x1fa3045e83d,0x1fa2f45a8ad,0x1fa2f45a89d,0x1fa2f45a83d,0x3f05e8ba1682b04e03c,0x2023f4608bd,0x1822fc5d8b7,0x1822fc5d8af,0x1fe3045f8bb,0x1822fc5b8af,0x1822fc5b89f,0x1fe3045f8b7,0x1822fc5789f,0x1fe3045f8af,0x1822fc5783f,0x1fe3045f89f,0x1822fc4f83f,0x1fe3045f83f,0x1fe2fc5d8b7,0x1fe2fc5d8af,0x1fe2fc5b8af,0x1fe2fc5b89f,0x1fe2fc5b83f,0x1fe2fc5789f,0x3f85f8ba16c2b84f03e,0x2023fc608bf,0x400608bc1702c050040,0x400608be1702c050040,0x400608be1782c050040,0x400608be1782e050040,0x400608be1782e058040,0x3045f0bc1702c050040,0x400608be1782e0580a0,0x38c62883,0x38c63883,0x38c65883,0x38c69883,0x38c41843,0x1b234464849,0x1d234464849,0x1d236464849,0x1d232444849,0x3a06c0c918c31044048,0x3a0680c918c31044048,0x360680c918c31044048,0x3a06c0d019231862048,0x3a06c0d019231862088,0x1f23a46c8c9,0x3b06e0cd1943104604c,0x3b0680cd1943104604c,0x370680cd1943104604c,0x3b06e0d019a3286204c,0x3b06e0d019a3286208c,0x1fa3b46e8cd,0x3b86f0cf1943184704e,0x3b86f0d019e3184704e,0x3b8680cf1943184704e,0x378680cf1943184704e,0x3b86f0d019e3286304e,0x1fe3bc6f8cf,0x1a233c66891,0x1a233c64891,0x1e234467891,0x1a233464891,0x1e234466891,0x1e234464891,0x1b635c6a8d3,0x1ea3746c8d5,0x1ba3646a855,0x1ea3646a895,0x1b23544a855,0x1ea3746a895,0x1ea3746a855,0x1ba3544a855,0x1ea3544a855,0x3d06e0d51a43104a054,0x3d06c0d51a43104a054,0x3706c0d51a43104a054,0x3d06e0d81aa34862054,0x1f23d46c8d5,0x1fa3d46e8d5,0x1ee37c6c8d7,0x1be3646b897,0x1be3646b857,0x1ee3646b897,0x1ee3646b857,0x1be35c4b857,0x1ee35c4b857,0x3d86f0d71a43184b056,0x3d86c0d71a43184b056,0x3786c0d71a43184b056,0x3d86f0d81ae34863056,0x3d86f0d81ae34863096,0x1f23dc6c8d7,0x1fe3dc6f8d7,0x1b235c6a8c9,0x1f23646b8d5,0x1b235c6a899,0x1f23646b8c9,0x1b235c64899,0x1f23646b899,0x1f23646b859,0x1f23646a8c9,0x1b235464899,0x1f23646a899,0x1f23646a859,0x1b23544c859,0x1f236464899,0x1f236464859,0x1b23244c859,0x1f23644c859,0x7c0d91a83204c058,0x7c0d91ac3204c058,0x6c8d61a83204c058,0x7c0d91ac35064058,0x1be3746d89b,0x1f63746d89b,0x1be36c6589b,0x1f637c6d89b,0x3e86f0dc1b63486505a,0x1fa3746d8d5,0x1fa3746d8cd,0x1fa3746a8cd,0x1ba3546689d,0x1ba3546685d,0x1fa3746a89d,0x1fa3746a85d,0x1fa3746689d,0x1fa3746685d,0x7e0dd1a83304e05c,0x7e0dd1b43304e05c,0x7e0dd1b43506605c,0x1fe37c6d8d7,0x1fe37c6d8cf,0x1fe37c6d85f,0x1fe37c6b8cf,0x1fe37c6b89f,0x1fe37c6b85f,0x1fe37c6789f,0x7f0df1b43584f05e,0x6f8da1ac3384f05e,0x39471863,0x39c71863,0x3ac71863,0x3cc71863,0x1ea394718a5,0x1f23c4748c9,0x1f23c4748a9,0x1f23c474869,0x1e23a4648a9,0x1e23a464869,0x1e23a454869,0x1f23a4648a9,0x1f23a464869,0x1f23a454869,0x3e0748e61c832054068,0x3c0748e61c832054068,0x3e0780e91cc39054068,0x3e0780e91cc39064068,0x2023e4788e9,0x1fa3c4768cd,0x1fa3c4768ad,0x1fa3c47686d,0x1e23b4668ad,0x1e23b46686d,0x1fa3b4668ad,0x1fa3b46686d,0x1fa3b45686d,0x3f0768ea1c83305606c,0x3c0768ea1c83305606c,0x3f0780ed1d43905606c,0x2023f4788ed,0x1fe3c4778cf,0x1fe3c4778af,0x1fe3c47786f,0x1e23bc678af,0x1e23bc5786f,0x1fe3bc678af,0x1fe3bc6786f,0x3f8778ea1cc3385706e,0x2023fc788ef,0x1e23bc768e9,0x1e23bc748b1,0x1e23b4748d1,0x1e23b474871,0x400788ec1d034058070,0x400788ee1d034058070,0x400788ee1d834058070,0x3c4770ec1d034058070,0x400788ee1d83a058070,0x400788ee1d83a068070,0x1fa3e47a8d5,0x1fa3e47a8b5,0x1fa3e47a875,0x1f23d46a8b5,0x1f23d45a875,0x1fa3d46a8b5,0x1fa3d46a875,0x1ea3545a875,0x3f07a8f21c83505a074,0x3f07c0f51e43905a074,0x1fe3e47b8f3,0x1fe3e47b8d7,0x1fe3e47b8b7,0x1fe3e47b877,0x1f23dc6b8b7,0x1fe3dc6b8b7,0x1fe3dc6b877,0x3f87b8f21cc3585b076,0x3e07b8f21cc3585b076,0x3f87c0f71e43985b076,0x1f23dc748d9,0x1f23dc6c8b9,0x2023e46c879,0x1f23a46c8b9,0x1f23a46c879,0x1f23645c879,0x4007c8f41d03605c078,0x4007c8f61d03605c078,0x4007c8f61e83605c078,0x4007c8f61e83a05c078,0x4007c8f61e83a06c078,0x4007c8f61e83a06c0b8,0x1fe3f47d8db,0x1fe3f47d8bb,0x1fe3ec6d87b,0x2023fc7e8fb,0x1fa3ec7a8bd,0x1fa3ec768dd,0x1fa3ec768bd,0x1fa3ec6e8bd,0x1fa3d4768bd,0x1fa3d46e8bd,0x1fa3b46e8bd,0x4007e8f41d83705e07c,0x4007e8fa1d83705e07c,0x4007e8fa1e83705e07c,0x4007e8fa1e83b05e07c,0x4007e8fa1e83b06e07c,0x1fe3ec7b8bf,0x1fe3ec778df,0x1fe3ec778bf,0x1fe3ec6f8bf,0x1fe3dc778df,0x1fe3dc778bf,0x1fe3dc6f8bf,0x1fe3dc5f87f,0x1fe3bc6f8bf,0x1fe37c5f87f,0x3fc7d0f61dc3785f07e,0x4007f8f61dc3785f07e,0x4007f8fa1dc3785f07e,0x4007f8fa1ec3785f07e,0x4007f8fa1ec3b85f07e,0x2023fc7e8f9,0x2023fc7e8f1,0x2023fc7e8c1,0x2023fc7c8f1,0x2023fc7c8c1,0x4047f8f9,0x2023fc788c1,0x4047f8f1,0x4047f8c1,0x2023f47c8f1,0x2023f47c8c1,0x4047e8f9,0x2023f4788c1,0x4047e8f1,0x2023e4788c1,0x4047c8f1,0x4047c8c1,0x404788c1,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f03dc7b0f41e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0xca894,0xcb816,0xcb896,0xcc818,0xcc898,0xd28a4,0xd38a6,0xd4828,0xd48a8,0xd58aa,0xd68ac,0xd78ae,0xd98b2,0xda8b4,0xdb836,0xdb8b6,0xdc838,0xdc8b8,0xde83c,0xde8bc,0xdf83e,0xdf8be,0xe0840,0xe28c4,0xe38c6,0xe48c8,0xe58ca,0xe68cc,0xe78ce,0xe98d2,0xea854,0xea8d4,0xeb856,0xeb8d6,0xec858,0xee85c,0xee8dc,0xef85e,0xef8de,0x1e1,0xf4868,0xf48e8,0xf686c,0xf68ec,0xf786e,0xf78ee,0xf8870,0xfa874,0xfb876,0xfb8f6,0xfc878,0xfc8f8,0xfd8fa,0xfe87c,0xff87e,0xff8fe,0x100900,0x6b8a912a15c14815,0x5b8a91320dc14819,0x608a913210414819,0x6a8a913215414819,0x6b8a913215c14819,0x788a91321c414819,0x7a8a91321d414819,0x7b8a91321dc14819,0x7c8a91321e414819,0x7f8a91321fc14819,0x608af13210417819,0x788af1321c417819,0x608b313210419819,0x608b71321041b819,0x7c8b71321e41b819,0x648c113212420819,0x678c113213c20819,0x6b8c113215c20819,0x6f8c113217c20819,0x788c11321c420819,0x7c8c11321e420819,0x7f8c11321fc20819,0x7c8c91321e424819,0x7f8c91321fc24819,0x6b8cf13215c27819,0x6b8d513215c2a819,0x748d71321a42b819,0x7c8d71321e42b819,0x7c8a914a1e414825,0x648b71521241b829,0x648c115212420829,0x7c8c11521e420829,0x6b8d515215c2a829,0x7c8d51521e42a829,0x668c916613424833,0x7c8f11821e438841,0x6f8cd19217c26849,0x7c8d71921e42b849,0x7c8d71aa1e42b855,0xb,0x8b,0x13,0x93,0x4c018,0x23,0xa3,0x54028,0x1902a024028,0x1f02a03c028,0x1682b01a02c,0x5602c,0x1982b02602c,0x1e02b03802c,0x1682b81a02e,0x5702e,0x1a82b82a02e,0x5a034,0x1902d024034,0x19c2d027034,0x1a82d02a034,0x2d030034,0x1e02d038034,0x5b036,0x60040,0x64048,0x6604c,0x6704e,0x6a054,0x6b056,0x60,0x78070,0x7c078,0x7e07c,0x7f07e,0x1a83202a048,0x1ac3202b048,0x1f03203c048,0x1a83302a04c,0x1e03303804c,0x1f83303e04c,0x1e035038054,0x3c038060,0x81042004,0x295205,0x81843006,0x29f52b,0x29f207,0x150295a07,0x8284500a,0x15529fa0b,0x155aa0a0b,0x2b4555,0x2b5557,0x84849012,0x15fab4a13,0x1602b5a13,0x2c957f,0x2ca581,0x8704e01c,0x2d3593,0x2d4595,0x16a2c9a1d,0x16aacaa1d,0x8784f01e,0x2de5a9,0x16f2d3a1f,0x2df5ab,0x16fad4a1f,0x1702d5a1f,0x88851022,0x174adea23,0x1752dfa23,0x175ae0a23,0x2f35d3,0x2f45d5,0x2f55d7,0x2fd5e7,0x2fe5e9,0x2ff5eb,0x3075fb,0x3085fd,0x3095ff,0x31160f,0x312611,0x313613,0x31b623,0x31c625,0x31d627,0x8e85d03a,0x326639,0x19331ba3b,0x32763b,0x193b1ca3b,0x33064d,0x33164f,0x33a661,0x33b663,0x344675,0x345677,0x34e689,0x34f68b,0x35869d,0x35969f,0x3626b1,0x3636b3,0x36c6c5,0x36d6c7,0x9686d05a,0x3766d9,0x3776db,0x1bbb6ca5b,0x3806ed,0x3816ef,0x99072064,0x38b703,0x1c5b80a65,0x1c6381a65,0x99873066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x9a87506a,0x3a172f,0x1d0b96a6b,0x1d1397a6b,0x3ab743,0x3ac745,0x9c879072,0x3b6759,0x1db3aba73,0x3c076d,0x3ca781,0x3d4795,0x7a9]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x3ba335c2e90cd61adc36349a78d9a1d2c38449a5817e09b44d1c063011104760e38208821304bc021831900ae04740848330807f00fc010424b849a092c0a849a1837a0cc419e81ce933f010c08d499d84d2260a4cdc30f1333073c0ff81f2932f0cec198499584ce01ec045495b8086256a4c9c6730dc6184c3814991869a0dfc1bc498f80c6262a4c6c5390a9a114a4c5c0bf005a01ec0b4809281eb030c0ae80f486730ce419b80f30096042a4c4c4c50eae16124c3c691097e19aa327c64b0c9d26160e381d0930706f40e74445825611124c0c2b7055d25fe38784528ce30884338497d8a2e1b4c382497b88de148c2c2496b8b0a131c2c142bf8e220e22106c61712d507b615782b505860b1c02b81d303da083209fc0bf00f60abc15b82b9057e024c07b813f02a925e615782b7011525de179866c92eb030c07b49738c92114a4b8c0bf050e018c4b7c2af056e02224b6c0ad0c7925ae3718702916304540854883817602dc440c8ab116a22f4458484f81fa015a2adc55b0ac6114a426c69b01111a760618143029603ba34dc1490285182e300860b0c050c4e34d869d0625193e145864f051a2202350c7270e521904350831386260c2c184884c8627213c189888292bb160c2c2853912b925a61f7840292cf1a4439141fb821607ec0f94965860e042a4b1c6730eba1b024b0c5430b1e257e2af895d8ada114a296c4690a5a001c22948898ce61d74380440f8822103a1d4c3ad07521db4444495b8632046a4acc5830b0216324abc765074e1b02244c0e9091111e623c847b094125562b484b6891312244294953898a1d8c2c149518a86160a4a7c4c30cfa126a208c411010621ba4a6c5650b09252e26d85829293130c33a849a928f0a641044945898619e424d49438a5e14c443a8867107a210c31289418cfe168a207c863081e20f2245c48b10c524fe1fd8515087d11862308418927b14fc2c1493b8d8e1adc36049398ae6114a352c6c30d4a1b1a49bc0cb005203ba499c507081a1102497c0c3021519c601d8056881317a420485ea888b010c02b441f888a107c21f466f81b603c21a5c34b0dbd174e2e9863f0e1a18f216dc2db05b119a61df86688cdb036c06180f88c6f18dc49c46398c7224ba335c2e905ee1b0220dc07f08350b6e16d80128cd3147c251463b8782169a1e3c3c70b6118e649989370c6f24ec49e8941127d002e338800a8013002c33780088c6b002c33680088ba3002c33580088b9f002c3348008800f18ec00345cd8c72001a2e5c637000d172631a8006801f174400745c78b9e003a2ccc5cd001d165e2e5800e8b2b172400745938b8e003a001c00b0b32000a2c8c00b0b2e000a299c00b0b2a000a298c00b0b26000a297c00b0b22000a296c533000d132e2988006899314bc00344c78a5a001a262c4cb001d130e264800e8983131c00744bf898a003a25ec4c3001d11e6260800e88ef12fc0074475897a003a239c00308f2002a237c477001d11b623a800e88d711cc007446988de001a233c46d000d118e235800688c311a4003445f88ce001a22ec463000d116e230800688b3117c003445788ba001a22ac45b000d114e22c8006800b001c22b800488a3001c22a8004889f001c2298004889b001c228800487eb001c227800487e7001c226800487e3001c1fa800287df001c1f9800287db0fc4007400d801e0fbc00643eb801e0fb400643e9801e0fac00643e7801e0fa400643e5801e0f9c00643e3801e0f9400643e1801e0f8c00643df801e0f8400643dd801e0f7c00643db801e0f7400643d9801e0f6c00643d7801e0f6400643d5801e0f5c00643d3801e0f5400643d1801e0f4c00643cf87a2003a1e6c3cf001d0f261e6800e878f0f2400743c5878e003a1e1c3c5001d0f061e1800e877f0f0400743bd877e000a1ddc3bd0005000600183bb00010ee600183b900010d161a2800886870d0c00442fd85fa002216cc2d900110b5e00482d700150b5600482d500150b4e00482d300150b4600482d100150b3e00482cf00150b3600482cd00150a161428004844f089c0064225844a0032111c22300190886110800c843f087c006421d843a003210dc21b0019086610c800c831b0634002413b8276003209cc139001904de09b800c826b04d4006413382660032098c131001904be097800c825b04b4006412b82560032094c12900190306060800c817f02fc00640bd817a003205dc0bb001902e605c800c816f02dc00640b181620012056c005015a001a055c0050156001a054c0050152001a053c0a70009029600280a5000d028e00280a3000d028600280a1000d027e002809f000d0176006805d001d016e006805b001d01660068059001d015e02b800c80ab003402a800e80a70034029800e80a30034028800e809f0034027800e809b0034026800e80970034025800e80930034024800e808f0034023800e808b0034022800e8087010c00640418082003201fc03f001900f6006803d001d00ee01d800c807300e40064037806e003201ac035001900ce0068033001d00c6018800c805f00bc006402d805a0032015c02b001900a6014800c804f009c0064025804a0032011c0230019007600e80008037006c00040198032000200bc001002e000a00ac001002a000a009c0130001004600080110005) (ReplayFast.packedGroup 6 0x14c429789e680fb092c303867b10e221d413f808510da164429882f70dbe1094200807d07e6116422a845706fa0d2c4ed8379074e0eac1af88730c16254c27589c08cf721d417582f910e5109643a827f017e20ec41b85330b2214c42378425086210cc1fc860b0cf60d7c404881b06fa0de41ab83a710ee21cc2e9895f13111b7e42b887510da173c00485910a5e17a42f385ef069e1b7a33dc5910a62182c224807b00ca024a17bc871049621d417b83a710e50bde297886d0b221024125887510e220ec41b853305ee157c2b6839f10ee174c4b942f98cf619f417c49e780ba088c2d3c5a710cd0bde438824b05ee1d5c262887513ce139c1d5858693cf1d5c26283ab0b090bde3ab84c510da21c4297859108120a34303824b10ea02141ea83e307d611bc23582f713ce0eac2c5407d817e1644298807c93cf21c412588750a860e7c43b42f790ea09fc05f85cf0ba214cc2c885310a5e140428989c11086182c17b89950d0a0adc2d38223055e198414c89ca8c0f21c4125887504fe02fc042886d107620dc29985910a6214bc4ea8223073e0e9c1d58395075a21dc439886510f213142e98607051a17bc32485e712be01944f1808908020adc2a182af0b0e162c1f5846b0a021a944e086a70c16279614c886a93c710b421989888c0f14cc4368871049621d41cf8877072a21e42e983ab10ca0e9c43984c5075a09fc05f80850b2214c429784090bd201944ef8433011201d40ab83f308aa115c2c384ff0ad215c44e388530c1601ec303852b06be054406d848913c1181e2c885310e7a1cdc30349e1908621cc2e783b90d4a1b241f38691108a12724efc5910a5e21b42f4886513be115422b895893bf1644297886d0bd2219441d883700ea10b44ae45d3815a195c2e949dd8a2614fc2c749db90da164429785eb0db20d2a03ec995011601f430549d98eae15a42c749d78d221b224eac5310a5e168c43349d3879e16fa124c5910a6209224e8c3e70d811a5e34b831110d1131e41d8837098e25f24e7c6b713890c16299852f06020c0c18288691096164c1e346b7898212f4421884b01861ada4e6c22d0025272e2e0886a9393126c42145a988b21002167c5910a620b3a2d1c5a307ce16a24e3c4f51381271643385310a5e00341f285a693870a9433088789383000441d828e934f16cc43449818932210a4bec46908a524c61ef85b0903b0a8c14c86048a6f0f6c2d9441d8a6214bc02e8223074a16a443343a5844e088c439867310cd0b461108868849721b43078871010a20ec41b85910a5e092c20486d30bce01941fd83ff05a221943b58517074a0e7c1d3839510ee21cc43c85430c7e13144af858a874b0b4443285170ed60a34369860f017e25f432387010dc621dc43c8643054e0e5c4348873044219cc433827d12dd0b46146860f017e1644298839907460ebc1d5887910ee21cc37189a70c8619cc33b886910ce088413e808903be0adc0e882af049309243308604849721b43078871010a1644297885704961b343b085e70bd61164146864308020b444348433085a088420e8705074a1b8c432839910f110762c88531072a20743058878874b1d8405f87050e021b8c43c8399054e0e5c439888912a619dc33a88670a922702125c0bf0b2214c443b8295074a0e4c1d0839f074621e443988650dc6131420e852312f61c0c4c985690ae2159433b867510ce214c421827d044604ac06d80f102b20ae40f081d10496181433082ae883b219443c80bf0b2214c449886570cbe1974330886b043a1074305899504ce260220ec865098a1b8c05f8001107620dc03e841d09ea142438185850b16264c33b8675135214dc43389c19086212c13e813101860abc15c80ee926321e437180bf000220ec2c885310c0a181c4ca807b04ce03fc15b8931083a117c3a186a710d608744a0c299055d24c643c84f50a121d0c38186a90cee19d4442c8530cdf210c327c12b0cdd01d643685910a5e102420085e880df01bc03a80128abb20ec41b84058aba159c2294401877220ec0328404869721dc43a886d0b9e00242c8852f0bd610241a540658802019442b42d190ae0ee441d8065084a1012147c07d0839021643685910a5e05bc0b2815f010a21d442b860f08121b4c2f3840107f6193c168828f12620242147c2b710e2219416880bf051d193e0b4884310ce0f0c4a0428f90e20a3443a860f0c9e21a411082af0ed60a9c147464f90e2190c43b864790ea183c3b58393051f25f43718878851b0a3c146864f0c8e2212498c0bf10e10b4613e8870859f117c2348602859b0b3416782d1124224a449a8925125a18de31b89309283219c298852f02de05a443a88430c2625024dfc5850e921d0c00389a89307087c4c149bd8a4226ee3a98584937300b40b4899501fe03c24cac0bf1329269e30786e3134d26de38385d90e0526d628c86cf0e0d0c9e193833085bb1d7c16e49b380b206d416ec5490b0502be05380af00250b6616c82dd014d26c602181290ce126be3a686910d8926b633a87510d8521fe29a854108a50d6e1af835b10c6159443c447d801a0f9443f40d588fa035442549ab87c20f6c43fc52f0a621692423c3dd07b6111c41e484588e6212c42b80d509050be617c884505ea211a17cc2f705f221fa4d4c46b08da114a35bc13905da))) ((.seq (ReplayFast.packedGroup 6 0x19d41d0887280df219441d883712be124a00cc16510ca05a442184c102be215c0b7887502e220ec41b80190ea601bc07484930a82257a037c01910da21c401f886f0c7e172443b806f05320072037c86d0c7e21dc2e4816f10ea059443280190ea621c4146803f02e2057c42b81691086021411186d310de099c05f80b500f6164429782af056e0b0c16584710bce186c00e81c7049e07441b686830e0d0076299853110d616ec35383a110e50066436887110f2006431f839310ed00660af886d007e21bc03d80b510e202fc133885702de05940b8886502d2210c260828d10ea0214111887905360abc15b847106ce0b2c12781cb0da6164429785e70c3e024400c81c710d60b1424b84cf01521924322845d00de21dc4348583003a1d9c0f9830510e5133e01f816510ca05bc0b8815f10ae05a442184c110de21c443c829b10da21d4042807b04ce0d9c14680bf04460abc165824f038e125c3b5886b10ca20ec41b849312d6160c11784530a86118c32984c78b260d5a24bc3d507d611ac33283568927219441d88370b0a162c29a89a888e301941fd80908347068c0d088790d52214a232c1c7049d11560e380430411109626084c510860bb4439437b8076212a1abc5330a62272a1a4c4010dbd0d16289893c85eb1ab421242558076042a125c35706f108be2c184c70b0902d64388033005e00b442180ab10e621b404283a710e902ae43385310a5e19e400785a4810b219c33f807d8c36275201fc86d0a6214bc01f802f005a219c421860d0b4619e433f887310ea0e9c438403f90da1ec429987a90b221ebc29887a50a5e1e8c31a85cf0772002441d8837108202143ca8871017e092c3ed887504fe1ee403e860d0c221f0c3d388670efa11541cf83a707560e541d687df10ee1f4443987a110ca1f843f285d309d6131401f85f30bea17c4330865d0cbe1de43da87d70f7e1eb405581410f16054c3cd80e90a2614143c7879301661e0405a83f50152192423684cf0f7a161c3c687330e7a15c43ee87270e4a1f3c3ce85d9069e1a3c34886930eea11943e987ab0f12211425487c907c21dfc3c386a50ee2125c3c140b587560e541d6839f10ee0e9c439814110ca13140a980e90a0a02cc2898853107620dc4af84530b0e1c3c1f183eb016a1d220a9c83b106e26320a0c865098a20ec41b86a90ad21d2438789a908a615342c340ab90e62194262886710ea173c2e8884305e61a1405588530d5215a405387490e321b22055c84310ce088c299852f008604ac06d80f1057203f40f082af00ae073c146803d03e221a434785ae814f13140a0403f90e2092c43a83a710e60eac43284c508aa13ac299886d073e21dc2e983ad00fa183443382230f4e1f0c308827f017e02142e785d1014e17dc2fc83630dd61ed4055854301d2144c42182f30d0a00fc42981418d5215a435283eb0b0d00fe43a884305e621b40008043007e04ac06d80f101fe0dfc07e808906f2015c0328141003103a6432883b106e162c2c1846d12bd02ae43a83a710e60eac43284c5073e21dc1d68395017e21b441d883701560f8c1f5846d1352257c38785390e8a162c354852b10a602cc05ac0b50d721c942ea8728816b215c1d388730756219426283b9073e21dc2e789570d1e1a44434884b108a26c4094849d01fa25da059c8530002174442080e881571e4c3bc887506c61f041d388730756219426283b9108200041cf8877075a09fc05f886d0c6a173c2e88009107620dc059895f12ba161c29585390a92133c22988450f1a02ac23883d907a60f441e683c90f5a1e2c42984a90f0e02d417a82f3093a03a6074848c816b173c1dc8875073e21dc1d58865075a0e9c43984c5107620dc4af85870a9221143bf854f0f321e2443684010eea1e7c4ae88570f1e1f543f283950fc21e843e887df0efa09fc3dc87db0f2a1ec429987a90b221ebc29887a50a5e1e8c3e280b5051a190c390871b0f761eac3e589570d8a1f7424984970d561e043c187cd0ee502d62a4884b10ea09fc05f886d0a66164429783490bca0de438e837b0b6e26c443440b390e62194262887710ea02a4324854d0b0e1cb439b85690e4e1c9442985d9069e1a3c348846510d2212c1f089b10d4a0dec33d8378814f21c41258875074e21cc1d58865098a1154275853310da0e7c43b85d3075a0e5403e860d10ce088c308827f017e02140018835107220ec41b85910a62202405885650abe15c42b6895f0ad217fc4d480a90a9a214c03d835f132a0a640e38959008602d40ab81df04ae0adc15780b303a2054c12a82f3050a0d14421822b0a2608bc42b813d014d202643284c510da20ec41b85910a5e1d1c38789a91312161c273854d0e361c5420085e489b304bc4ad434990da20ec41b85910a5e0d3c1a485e510ee100426c89608163117c4e3409b90e61b0c36485c710d207cc188869310ed0066058801900dd00fe03c81c901ce022c04d803e8db715242c3457d90ee21cc31a85cf0d921b0c34b85c70d3d15d62be857508a5170e3a689d68b77170c1ec85ba89d714cc298886b0cba13aa303c86b09d71a9c2cb85c288ab21c41258875072a21e2212c5330a6221ac2cb89d280df20fc0018835107201ba1a7c6db069e215a03ec871049621d403e839510f101f6125887110ea01f41d5886485ef) (ReplayFast.packedGroup 6 0xbd423b86a908ca071c36485c306ca094c0e9868f10960a1443481330ce208ac0df804113990d9e01f886f016a21c400c886d083a01f403d836d0c36187c2fc8873017e099c04580ff0df604fc43b8761098a148428b884310ae0d9c429812b01b603dc06180cf1096152434886c107c212ba1b3c07d0a2e00fc43780b510e20064436841d00f60db430d861f0bf221cc26280bf04ce022c15b825710ce1bdc37d813f10ee1d8436685910a5e0bd414c8465055e0d9c14688790bca1aa42b484010d861d0c1f9844d0b2e199a2fcc0bf00f6099c04581df01fe219c1d7839710ca21e429085171086215c09c82ed0d6e26e432783b301ca214c4358569079e1ac425b436d90da04fc43b86cd083a099c05f85910a5e179c2f5806508b210cc146809308020adc28b8865075e13dc439413f90da107413380bf052a0e8c1c9886510f2148c04582b701520aba03ec86d10e2107400c803f10de099c05f80b500f614cc298807d027e022c07f81df04ae0adc2fc88730c0e21dc366842d0c36191443c836d10d60bd42cb86a70b7e214c1eb89ad0d4a19dc337436d90ce1da443783b308ca0dd41b6464584ce02fc43685910a5e0a6c1cc82af10ca0a342f2840108da15344a94607883a21bc14a839310f202a415745f990ae21b42c8852f075e0e841cb83b110ca21dc43c86cd085a186c43386b70b5217dc2f28401089a153407445f7907620dc31f864912bd17d643585330a62021439c85ba8b53219443685910a5e16142c5846d08d610040a9863f0bc910b643685910a5e179c2d485ea827f21c401f886f10da1744004883b106e1644297861f027e0f3443984c30ed219d425688770d9a179c2f587010e160fe4216863f06be200c1d586ef12ba2192256c8730cea1da426183bf0c3e0e8c1c9839f10ca25ec43c87010e0611bc2b28569010a256436680b30afa1b2425684a2879b21b430f85910a5e0ebc1d083970762219443b887908de130436689bd0b0617ac2b6863f02a504fe436861f00fa215c438841d003200fc4378267016a210c2fa88730ed20f341ba86770e021c0c3668877052a0e8c1c9886510f211bc26289890dca15a42b8808510a61b0c09580db0b2e279409f43cd908617d4439886d0c3e01f442b8871083a006401f886f04ce02fc05a85910a5e17dc43b86cd0bce17ac032828d131603fc15b864f079a0aba2fbc84304ce0a541d1839310ca21e423789890aca15a42b888530256036c09f80a9853202a22fac86d0c3e01f442b8019007e21bc4388267016a20ec41b85910a5e0ebc1d083970762219443b887908de1b342f385eb00ca0fe431f898b12ba03fc4e745f18b7e21aa232c29908c9176617682f113a917560078497878211f633985aa87672614433407d90e201f443283b3075e21ca1d9c07d10ca21c405f80b5007e21bc03d8267003211c404582b710da10742c8852f0766102414684f6879b214c14c82f4876701f44328871017e02d401f886f00f6099c00c847101160adc12b81df037621b4369841d0b2214bc30d84f710ce0a342f283ff07560e8c1d98399055221e418281c7049e07441b6c36d0cee1c1a182c87710ca20ec41b85330a6221ac17a85970d4e214c2df85bb034204b41e68659036e114c2aa870f0e4d042617a885280fb21c405f80b5007e21bc03d8267003211c404582b710da1b4c20e85910a5e01f4260810908fa1d9c182447d80fa13040848871075e21ca03ec86d1086125c23e85d510e60bb4178807d10cd1756421849708fa10940848871017e02d401f886f00f6099c00c847101160adc43686d3083a16442978767060b13dc14685e507fe20ec41b83a3073221dc43c85430e4e0c1438789a912c113de2998531055e0e6414c829d099f181c43c449780b604dc084447d908621c405f80b5007e21bc03d8267003211c404582b701fe21b420e85910a5e03c406d885308ea042423e8409051a0ebc43982f505320aba23ec1df10da107430d886703a2071c17a83af10e50bd617a886a88e321b436985910a5e187c1fd85e6884b131443984c110861094178817188fa219a084c86d0da621c420e8019007e21bc13380bf016a01ec2c8852f08e217942f3828d0c3e022c15b810910f21dac24b817108ba03a2238c86d0da621c420e803f10de099c05f80b500f620ec41b85330b2214c429783ff08e2095c15b849710f20d9c14d8109049e0a342f5861b072e219c439876d052a071c43b886b0a861c9c4a985970b1614b41ea85c0892f21b4369841d0ea60c14037441d8446107430d8866860b0adc0b88305055e0a5443b85430e1a1c9a182c5330b220a6414e896d003a1c3443b4171856e0a3431f85c9055e21dc14c801c821300fc437887104ce02fc14d82ae81530a7400e408590de1744004836d09ee1cdc3774019807e21bc4388267017e02d403d886d0ba200242c8852f02de05940b8816902be21d4432884310ae021426086d3044600642f28471013a049419a80a910f20d9c1cb88730eda0e4c33a8877136e150c37784f70b1502a6432884309821d4c05485850b160f8c2a184db093221dc33a83a110e502a643287531086130429985310ae215942b480b310a602a42c183d507c60fac24d894908f21a0c439884b02120b2e43583570b8a16fa054c8430982150c26d8877093e))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x1b3443b8871083a0e8c1cf839310ca21e4262846f0a4625ec4b5856912be095c42982d1108605740ad86770e061ce4396896c82b70f34421803104ca193c12781e10e721964381886b0ce60eca05ac019107a06fc1e6886d077220ec41b85910a5e056c43a822f10ca1314237876d016a11c443b85ef0c96190c31f864910e2179c434822305020e541fd887910ae099c2fb85070a3e10bc2118587108610c42a4871b02a600c417982a906be212c1ff803b04260ae40f083cb055e012423e866308ce21ac1f6800f076511f643c85d100121d1c3a286f10d561a9c08e84ea88e30e7c438422f875621c20adc019107a06fc1e6886d0ba200242c8853108e21da442b815b10ca1314237852312f6160c22e847d10ee1b3431f887105ba17dc3908153045e157420e884b10f2117c2b184630ade214c0948395072e110444487010e0a0f9c01983bf0cee0dac362835710861bbc192804301b6180c08d826503ca0eca23ec865098a1da441e846f0a46160c22e896b12f620ec41b8871083a0e841cf839310f215a44af825710a61724168884302ba093c33b87010e0617743718085087e0f9c361424f879a210c01882650a6214bc33781e1003a071c1d9824f001e11f2168c39f07421da441e83bf0cea12b422085fd0e05056e00c883d08e2215c0df8769079a21b42c8852f02b6123c366864b0c8618fc32488710bce21a420e80c1075e0eac1cc8879099e143c294842301ca210c09b843104ca13dc16082d108ee12fc429884b0342064429181b685a3030413284f7056a210c018813709ae19dc27a822b84560b4435244f58552099441d883707b2003c2cb886b038e07b402188530d5215d425b44318b2214c421844d7908600c4060815b04ca13dc15c82c30cde0ffc429884b05ea1aa41d9800f135d133e06088890e021c1433a86770dc6210c437803104ca13dc15c82c30211123e43b83a310e1118610482150235039642180010ba2210407243ff81860ffa084c3b30cde0422208c0011076104423044458b2214c4302886e886b215c2a189528867000441d84f508be1062218c60b10dd0f36433800f007d0db633d85cf0ba20f041df868486cf0b3c43743658d5e0c94429434390d21a5412842eb8cea210a142c3bf108506fe00c883d10da20ec41b85910a5e21cc43883a7075e0e841cb83b110ea219443b88790c3e11c423785230d9a04ec42b83cd0bd6210c321863f0c9217dc0df815d10d2099c2c484bd08ea27142a7884b10a600c418380c3007622c433642518a6614bc12842678e9e257212dc03110850946128886884af20ec41b85910a6221bc11686e308a6195c30242518b5e0f842da424f80660f040e8422d8b2214c4437840b0c150396072848e837f20f430f85d9027e210c1df8683087e1774380413b8ea604ec02d81be844b00c41d9403f8a6214bc01f40b5816a20f20e6c5bb10d506fe097897b02cf15a4429413f85d604fa05ac16102ce05ac42b886510860efc49f40a7876621aa03ec5310a5e0174112803f8c76219a00cc03f10de01ec05a8871017e099c00c807d10ea0d7c0df82a9014e0e9c1ca83ad07560e7c43c886510ee131412d808b0c5e027407f8257056e003c12883670456087433d82af050a0732115c6c10d861a3c34886a910d2212c4d88852839b00fc437807d10ea0d7c03d887104ce06fc15480bf016a006405383a7075a0eac1ca8879073e21dc12d808b04ae093c43284c50c5e03fc1b381cd06ca0944007837d107e000c41a88390b220de41a1822b045a004c1b68679108619bc42986a9135e212c06283ff826203ba1b6c00f0a6214bc36185a50d520f0c4424367801e21ac17a86a710a61b0c33d86790cdd0d96007886f0b3e119436182d18d4e21aa12dc865098a21bc133886d0a661644297861d080e10f421a88670b0a160c111856d0bee054c2f2870d0e3a25b432c873d10d61b2423281c70cf6096c0e840a7807e21bc43881bf055201f443a801904ce02fc05a807b10da0e7c43b836501160adc053828d0c860b4415740a790e202fc05a803f10de01ec133801906ca022c1be8257037e01f443a835f07562194262839f10ee0e5443c83ad074e21b42c8852f0812276c03a8379089a11b42a6867b13be161c4ea80a709fe119417980b310d61a9c4f0436590e201f443a81bf073e21dc1d58865072a21e443685910a5e0d942f785f713c6179a1b2c07d10ea21c41dc803f10de01ec05a826700320d7c0df83ab10ca11bc262839f10ee0e5443c83ad017e21b42e785910a5e10244ed85e900ca10cc21889e30126160c2b285690ae2055c1be854910a602cc0a88379108a036c33d84a310850aa614e82a8860b0df404942a98a6614c414d8299099d06fe03e887510e20e9c439419590ea19ec09fc2e713a901f600c803f10de21c413380bf016a01ec43685910a5e107403e813f10ee1b343b0836d0c36187c04581bb013a077c15b85f910e60d9c432839909ee21e414685e5037e214c09681a1036e0aa442b8191032a259c42542a990ce21dc366851907fe135c42183050e46071c222868f03a607c443441bf90e200fc43780bf04ce21b420e80b500f6006403e836d0c3e022c15b861b0bf221cc1b3886509ee0aa41cc887904ae077c04e88670df604fc43b8761107e000c41a88390b22) (ReplayFast.packedGroup 6 0x1aa439a81dd81c213e2053c1dd00ad01fe03284d7107a042400c886310da1da4438839507560e7c43c886510ee131428485650d9a0fe2032c10909ae20f420d801910c621b441d88370b2214bc43a876900ca21e403f8865098a142443880bf083a0a9c1c988770d9a0d3c2f586030bca188430d860f0bee219c437858b0b061c9c391856107aa0fac236869110a614b44258357039a071c4d8804304220ad40ee820f055e07ac0e9407f80ca21e41cc887080cb042443a876909ae20f400c886310da019443284c50a1215942c5807f10ee1b341f6407f821221d4436801910c61da403288650a12046433a88430cee19cc262824f10e2107402c847b09ae20f414a80a700fe05ec437864710ad046637287030bda10ba053c86d10e2107400c88630dca135c41e81090ce619dc433827d00fe21bc307886f10e2042426b883d083600644318431088a105c4e1897880ff135c41e887110ce09f4084841b05520ecc16182ae80cb21d400c88630dca04243b484d7107a21b443883a310ee1b34032851103020bac383406590e2042443a886d0032218c37283a310ee1b34216860f10de0aa430d8621083a135c41e80bd0ed2106c2c8852f00fe180c2f280650112027408981df056e0abc053842f0a1a140c4218857080204dc22b87230d221a4c42581910425029e43384d7107a02f4084841b0a6614c433b83b3091e029c0e7886b03e21a9c02b80450b7d01fe43a886d0032218c3728871074621dc366842d0c1e21bc30d88670c420e641d7841d09ae20f405e81090ed2106c146863f0c92190c25c886905820adc15a82bb0586022c03f85e70a12143428186fb1086215c09b84e908ee12fc429884b032200ec0618671036e046408644e990da190c43486490c7e0a34438810909ae20f420d801910c608ac27a84e901c21aa436487170e91179e43a886d0032218c3728871074621dc366842d0c1e21bc30d8621083a04243b484d7107a106c41d88370a6614c438386750cee0ecc43582f50d4e03842dd84f90cc624e2216c10910ea1da426b883d0032218c38285030859135e084801910c621c426b83950756181c43c44d790e2042400c886310da21d428787690c1621e41cc839310ca21dc262846f0bce254c2a684d70b09182e08488750ed221b430f801910c6143c43886e50e0a1b3443b83a30c0f11c4432460390d21a3c12841b98372015a300c71d0d8117e61e885be87f70a144c0417982f211bc41e817d030a215c2a1858a82f316142c7817907f517de41e85430a9a10022f4c5491089179e43685910a5e187c36685ea8bbb010c43545c387a20d5a2dac21100ad16be43a867b05e6219c30689d48b5702fc438426584ca212a2d2c12d10a5133e3a68691099d104e43786eb0b2214c420985758cbe17fa2b7c86b0b2e0d5a1e1c3c3128902ae0558866834f214c0218323025a069c08d455d87820ecc1ab453d8a6214bc2d2886689af18fc14044cf8e1e14f43944255861e095225cc4f710e106fe298852f037d12b61f583d5092714cc298886b09231a9c2df448f825a04dc429884305ea19e41d9428d851a21c21a7c10910ca131400c886310da18fc3248281069d029e0078597014d0736299853106ca0c8c0e64485877e2522067c84310ae173c1dc8841019e121223ec4ab097111ee084886b0b2e006443188650a1213142998531049e1a9c1ea85be88e311bc28384678aca2622217c7510dca1c1a055c3c30155108e0778842883700cc017802d0156210a206c5b110d101d61a4883d10da164429785e908ae01d21d8c00110de20f441d841a8697219c33989d482130064431886d10e604241d882fb10ea186c2f6887110ce0ebc1cb82ef10ca0d2c43c43b1876221c2204c8650b0a162435b83fb8a86215a1d8c10910e60064431886d0b9e17441d383af07420e5c1d8887510ca21dc43c861f0c3617b4284834b0aca20f434384c107f3162c1f6c5430b510f2e36d884a8397072c16d434f907a124c2d4434b8a121b943a9870684cb11ec29f84e2821321cc0848875074e21c2084c01910c60424432876b0a12099443843498dbe1164168c83d069221b2070c853108600042e8884101c21242140c83b106e156a132c01910c621b41d383a1072e21dc43c86cd0dca1c12127c753129908be2b08852842700ec49741bf878216aa0adc5910a6221bc374840d0c0104261d78870816b21bc2068430803321b42c8852f003220f40df80b50c3e188c308861d080e21d4437886710e20d7c11183ab073e0e9c1ca83ad10ca21dc43c84c502b617941a786d710ae0584109851f108600c4179837906fe0e0c0844213907a219423784c5107620dc29985910b0616142a6871d0e2a257c2b2896d0e7a1044364836d088d056e432846f10f2219c43788750ba2002441d88370c7e19242fb82670b0e149428385150a3e152438d81530de2215c421884b0e8e00c417983ff0cc6078405340b5837e006441e886d0b2214bc1e680b5081217ac2f4885707f2056c43a834b13b608bc0b0876510e221941d38281072a131423788790426147c2118843086200c4179835f06f20dfc33783ff10a6212c2b486da842720f4432846f098a20ec41b85330b22160c2c282670e3a1c542b285d312da1cf420886c906da11020adc83d107620dc29985910ed2))) ((.seq (ReplayFast.packedGroup 6 0x24ba064c4810192212a34cc2770d0f0d341bc408d80c609840af807b01191a0e06d899e85b70dac37940df81ba037c16d419d833a152c424468181061062062c54909fd008e01180e301e1023e01480c501e50236046804f011d163606d84d88ab316142ac858c8ce312e423d88ce89ff160c27f85868ccb11bc499431b8a6614c418d465580320a2414386388ca7251c43546518c3e1b3438042b180320ee403480370561192e1ee83eb0b71192630b886e839708a40e5464790ce18944ea4645838e074a31fc5b90c771a8c2d846398b7221da01cc037007202ba18dc31b063217c231bc873075e21c2088c177134503f600c83b901fa215a03fc8670222166403f45ad806200bc4218529107901fe2d6807e8c5f21a4299853110d6164c35985f90b71188e00c883d04c2022c044807b00c6218c28188568c43260c433461d8d9e1c8a2dcc5330a5e16e20bcc1790aca218a2dcc8690b6216e42d9461b8c9a257a29bc8690a6614bc1f385368c1721a434c82508c0f150c42b801900da0ee441d854d0a86100a2fbc5650b1d17be43983af10e117a643383e307d601fc2d6853c82eb05d41ff448b8a8617a2244c03b03e50a4e422898085230f7c00680190a6614bc1488293134d103e43381710b5a27121dbc1630c9d0196032867a81cb039443143339356219a189c08710790be6244848a810f021c20742e18cee0be216fc3c110cd0ad6349831280270edc00942b385c20b7a02bc33300ad048e091805683b70ad402b409d813a015a010c1db004107661598020803f076400f410f821e007a07dc0fb003d0ac6158801e847f08fc00f40998132007a13ec27d11410b0616088a084fb09f444b427f84fe225a146c28d112d17b631b893485a30b4449445e78bce24a214ac29512510b46168892085d70bac49045e78bce248214ac29512310b46168891885d70bac48c45e58bca2462200c40111810fe61fc88c087db0fb4460436186c222d21a4c349116917ae45c88b486c30d84455434f869e22aa26bc4d711cd12e625c88e68b5f16bc4864295925a0a522f3c92d1249179648e89148bbb244448545af922624222d4c90f1211169e48389028a5b2414480451191fe23ea286c8fd11f113d647b88f289d323d447844d791de238a267c8e911c512e647588e0891f239446f447b91b62352216c8d911a5107646b88d08803233446343f9919623121f6c8c911850d8645f88b2869f22ec4594349917a22ba19cc8b7115d0b0645388a284ff09fc160428d84fe0a32168c63905a10bae49582d1924e247a14ac923123d09f645488a504f909fe44e889884fb09fc14a827c8583224413e4295912a223a146c893111d09fe44f889a84fb2234445422b82620ce2109c4c513b1083e0b2899483e3163c0f5c5650ad202ce05988628223219c2cc853c82131944226865481fb01b44b4407f8a6214bc2d3407589c21b72032c2ef0d02219a00cc01910c6042426b883d0836019443880bf074e0e541d683ab073e21e44328877098a159403a85010a0a215c42181eb0c0601fc07e82f310ce003c4ab822b130e14f4349811110960f8c09880c30076161c2a7810a81fb01fc00c886300ca21c41d5886500ea1414421850110ae142c1ca88790aca0424262839f10ee0eb41d384d7107a02fc20d81f10b0e084c1f583ff01fa08aa0f8c07f02120194438839f10ee07ac301801910c60eac43280750a0a210c28088570a1613141ca8879075a0e9c26b883d017e106c43685910a5e17dc2a485e510961c7409883ff12ae1b2407e85970d5207c203fc10900ca21c41cf887703d6180c00c88630756219403a85051086140442b850b072a21e42b284c5075a135c41e80bf04fe01fc20d886d0b9e17442c8852f0cf61a14107858708da11ac256840105a2179430686d910de084c1ff837f01fa0de44d8836110a61aa40a0870d0e91084e00c886300ca21c41ca8879075621942b283ad021213142c383dd00ea140428280cf073e21dc42582118d2212ba107c1090032218c03288710756219403a85050ba2173c03f867b0d0a003c1cf887703d6180c421850110ae142c262839510f20eb41d384d7107a02fc20d886d0b2214bc2fb85490bca212c38e813107fe1b1407e86a90d4e07c633885dd10a507ae00c886300ca21c41d5886500ea1414421850110ae142c1ca88790aca0424262839f10ee0eb41d384d7107a02fc20d81eb109607c42c383e307d6083c115853d01fa0bcc1ff420f80ca21c41d681f1073e21dc43685ef072a21e441b863f0756219441d801910c6159408484c50b0e26a43878729095a07ac425864310d2088414680750a0a210c28088570a16135c41e80bf04fe01fc20d867b0d720ffc3a282b905460aba0f8c1eb109621c4032839f10ee21b432188690442135c00c88630756219403a850100fe0d2431f828d0a0a210c42b850b021213141ca8879107a02fc13f841b0e42054c20982a9055e0ae41ff867b0b5e19ac007862e83d70194438839f10ee21b431f85ef0032218c1ca8879075621942b28109098a0eb441d8837099e15244d4858680eb0064431806510e20e5443c83ab10ca159408484c5073e21dc1d683a709ae20f413f807f10da14cc2c885850b160fac235854302a601d42d4863f0e1a174c38e896d0c5e0ec44ab86c50cf2) ((.seq (ReplayFast.packedGroup 6 0x73c0538217067a0cc415581ef041503be31b88650ea621cc43380eb005600640e1805d0bb2073c00a885701c60e8443b40eb803209a4438406b90e600dc0148867005600640e1800d07ce0f8402e83eb0772163442181390bb2073c0ff81e1002a215c4388287133202e41808309109621dc2a884af090203bc00f80f300c201ac075883d083e218a2c6c02910e21296439803710ce00ac00c81c3050e12941d38874894b0c4c4398867001a0f9c02e83eb0c6e21944de852103d625644e486c70bb207fc0e7431390e6219c006805d07d6173c2e880650d16073c31b84a503fe2194363895880530f9c00c800f0b3221cc4388869038a00dc189859d0b1a12c40148027074e250a2c6c871003216644348287001e09ac1368875107a18dc33f858c8963003c43988710032166443482870e8218dc258858d017e20f23a0c00f10e621c433f83a710e91636432887300ca003402e83eb0b9e174442186890ea6148c4bd824f12b215a42b888630d8e214c0fe858c8d8f21a405c81f310960c043a043138b3221a401b8019038a21c4007887313aa00ac1d7887100322754134800f10e6166400683e707d6000441d8865096202fc41e86c70ea6148c4bd8441087e25ac12789590ada0c4c22b841904ae20c402046c790e221cc1d38874896321c400c8869050e01742c88531022e0abc1d38299054621d4253c86f0dc6181208bc86510d200341f0805d07d618d441b8841058a0af405c81f310960c0418488770e9e15242c384b10d8e157c2b88853094e136408b804303b500461dc800100211e563e282e10f8d1e4e3e582b50f91032e09b80c1014d005600a80690196007a273c06b00c210fa011c079004603fc0454163826e058c27347798ece1314361477188de14542c1476d853a0a642e04765805e071c3b245f78e9e17da363c5690ed9015e098803b00ad1a36362868d0d8d1d962da82088ec3047443540fb838a03ea08ec21b0239053e20b808a828f018c1368147029e024a3afc1e1130503ee03480fa8e93049c39247418a9221da22ac86b04361152389c1270645065e061819702851bce09889748de3030c01d884f01ed11862e384608dd3142437487028dcf197c32b898c8d0706f411b44ef82d61bc416a428d898a1d9c4bd427f898a11bc29187670b050046146801104fd0b560b5864e852b0a5416a85ec8373086c01781b889cf036c07b432589ce161a191c68310a50c5e1928317064621cc43584c50b2e1b0a1f8c0330782073c16f428f90c60a3c41e43ef87de17843bc41a98352040409043bd888e10fc1f884ef08be0ef4189842108311b8642b87611079199e3af8770892b20f40af886289071a9c2cb89ae88e71a542e386c081031d0438987428043020401044658eca118634786c0800f1d0c3a480070ccd0e3e00784c30cf21a9212cc1310076076a04cc0150131094e10e80bf047b0274044423b8ebe1b3c1c785cb0e5108c62a186f283cf010c2304073847601cc11e40f98062036c095816b05e603e20abc5970d4e16f2005c4950ea6147c23784c10fee1fac3f4820d12f625643ca879b0016137438087070c5618942b488530dce15c40b480db02a2096443886e710ce11942fa400b89821d4c3f5897b0ad2002c06d885280171e5423784c10a3e1fac3a9897b0ae205a43f487f70772125406c84730dc2187c0ab81510fea1c1c3f9800b09060b7400486dc82af1b84315879b02ae079c4c5887083cf056437086250c3e18ac3cd87950982147c3f5875312f615a424a87f7041a05a401680d90f2604ac07c879f0fe218743d6825903ce217c42e885910b6088c0e3829903a608c412947ad80c621b23cfc79f00c621ec17688868f3f216417688608dc311bc260851f0fd61d4c24a87f70772036423987030e021b843f9800b09060b7436e87ed00311e6e28f8753092a1fdc106886e8f2b147c3a984950fee083403d886e8f27214403188548f071d4c106477d8ea2264a3bcc45908051dce03d826101250eee22b83bb09b6100a25ac70d12fd11f61e883e107ba1d5c2b486a90b0e11f436243d987b212d436242118a9208423b8c5490b151db63a78586839307240e9476b8ad226223b4c54912a51d860be89a48d931aa425b83d90d8507663ab86a90d91038e00683eb0a2e2542020c5230419005e01680170082038c03c81c903b11d162c384e70b091abe06186ae8133032c04c47358d560c64361431580aa014c18a4727898214144a646f186fe092a18ac315066117362c1896b08ae114a2dfc5c90de1028e2608498813f028c050809f0b99028e476848f085a10041b0834f014616fa2e6c3490b7f135c1fc88dd083916f62de85cd0b7d035e07880d701e51c960ae864e8e37133c46e841d07f20ce41a483ed014619c238bc3bf10791b5e23a86d68d971b2c00686c88c3b165c26286a70eae1b0a1c7c5430c390e1e1c3838e8df712f416e46f780c60d4411b46f38ebe160a378c5830b0a25ac22e897c8dbf00ec4b246d9805a1b62202c4750b06161422e84048db711d42b085848db305a432744e38a02138a082c105023d1396016817b07fd138e2a1858889a3139426884e281730c1c244405f8172017c04446d7880a161a046c08d06fa1a62369c063046d1abe0be806302851ab629f84ae8d3305f434c46a38272) (ReplayFast.packedGroup 6 0x8fc11b409983be07dc15b81d303ea08041574035817e04dc0c0808904a6077c0fb81d3040607d200dc06b10e200a44378617107a02fc00c80610dc6219c01581c300d2007c006805d07d621943a98099006e00d400d88691096171c43980a71086043c1768585039e149c0ef8088814f21943a9883d00321484393834512b20b7442b854b10ee12541a8884c813321940358871005221bc30b883d017e219c0158019038601a400f800d07ce01741f580991086034c29089bd0b8e164c0f5856910e621ac4e4885300ca010c09780a7039d026603588650ea621c4014886f0c2e20f405f801900c21b8c01581c300d2007c006805d07d6043c2c285170a4e215c04c8088821f21c4000883d017e21bc41d85910a6215b42b2828f10c617fc0b489c312dd034e432800d07ce0fac4218521137a07ac4e48949062501a613182750c4e186443e401f90e201ac0f7863710ca1d4c439800d07ce01741f5801907720a24145828710ee094443480e30c160ad42cc807f10ae212c0e1802b00d204d401a80d3003e043c08581cf03320bb44ac8521108507be00c85c710e20a1c43440ef80d60fac02e83e7001a00a437e86ff0df20a0c077801910ce070c01581ef075621c20f7c86710ca161412781eb0ad2218c4e4885305e6073c0f082d501f2207c25140ef801e21cc1d3887080d721d40358867001e21cc1d3887080d70064014887504f201742cd81c3005601ac43985970b8e21c44358869006e0a1c07782e105e60c040e983ab061103be035887310e200642e38869050e00dc01581c30052166c43a827900ba073c4cc81df048a0eac432875701de0aa443781ef040a215c3708069069a184411b420590ca00341f583450a26212c4ac830f0a8621da0f7c06b10e6017400c802910ea09e443885c710d20a1c015859b0386073c1d588650eae07840ff8037001a0fac2e785d110861a1400a809b10ae1aa442982d510c6140423340ef80ba0064014887504f201ac43988710b8e21a4143802b0b36070c0e782c3075621940f08037133200342e785d1055e0e7c05f8877107a1a4c238886301de210c34282d503b2214a077c86508e2171c4348037001a0f9c1f580190b9e0ee428f876b0ed22564059854310ae211400a84a080d721d41d38870805300a443585930b2a165c434886710e221cc01b80eb094a210c07783a710e900a603588690b8e21cc4388029074e21d2014c06b10d221c42e388730b2600a443380eb005600640e1800d00ba18dc432875303de21bc14c820483df01ac43485c70c6e21943a9887110e6164c014886701d600ac00c81c3001a017437180d103de08160e381d303be085c048897b0ad2214c021831902390246432800d07d6006441e8061017e0244044807b0a4e093c43141ef8dc621943a9887110ce03ac006805d07d60064000883b106e164429884310c0a197c32b8205039e0b0c0f7828910ee26344ac84ff0a460a3a102c5910dc614c4302865f08621d4c000883b05de0b9c02086e9051d07be4328871001a01741f5883b106e0abc1d080bf10ee20f44c6852312b103462c88531103901ae014886701d600ac00c81c300ba1644298803700d621c414381ef040a0b0c06880c1055e13dc15184a681a300a400c8867038600ac01b806b03de0814161875110e20a1c075800d07ce01741f5800110762194068886f05320abc05f883d0a4625ec23884410ada1a0443140d183de21c42c885310dc62074014886700d60064438828703de1d440e1802b006e081416185c700ba07fc0fa841f10ca07cc0f082170b2e03ac00683e707c20fac1dc82af065a012405f8209107a199435585230556218c04d876b09ce21dc33a86bd05c2214c00f830f10861c94068884b0d5a215a20fc86510e203ac00683e700ba0fac41d88370b2214c40e3820110de0abc37180bf0c0a20f432f86570a460cae2e6843e840b1d44438886701d600341f3805d0032000441d85910a6226740e982e1038e10c443786e30c0a092432f820510ca0cac0f58565051e148c02082f313910cae4328751001a0fac000883b131225ec284828e840b0b8400c8871050e171c006805d01820abc16281f303ea0cac101809b03b61aa42d241ef803201ac4388287006e00a443380eb0056070c02e887503de081417082f30602074c1d583099086171c00683e700ba0fac43287570e4e218c184858503d6253a184c01910e20a1c0b9851f0a2620f442b86e112e207dc10081f48603210c438800d07ce01741f5801903be07fc1d588650eae026c39386a90166126c28f85130dc1081643a8871075600640148867038600dc0358871050e171c02e802b01d6073c0ff81f505860e0c43a83eb0b2214c44328757073e21dc18082af05320a8c102843110de181405386ed0dd6218c184876b0ed2214c094884a8613219443a800d07d600640b98379069a215c2a185150b0e02c441e430190e20e7c43b88650eae078402980bf107a11c443182ab0a3e14540b98843126e215a155c865005600640e1800d07ce0fac1dc895909ce26cc2a1801f1096034c42b420b8c0e21da0f7c3a710e101ae439887100d60e9c43a406b8052219c075806b10e2164c4398037005600640e1800d07ce01741f5863710ca03bc42189bd0a4207ac2b489c910a6019409783190086))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x7840f282d50e4a046c43a88570042110421f8083086617f40ab40218ad201242b883b90002159443188531086036c02981e50236048417e804f03c21c9442b80f3089a00dc2c0855f0ada016441f86350b9e20d42e88839107620dc42083e707a60f9416f831b0b0621cc29f884b011e031c07781c706420b4448b85dd0b4e144427a809f004209f2077c53101dd043e02781eb0aca218c2b48853006e20f4066805d1086036c09f85710b02015402980490a6614c4087811b024e0cec16a872510ae045c1f383d307820ecc43585c10b8a16f208bc875107a0164220843f010610cc2fe870509be1b3c13f8877062a21ca087c04f03d61594431856910a600dc41e80cd00ba210c09f85710b0201640878441087e020c21985fd022e24fc0aa816b10ea055e38284df04fe1dc4439800d07ae0c6a0aac3fd10c6210c06d80190cde090c0ac815106be091c43a870509be1b3c36a877110ee0a4411c4117809e07ac2b288630ad2214c01b883d019a210c09f885702ba1c941bf8116827f006412e8870822f215c226883d006e15a4429856510c6160402c801901a6043c220843f010603f421985e30dc620cc382410f80aa013c29883e707a60f0418d83b310e603be0ab886a81a7006443a835b0d0d033642180190a4614540b6887510ae097c1ad809113220b5202ec83b106e257c421883d006e159443185710ad2016402e80cd001a0f941eb80d306ae11042fd8410819b016401b884300ba20ec41b895f107a15a4429856510c616042b6804f003203a42e6854108ba10fc42b83c105be14dc39280eb0ebd017641e856510c616042b681eb107620dc21285d901221734439887508860b840418041086500de2c085650ada0164000883b10de00dc43a802b00ba21c432b8431018202fc14780410a4601ac42180cd0bb219dc43940cd80b215b42c0803710ea017443785650056195c43880c1017e000441d8431051e148c035883712be197443588630ae215a406985cd019a0b7c21f40d390a6210c06d804f00b20f94262843f10e60fdc26c874910ad033600080590ada160401b887500ba21bc2b2802b0cae21c406080bf107610c4147852300d6210c020883712be15a4429886300aa013c00c85bf01d217342a0843f10ae168429b872503c22672035c83b106e130438b832a806f21bc2b285810ada0164066806b00ba00dc26080d3107a1c5c308851f10e2111c06085830c0e0e7c43b40d3817e21c202ec86f0c2e0172066c56910a600042b288630ae215b40f5804f107610c4147808701220334421803705aa036c0b5815906de0542066c1eb0aca15b4000883b08620a3c048808710de15a442988630ae216042af8059003220dc29985910a62130428f83bf019a036c0b5887104d6030405f8583087e173422b80ad0cae095c30286ed0e5a054431e83810bc2092c10540cd8aca15b4000883b08620a3c1df851f098207ac25088710aca15b4000883b08620a3c1df851f098221bc2c08059003220dc29985910a62030405f8583087e173422b84db015a195c07e86050bc21cb431e4091884a04fc43983cd05c20bcc421851f077e272201bc84310de14c429780370cf60bcc43385a30c2a01762d5883c806f017401b887680bb013c000856510c615a4429884302d619bc093815901b621bc2b8856d10761644298809108620a3c043815106c6181432e886b09b221cc262805c812315a402485710aca218c429884301b6014c027816b0cde049c08d81e10b02015400c85cf0ba221c405f883d0c2a219c4ce868510d218bc26c8873098a171c39a406b800220ec210828e80bb21cc43784eb0ad2214c02485710002159443180db00a6049c08d83210d560c7409081e102b207e40b5855f0ada1d5c02a804f009a20ec41c8837106a004416088ad003220fc31a85cf0ba200242c88531108210c414783cd010e03ac0a8815506b20d8c0c685ed0c0a21c42f38657018202dc4c685eb0ee20fb442b88cf069a11ec15684b909d2143429685a90bca070406682b30136073c15a84b10d8900de1cf8870805721bc000883b0b2214c437186050bfe185c14740298eae15a4192876a804f2504438401f856a0c4443b401b80320174014806b00d2007c00d800f0b2a1664312861310e618dc438886b10d220f44378299038a00dc05f8027022e0aba00dc019005201ac034801f00ba219c0e1802b00360244026803710d2164c087886b05861912048c01b10ce00ac00c81c3005201ac034801f00ba061c069809103a603bc0e3859710d5034e06088708123085c0ef806b003200a4034801f10ce070c015801b030e012400688650ea6034c2e3859310e621c44358299012204744bd831902cd034e03588650ea607fc433802b0032070c0148069003e003402e83eb10d2034c0f9801510ae145c118858310ee14fc187884a830f003402e83eb014e21cc31b886501de077c0ff82c3021e1b1c4ac85270a46188a087c05d0b2621c44f282ae81df18dc439886700ba073c0e982ed038e034c2c9886a814f219c02e859710e221ac14c81c7055e00d616181d28037219c0158019038600a40358069003e03bc00683e700ba0ee443786170dc6183c438883d00c202fc00d86370b8e1d442758869006e00d4421867501320224088818710ae1c1c4c086d508fe) (ReplayFast.packedGroup 6 0xd340da874510ad027e425804f009a210c1ff81150d45023602e8871017e20f429183a710e9020e1af808c80bb008402c801900ba03ac43380f3013e020c13d86291079020e2f785cf0ba2271404189d480bb008402c805d10e606d44c440f3804201644c480c110e10176010805500a601240278059003201740da898901f2045c425811d066e0cec19e8151001a0f941eb84750982214c42186d901b60c6c16a866f01ae20f4079811b023e21d442b814d020e1d4c31280ef0b1210fc22081bd0a8214d426f81d704ae1c140e386e308220d5a0a8c75b0b09045e0108059036a045a07cc02100b206d407c811d022e212a08ec02100b2262408e875b0b09047602a8053001a0f5c1ef847510a60c6c18a833110ee0c1c2dc40f9836a0174010804f00b20064299852f067a260c43480f9022e212c181830b10ee15640068930822f12f43ad858481f303e425e875b0b0903e64c480ef0eb61612077c8690c6a173c299852f001a0f7c31f40d9841a21ba04fc02100b2130405585ef0eb61612047c19b0a8a0672041c9bb0d110176433802100ba20f404187530c4a0d2c20785ef12f5020e43a83a710e1008601080bf10e1017605f8870806f214c42187130db1008601b856510c616042b681eb00aa013c02c8019107a017413180c70106131401087170a3e02ac22385db01de023c06c84a10786045c1d981c70706027c07c81b312b1045e275863281f301640698857036a252a06cc03703d6160441e805d010600842b68565018e1c5c02c851f088e023c43a835b01de00642ed80ab098a098c2b4885310c615c406d816b01b219a433c80f9049606d443b86070b0503e600c826310c601540278381070605440e8824d0c65036643a816b01b203e41bf80d310ae06d426d8770811f00642ed851f098a016433a8871011e19a2077c0190bb6147c26280590cfa19a4438808f8182160c22b84db01f9008604184c5107a00dc2b288630ae216042b480530092210c047811707ce0b7c01082e105e61874361887510d61aac19182150239008602e883d022e10dc1e083d307ce1594431856910a6210c06d8083098a00dc00c82630ae216042b68055009e016441d883710e203042c181550e4a215c43f80ef00420eca0aac85300aa014c024804f0a6614c409381e102360ecc35585f0822f210c041803700320174131883d0ad2214c2b28863009e045c29185150a4a21d442b813f05aa0dfc069413f85c2055208bc08f0aca218c2b488531086036c041856d006e20f402e80c70ae2014c0248059088e045c08d8215027e0b8430e811d10ea05561798867001e14f208ec86b0c8e21c4154811c827f15a402485710aca218c429884301b6014c08b811b024e017400c85db0106131401b8263107a16042b6804f00b220ec41b83b705aa160c2e688750c0e189443b815510e1045e02e80190bb6023c2b288630ad2214c42180db0106131401b8263107a15c42c0855f0ada014c024804f00b220ec41b86ab10e203042c185cd08ae181c07e88770a7e15f4170813f0c4a0554090811705fa13d40878511122e17742d3415580aa013c0f283b310d6196400e413f908621d41ad84ee822f00642ed88531086036c0298049107620e441b883500220b0441f884108ae03f429f884b0352135c46e841d07f2220c438410f8c6a173c2e8800912360b3414a82d0811f1594431856910a6210c06d8083098a15b401b883d00ba031c00c82630ae216040298049009e016441d88370a6614c4047810f088e045c08d84d90d5621ac2dd88710cb203042e641178032176c42180cd098a013c02c8127076e160c3038871074221da087c83d10860334027856510c615a4429803700320174131808f01b6020c26285710b0215b402a80530092016441d883707ce0f4c1e0831b0236049c0f283b70e4a0ecc2c1885701de21fa041c03700320174131883d0ad2214c2b288630ae2014c024804f10e6023c04183e707a60f6c1e0871705be0c6c42182ed01b6046c0f2833b13060c54084c5b910ed023e00c85230a2a147c292887510ae210c1ad834d05d20de41bf8724810717bc439856d0aca00dc41e805d018e15a442988630ae2160402a80530092016400c84470bb6023c42180db019a020c43b860712b200341eb83df097a16e418d884b060e265c08d40cd85da0ba4178864710e9020e0418872818f0004431883b08421a02047c51f00b213042c188730032176c303887701070e84438405d877220f401b856510c616042b681eb00b2173c02e84c10e2e147c220843f010610cc2fe808f00d6160c22680c710e6033425084db108a152443b83a110e103362c080590982023c2c1803700320ee441d87e7104e100c30384df10ee03343828874819b0e7c43840c78b02147c02c84c1011e160c01b813f0aca218c0f5801910760f3427581c710e2027c3f388270c0e0eec43b86690cea0e7c43a409f8982015402784a11292253c1e184db10ea074442b81610706034a047c0c110e1017602e80c110e1017602781eb0aca218c2b48853006e20f406688430b02016400c85330b22017404784250bb202442c1887310ea0b8438187010e721cb439b896d0ef2177c38f85c703de0422047c04f03d61594431856910a600dc41e80cd00ba210c06d85710b02014c0248059021e))) ((.seq (ReplayFast.packedGroup 6 0x1c4ea887305ea086c00c827310e202fc054829f055e0e44164839502130e6443982f5053e02a400e886310ea1d9c003870306d61c0400c89d504e611d42378583028e0a340d681090d821b2c2e3836510d20e1c0de88770462194436886d310ad042638e839310ed0076438839b10e20074283846f021213141cc8582821321c41cb8872803b21c400e839710e5007600c8007003a21d40ad82610a0e14c429783cd098a1d9c0848151092e055c43b854f0a92150c42588710536050c0b3c6010e01055e1c9887082a3106c00c82610b56025a084c39710e102a600c828b0151041e3208602803b0e54438400790e2001c43c801d072a21d2053c18502fa10d204bc00f014d0076084815108361314083801d10c6001c43c843d0876025c23780190b9e0ee4312876710e2219c05f829b0446029c1c9839910ee09fc36d87690462153c429884b10ae2114094814308ca1b044c088690d26030c143803b055e0aec08541438032215c031886710e2088c05f841b05c219d442184e502f6030c15c814b03c2050c1578233039d0426003810910f105460038879021221ca0a6c843090e2722084c39710e1041e003887910de185c43a839510e103e6032809f139100760038879003a21d41ca887081530a1c1448108803b00740038879087a11bc43880a902d2057c4218857098208c41c9887681531894433802f000e21e430b886f10e20a6c11180bf003a10f404b846f00320e4c1cb887710e6254c2a1885700c61dcc15b82af05160a1c301401d800e21e41cc8870800f00740038875075621c2003c01d0bde1d5c262843d085611bc004883b108221c400388630dca159427d858f09921ffc2668543074621da003c09701f2015400e85ef08361894433861710de029c43882a90eae13144068811100202a442986a90ad20bd436189ad100e1bd40728007079212da054c09701f2015400e85ef0c4a185c43780a902ca200420d843d08761fec33780b30fd62522054c16510ce21c4111841b003203fc15c81e10ee613dc11a81ce803b03e421e843b0856025c237875b028e041c30b862510e221bc4338223005e05340a880b3003221c402a875b028e214c433802f00f60554260895902ce21dc1448585044620ec41b80a9055e0b0c1d9898310d6007443486590b26257c22d815682cf0064118885700c6057c04980ff023d055e0aa84c112b2219c017875b028e214c02a815702b221dc118811f02be215a0acc8710caa219c1118055003220ec41b85330a5e02a415782c30766260c00e88690b7e16ca0abc8710caa219c1118019057207841578983015218e20aac867005e21c4111875b028e214c02a80190a6614c442181690c9e03fc15c81e10ee6263c1d981cf1306215c435823510d2164c15780a90eda21dc1eb823082a311bc3ad814710a611c4393824f10e6210c006805b07ae0f7c25e81690c9e0c6c425833701e60cc20a6c14710c61b942b2872703b9051e23a85690b09041e43a846f01f2015421e843b003221c40838989098a106c3b5847103d62564429886302de053443b85430a9e047c42b80ff06fe052c1a681470d31053643a839f10e1047e33785cf077215242a1884b10ae2114094866d094104761d388708213180c43b410790e221d41d3887281f31d6c0328871084a10f423780f90b0a041c1d58874820f21c4032846f084a10f407c85850bde203430e886b043a106c02c80970c8e185c312886f0552071c05387790d561aa442980430ca60b1c0138655025a00f43b240a78032171c0f78869037a029a032c2e100ca21ca07cc56910a6159443181eb0ae221c421e842500b210ec04b89c9005a027c06680db025621d402088730c8e1894437861d0552088c43581c70086079c39a85c703de07b44344059817e21c2010c83d004203e44334021907a0154212802100b20174060887080b320f402a84250042016443a82e705e621cc42187570a3e1614060887081f30154212802100b20f0443880c100ba21d404f88430a3e1d6c2c2409f819a04fc439405d8ea625ea02ac05d10c60154439809f10e1015602e886300aa21c404fc0c1017e11c441e405580aa21d402c805d10c603e42f7809f018a0e7443b40c58e9e031204fc5ef01f20174431802100b2212c04f830310e221dc05f85590a0e20f204fc5ef0eb6212c07c805d10c6008402c85850e4e13fc3a2850b10ae066404f40f980aa21d42628873074e21c2046c82f06ad015602e886300420154027804d00b20064004883b10821d4c28486e5011a20f443880c1131225ec39385890db621cc00683e507be12f420780e10caa212c07584fd023a132419f833d01e603bc0de89830d8e1894415843f09a61332079c30706060422046c0bf10e1017602e808d0a4620f405f8870811b023443984c50eae0174010804f00b221d40b980f910e2030405f87450b0e20f442b85070a3e03944218107022e03cc1bf83ff0cde212c42986a9096e12ec25583d8822f1644298835f06c621bc22284270bfd041e04688730eae1314010805910e203043a2805d017e20f428f80cf10ae161c43a80f902e6013c41d8837020e03cc1af839f10de1b9c43b4107908621c443984c506fe0ffc337884b10a611f4108839f10ed03e600c80eb04ee09e41e6883c81e721d402c801906f2) ((.seq (ReplayFast.packedGroup 6 0x21bc11680a904460eac1cf80210cc2195c43b82af02820ae43278852803b148c00e8874806b148c4398875074e21c200ec3a710e1002e2e785d113aa0f3434440078b9e1744003800b0872148c28f805910ea210c4ea83cd013e1a22005c46f000e007443c80350eb6002c0a3886713aa0f3401f89c510a6019443888730b2a1614097886b0aca15c418c8863006e19fc1d3887480b300bc00e8879000e061c00c80950852148c28a851f0a0e10c443a88571086218c1af807b00c60bcc34c80550609002e0178035003a21e4003818708de000441d814310ea052c1df84c1137a1c9c02c858312d607ac2b68863001612840208877011e01c412b807b0126136c26e84490e0a17f420c40938032215c03180d502be0d4434d809280e3173c1dc85410a8e2112005c875003a21e4260846f006a26f40f5872710c6002c33a88730ada15c44b5858300b2051c00380190b9e00243f6807110de095c371854d0a821c143f986dc80e3214c43180db02d200643f683bf10ea061c00083b910761fbc03d8419089201c422b80930806049426f84d90bea1c12005c4c1077e126c00586688297050c43a8035003a21e4003846f1086052c2128065019a1614127820d0e0621cc431886f010a05443bc414b9086050c43a846f006a007443c814710a600bc0038187003201540a584bd0b0625ac127853f0a8e218c42b825702d219bc031807b01fe024a0a5c01d10f201542378035028e214c421812b028621d40178007030e20ec41b85330a6214bc425814b0b06161412785710ada218c0b4866f01b60ae40f0817310e2088c0c28043109e00f401d88690b8e16cc24b85bf076600aa0c2c0a909d621bc15482ae82e707840938853005e007443c8007030e0064439807d09b221ac0b98873066e212c02a815b10d205b4181830b10ee0944320815282db21a443986350b9e14cc2978331063618bc1e8863a82b721cc19b830700760cc442780450635052e425801d10f2015409580070a6614c400683d707be1314439807d063603cc077833100ae010c165414388de00d400e8879028e214c0178007030e00642e785d10286052c006805b07ae0f7c26284c1097a21cc425807d063603cc0778331037a0cf40e781bf10261a220a5c14308de00d400e8879028e214c01780190b0616142b281eb10c605bc0ad85430a9201042a788571096018c1a6812902da0efc08f84a102961aba0b6c8570d3a210a0adc877073e21c20a1c035003a21e4003846f084a02440f58584806b21c401a83ab10e901062e783b9091500d601a87eb077e050c00e88790bde1d5c00383cd101a00042e88841101e19d44a480410e060be443786e5091a05443548778806b050c4388007003a21e42f783cd044602a440280bd030e11bc0c283a3036221dc01a806502da21bc0ad822d0056202c32b82af02a60ae40c6416d80ca088c2f780a9017a0aa427b82b9031a150c2a4816c806b21c41d18877000e061c00e88790bde20341e684c50eae20140c2880f044602a420d80bd0032010430e846110de21ac43484f7038e06f401a418d90861d5c262858f0426159442986d910c506161d5887482d7260c43b815588c221a20a1c8710a460eac43a401d803a21d4084c39510e100760b58523003a0424438401d828621c41ca801c82870e64438401d830a1d9c291816b098a001c1e6801d10c6050c0d5818708de0a344b5818d0afe205439d873f0e06111433a8154831b0614146816b003a218c0a181ab08d2118c0e6818d0cea210c09580370add06360a18185051a11a40e684630ece148c0b5801d10c606ac00387010e0606540cc884307ce04ac01b835682d705ac0c6887482d7001c0c283cd003a0bcc04888430166147c0b5418d831a01940c284c5003a218c0a181ab000e11bc31a85d10012148c3b3816b062e02cc04887010e060dac0cd828d12d6066439d857f07ce0f4c3778469059e1de41ab88170d69066e1cc887083330074431836b030a1d9c29184c5028606ac003846f00321744004828d04fe25ac39d857f0dde0fcc20582cf0892206426f80fc832b0074431836b016606143b38523098a050c0d5800708de174400483bf13921fe43f586ef051a25ac3f782cf0afd06360c28143003a001c3fe81950bb202cc29184851085061e00c826d10e10616439839710e105ce2c9859502af260c43441438286148c43a839510e1050e4298157021221c209ac8690a6614bc34a83c68213001c00c80bf04da042409a828704420a9c15782c302e600fc01781bd133a075c0a18007007e205400e88630ba200242c885310a5e0e5c0e3887310de181424b82da82e702fc00c8135050e09b411082a7055e0b0c003839710e60f3420d800f1339050e17a839710e504d60848869026a0a7c43583cf098d04d6434839b08de20ec41b813507260e6443b8641080904261cd847508de20ec41b8109073216fa084c2a5026a0e6c23a846f072621dc084884b0a920e642c14109872621dc05f801904da05cc11082af05920e441cd847508de0e541cb839910ea04244398583046219cc2a7814282fb19cc4ce4135800e02fc00c826d02e614dc17b82af068204d41c98876826b09443058603056a212c4398135064d05ce054839710e505b60a1884a82af21c4429839702ad05ae197815780ca) (ReplayFast.packedGroup 6 0x17e2048c867098a006430e846110d621a40e381bd03a901ce024803500a2210c33a809080db00cc018805d9292210a024c871006a1894433822300a2185c43782a90ece187c03d80a9003209bc262800b000e11bc43c805d07260abc43b839507320134027804900a602ec05b89b3012a08c404f828d04fe212c42b854f018601b4223884707ce0efc2dc81bd133a09140f081e3002a01cc1ff80d7021608a40ae82ff061a218c051822e80db212c061854f00da219c111805101520064137883f000620d441c845f018e054c2b080ad10a601c40de899d048a07940f1801500e6042c086822905fe0c3408080a305b20c7c08d40a3907e000c41a883901bd01c6083886880bb21e443880350c4a219c111861710de01443b3807b003209bc262800b08de20ec41b82c300e20e641c9828d10ee017401883b3130621ac30185970b7e170c2dc409580a21d9c262800b08de210c02e83bf0cea0254051405d80a2002c42183bf0cea028c02e894880e321e41ca8870806b01ec00c887100a21314005800708de20ec41b85330b2221d409883ab073e11c44c489590ed621dc431856d0a9a054c4298543096a215c038834d02c200d443784210cae111c4b683e706da1c844ab403590c60064438826f00a2002c003846f018e00d41df844681a721d400c887104de0144262800b08de1644298838507560e7c238898912b221dc431856d02a6150c42b834d02c20de4069836310de108409dc6570bfd04c643a8871072a21e204fc60712a501ee028887101520064137800700ca027c30b864710de088c154807b0042187415782c7012200c404b8779022f1aa4049409180a221c43b384c5001611bc42183bf093227240f5828d0b1e01041d1887680f70144438809f0c2e21bc15480650c8e088c3b380a9003209bc262800b08de21e403d811701220f9c1ed86c102620e4c157839910ee013402989b30b06118411885b9056a212c2a78857037a030c0fd413180a213143b386c110f2191c11180a9001611bc00c82c507320e4c2c18877096611842dc82b5109606f42444117813e21e4028887107320a32048c065013e191c03d82f30fb20b9417188790fc60144438861710de0aa43df82230ece1f9431287a70c3e1ecc3db80a90f76006413787b90f861f44262879500161e5c003877b08de14cc3d485910f5e14c43d2852f0f4618d42e783b9106e2104036879d01220e4c15783990fbe21dc4d987a10b0625ac3c9846104621e24422854f0c0e1eac3c7877f0f321dd41de84470f0219a4043845f0f0a1ddc21980c70f2213b42b084f30f1a1e2c42984a90fae1c1c18b87870e2a1b443e687dd0fa61dba048c647006221e4111861710de01443b386250c3e02a400c826f098a002c237883f000620d441c82c905760b0c1cc83930b0621dc2a785490a861184425885710d204c401d80c3037a042c158807303a60bfc0e5407b90f221c4032809f00a213140058843077e12644e4811700ba0e64146405d90e2191c111861710de01443b3861f01520064137800b000e11bc2e783b9077a024403d805d0e0e09fc27080c109ee215c42283ef05920d543418342822f0dd404f40fd812e1b0a04fc87100a221d407888430016131403283bf139211bc04f81eb07562622049c6ab012503c617982df027d027e4388875072a21e2036c1af0ad6214a02ec01900da0ff442b405190e6014400580cd084a019442183bf139211bc02e85ef03d61d6c2c240958082163a049c45510a5024643c85d1001213c41b486ee80f7136c038405d90e221e41cb887280a321cc005846f0032014443a86250c5621c4433822700f621e42f787530276051c4298091108600c41d088770df6212c02e800d07ae0f7c18d85b901e6268202ec07b10f217bc237805110ea002c43888730c2e21bc003813b01220e8443b86fb1096210c3a9814710a6089c30f8959049e0174118803f0c0e153c43185710ada215c06d80f5018e030c08a8127066e111c36f84d907ce05b2048c05110ea01ec43c87530bde001c43988710c2e21bc30f800b08de0efc260872712b201742b680c7088e181c1d0887680f721cc1cb887080e3101c22b80fc80b3210c2608959008215640f584a080a321cc1d38870807f256441d883706060c2c183887710d209442a6864104cd00760a38853006204e407884090aca036c431400b8a4621d4438800b074e21ca005c8710a4621d428f8843001610dc04f801904f2145442b834d0a0e218c29285cf0ba2131400e8853006a21bc30a88670d0a00c432781e107520e9c1cf816a806b21c4054884310ea0d7c154837906fe0e14327804f00a20aba00ec8710152131429188750a3e210c0058437013e006413c851510ae0d3428388630a4a001c23782f5043a0e5443c80210eae15a41d383ab073e161c43b854910960074433861510de0d7c013838506f100763548757098a21d400c8279108600c400e84610d860764434859b056a06f401d8998803b173c2e8859f0d09002e28f850701ca218c4218515019e215c29188750a4a02440058031006a007401f837f0c9e0ffc43a88711096214c26283ab072a0e7c43c887708fa084201fc0350032148c43a851f0a0e0394048800b04e2210c018851510ae0d344318525000e0de41d4835d06c6045c1af887110f2))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x21dc230804f0b2e025c435886f0dc6034415782c5057a007c36586a90d56068c191404f90e6118409b893b0d86007c35486a70d56068c0fe832310d5013643283a310e100d600a8007108614a443a8865075621c200ac00b00ca21cc0038865002a1d342308869006a03c443a820d0c8e21bc43880eb043e00c415480a90182025c157893b007f0b1400f4035802a0194439800b0e9a1184434800710ca210c05580eb043e21c405480c1006a0dd4106886f055213dc16282c7003e24ec3658597022d00d6438800710ca0eac43a4025804a072200fc01910d206f410f801f0d220dec0f940218d521a9c049401590ee001c43283a310e1002e43c800710ca0e644384007800e00540108035003221c4005800d07ca016c1eb83df08ea131426084bd084a271417b865510a621cc421884b01d600c418d80f3066203bc19f8341067a015c0de8983055e010c04680b880170054005846f009e17bc01f875b0b0900fe005846f002a013c2f78959006a013403e85690ae207ac2af856d0aca214c0668863025e014443b85490a9a150c2a7884b10ae00fc029887504ae01ac42180db018603d41158115024e0cc436f84d90c5d01ae00a80350016001c2378019000220ec1df8441087e01640438419104e181a029c3a710e101461d08870809f01344388015001611bc02783af1311013e01a83cd009a001c00a8021001611bc00c85690ae207ac2b6856510a60334431804f00da014407c8095037a01ea028c04d10e20e8443b404f80d6014c43b404d90e2001c00a8021006a002c2378873079a02a43ab80eb044601d402689890b1e14e402085490a9a150c4258857009e027c12b84f705720b0c02883bf0cea12644118090813f21c41d58874809f00544398757006a0f34005800708de0194051804f10e9013603a803510e60f3400380150042002c23780190ad215c40f5856d0aca03e44298863037a0134035806d012a01ee421807b076e1c94118885680f721c411180eb015201ea04ac015006a002c003846f000220ec1df8675088225243348087083201043c1882512b101ae00c8035079a005407c81bd0aca218c2b488530ae221c411180eb0152001c010887500d6210c01882d500f70ae409381e1030a0abc056820703ad01ae43a80150aca15b43ab8871006a002c003846f000220ec29983bf088210fc04384190756027c2e9806a809b00540f5803510e60f34005804d012a01b443a407590e221cc00a800b08de21dc03a83a3131101d64398015018e1aac43b8871006a0f3411180eb0152001c010800b08de15a42af856d0aca01d44298863108600c402680530746256405d803510e60f344218031002a1d5c15c82c30e4a215c29f85410afa041c03d8256818f21dc00a887310e2002c23780c707462622063c87710e200d443983cd0446005407580a9000e00842b485710ada159443180751086014c05682bd017706141578027016f0a8c01540ad90a6036c09585330a620c8c08d886b008a165c248404d802a159443181eb006a21cc1e680eb0eae001c010800b00ca025402688750e0621bc04280fc80eb00542b2856d03d621dc01a8757000e002c23780190b9e0004004883b077e110421f80870832014c33a89490dc61e0c25188290e160d1c03a405390e20e7c43a404d802a1d5c01a83cd0016019404a820d10e9005600a8879072e21c200ac87310f221c400a804d07320a32028c843006205d2027c1670ca20f9c303843e809b21e40848874802b21c443984c5006a0f3443c800b08de014406980df02120e64153827f04621da42a7854d10ae031c33a8015021604741b340159096210c0618871044602a400c8269107e000c41a8839058607840f182af009a013c02980bb016e0ffc06b815d021a218c2b0828110a602b403880dd020202bc0de8014818f21cc13f8763098a00d4005800708de19440b3809f018d047601a83cd04460064134800b000e11bc08584690ace158c231845f0166110403683e70ab9042e3b18035079a088c00c82690016001c237827f02a601c40de83f1087e027c3668651111219d412d899c81bf21e4084887481a721e4438839310ed01ee111801904d219d43398225108501464388873098a21e401a800b000e11bc03280510ec601ec43a87010ca20e6413f809f0e3a274421f40c787ce10fa03dc035079a21c4262800b08de01ec02083ab12a5014643c8871072621da01ac051018e001c0108035001611bc43880df01a60ebc4c441078a6614c443585bb107620dc32c866308a5037e43880a9044e0064137811d030a21d4013864881a7014406380df10ee03e400584c5006a07ac066801910e209bc16180d30c4a219c036898281f320ec41b88690c0601c430d40df806a0e8443840cd80ca033414289c8818f00d443c839710e1028e005846f00f6025402081f0812b0bcc14280f880f7019417983fa80e720fc42084cf11ba10741fc871b07ea0d3a024c5330a5e103201ac051000e0064299853110e209bc054807b006a185c312886f10ce0aa4111804900420abc161809510ee01cc01880970766260c051409590e200d431288670446006413780510152185c43782a9000e012401082af05861d9c03d84c5001611bc2998531074601cc01880970766056404a886a814721ac2dc80958d4e) (ReplayFast.packedGroup 6 0xe43880390082218c4218875073e21dc432805101520e9c007802500aa13143ac8007107a106c00c8277107e000c41a883900521d14429857101f219bc09580db044203fc15c812703c2008c02f808b0112061415780ad00ea01dc0308043052e1aac05789af0352212a020c84310ea0e7c43b886500a213140128759000e20f420d800f0032159406287451096215c37080ff07fd00e643a8871073e21dc05483a7001e00944328055098a1d64003883d0836006413b80ab00961c9c11188570dc2218c04181df03ee0adc1be80750026061415786990d820a8c1b18679088a024c31688690c86180a012c87510f20e54438401f800e08f441e400f90ea0bec43980b5000e20f420d837106e6019400c8277107e000c41a883910e20eac1cf8395017e02a41d6886510ee21e430e846110d621a410e806710c6010403488570dc214ac03189710292077c0fb80ab052e0a8417981bd003e1b040ec83e7001e02cc24e80250132035401c813d028901a6438804100ce218c1ca887900ca0bec43983ab10ca1874435821d073e21dc1d680a9000e20f405f80b50836006413b85910a62144c421813f014e0f8c1f382af004e1d1436182a310de02c439b85fe80830e5443c839f10ee0eac43283ad05f621cc05a80650a661644020856d03d601a41f183e712a61b0c36081530e7a1cc4390896c80d30bec43980b500ca0282033c871072a21e403282fb10e60eac432861d10d608741d680b5073e21dc23088690152001c41e841b06e6006413b85650082140428288570dc2210c4b881f7027e0aa4151807d07ce21bc27f866b0dd61c643a34041873e21dc1d58865075a0bec43980b500ca15642c583e3008204fc4c0405390c6140442b404d8a42210a024c6e5136900ce003883d0c6e01a420d8019017a0adc088885705860ae41628543006601d4026882d002a19d433986bf031a024c1ee8048802b001c41e863700d2106c00c80bd0222215c367874b002901360348075098a02a4003883d08361d2c00c8087031a17a4325807d044605f2019c007107a18dc034841b003202f415b811110ae1b3c3a58065006620b400ac04d002900ce0328007107a18dc034841b003202f415b811110ae150c26286cf058a02a43a5861d00fa014c4358213018217dc434821d10a6218c0218165009a076c04480a70076019c1328842805f2194003883d006600bc01685e900b1031e4328753084a01942c1858b07c617a40f582ed1391030609b8133025a210c42588530ad2277205dc093026902d61f284c3027e210a053c06510e61d342308869027e0f9c1e986a5130e124c354884b10a6010c12c407d90e60f8c1f5807d0a79028e4d4858e814304fc4e4409f81921342026c007107a006413680bd0222083c42b886f0d9e013204dc8650b9e0ee42ac866707c60a4a04ac1ff0125021e439875d0986021c43940938c420062034c007107a0064034827306950246299852f10d204d42ab845d078a16ca046c867003221a40de803b13350216003883d02de05a4421849f09ba1c1c38086090109021e055867500fb004c360407b800e20f400c85170a4e269442b4075801e015c433406d88f616bc25c852d0a1a13a2035c5130a0219bc4314057800e20f420d80190b8e003c0ab4051800e20f40c580a6809b1c0430487068097150c2898952806321cc42184c30c6a174436586c107ce165c0a686b480171484127856507c6162c26e8498800f002c0038865075e21c200ac42f10c5002e0038865003221cc0058015001a0f5c1ef84c3097e11dc421884b10a6012c2498043009a103c02880eb0062086c02b85b90076260c065887080af001c4328877074621c2026c00710ca21d41d588708097013443c404787ae003429985310be10056439800710ca0054433805110ea0eac438403d907e210426788dd083a0fe419c834f06920fb4050844f0ce100d616982d70bda0baa00ac03501d6002c439801910e202a411180570e9a01d4028807b058a0b1c161803d037a260c0258047006216b403688430cea005404d85970d521aac059806b0c9202d201ec87310d2171c01e407b800e219443880c10152061415784f710de185c37180d0802b01d401a887300ae1d344388223000e219406080a901d614a433a80530d82007c162801509ee036201ec87300ea014402b88710446001c43280c1015200d4075800b10d216e409a868f00a600f41e8884b0d1a19d424981330d521a9c355884310a600c402180cb0b6a01ac0ed81d110de0abc30b86e3049101d6438800710ca0eac43a406b85521d8202bc871000e21941d1887680a71d7423040518a6214bc31285d4809b001c432839910e100d643c800710ca0e644384015875621c2009c68f003d002e439800710ca006441f8003077220d441c80650016003402d83d707be130c25f847702e2210c425885305e600c443a801501d61d4401a85b9043e06f401d8493008601340c1844b0a1e146c0df886310ae036c0c880c30de21bcc0608115024e078407d8255034e009400983b4809b010c10f88750ea203ac018800710ca083443788710152030412c8026806b001c0268876802b001c4328879073221c2005c06510e6001c432800b002a00d4078813710ea191c2d6844b0a1e1d44075886310e202a40608223009a))) ((.seq (ReplayFast.packedGroup 6 0x131400c82890eaa02fc136851700de0014431805110de195c015400590e221dc1d1802510ca00a423680030eaa0e8443984c50a2e01bc00280090bd2088c256846b000e20f420d8393017e0064136883b106e1b942b289bf0b161aa4355853f10a6212c02181290016210c025806101b603fc092809d020a03da025c02510e221dc1d0887310760e8c432802908da000c3aa84c50a2e01bc00288370726159437289bf0d52002c070858b0a7e212c00485e9044611ac1f583dd000e20f420d801905120e7c05f826d0a6614bc27e84f909aa0ec420b842f0efa022c03286b903be023404985b0801721dc43883a310ca000c01287550a2e0e8443984c50aca162c04786e5005211b403780090bd2088c25683eb000e20f420d801905120e7c05f826d0b2214c433a8119085e1b0438183530016135434b804b09f62084028813b0c61012e438887707462194012856500061b94004802908d6001c41e83a110e6106c00c828907261d5405f826d0762105c2f9808b0e8e0e2c15f400980520fac1f1887110ee0e8443983a310ca13141cf8003004a1d54003883d0032173c004852700d2012c42b817b06a2210c33a81190dba10ba034c8730006001c41e886302d2210c4a489ad0d5202ca025c87110ee0e8c0128865005211b40018755074221cc262852700de00142f4822308d60fac1ee8007107a106c00c828907260e7c136883b106e14cc29786e50aca26fc2c586a90a7e212c025884301c205a427c84fd0762135432b877d085e1d1c03286b90b9616dc046404b90e221dc1d18865000600943aa8527074221cc26285650b1614fc04786e5005211b4037846b07d60f74003883d083600641448393073e09b431a85cf0a6614bc33a842f0d821c0c1a9800b09aa1a5c076816909f61a7c1d885f30efa1d1c2e587110b660e241c680928053001c41e887110ee0e84439841b0746009400c826d0006012c014885700c626941a8814903be0adc0348843032e212c03580650ce601d405d406b90e2001c41e8019074221cc20d89a5056e09041d18865098a0a2400180250eaa02fc13685910a621874239886b10d20874013897110de0a8c37186050c1e184c37b81bd10cd01a6001802510e20e8c43283a110e6131402a8863000e20f420d8019051202fc1368675015626f430e82230ada21ac033c2af00a202da02ac509049d00a6012887110ee0e8c1d0804b000e20f4439841b10ca13140018755017e0064136851700521d14127895910a615c42b688630a8214fc03080ff024a0154421866f015a0194355857c80ab218c438887707462194012856d000e20f41d088730836131400c828900061d5405f826d0cea02ac30e857d044621ac39e80510055012e4398865098a000c3aa8007107a149c1278147131225644318495016605a442b88430a7e19d4042857c804b001c41e8871017e0064136800310f20e5c153839b07260e64439887710ca106c05484c50062009401c8857134a0adc157803f874a08840aa40398a2e08c2018c871072e21cc1cc8865098a02a4003883d08360e4c43b839b054e02fc00c826d00060fac2f4864b04460abc16282c3002601f44b18065012500964388879073221940018527072e21cc26280a9072621dc1cd82a7000e20f405f801904da20ec41b823112a6156442b854d092a05ec2ad86db108601c442986750156087c18b8461006200fc157400390ea000c43983a710e1000e43a8003075621c2011c035122e17742d3851109ea20fc4208025089e0fcc01e8023069d009641f8841006a245c2ee85a70a2213d4476848f085a10041b0834900e60fd4011c3f909d2107428688dd0a5a135c05285ae801f150c28085f68007003c012886500aa13143ac8007107a106c00c887504ee000441d8871000600e41d3839f01520f541ee83eb08da11ac2568843004621dc2dc82190312150c020886301ca0a3c028804b0b16018407f806b10a61aa44aa4061907e210401a89170bba169c28884f511da123c2168401000e20f400c8001077220d441c883b106e017c045808900ee01e4030836104f900d631a85cf0ba2002448d810f059a00d2025c86f108601542628007107a106c41d88370b2214c42b4895f10a6195c3378043025617fc4278737007626bc42540418aca0102011c84310ea00943ac84c5073e21dc0118007107a106c007801910ae033c37080ff07fe084442540418a8614042c5403990ea00943ac8865098a21c41cf88770046000c3258221095a11ac054800f00aa001c41e841b003209dc000883b015606f401c804110c60a3c028886f0862012c42b86e100c60d340ef8241046e1834049404b8032001c41e887504ee106c007802510ca015443880a9000612b41cf88770c9608843ac84c5004611ac05581bd00720104431805110760004147846d0a2601bc025858a80a321c4003883d004e0adc4ca404b90ea21c41cf8877074e009400c8007107a09dc29985910a6221bc21885d30cae18b42ff8737071d01062b285050b1500e63ac84c510e20e7c43b8023044202a4003883d0836006413b85330a86054c42b86e100c60d344b88241046e0aa42e9886e8047001c41e816f031605e2001c87510e20e7c43b8865004a1d64003883d0836003c00c80510072010443180030a561b840a380ff1109) ((.seq (ReplayFast.packedGroup 6 0xa8c14b82a10e8e1d0c2f5870d0e1e1aa41f685af10a6233c296812d08f6143427484b9031e067c0db850902a6028a00ac87100260ebc0048007107a006420d800f10ae269415b81bb0152001401280bf04da00d448b85dd0b4e144427a8839107620d441b8011058222b441f88410af615942b985790aee214c09681b7031e064c0c884d710962374241841d10d60fe410e82af052e0a842f5888107da113403688ce802721c40048007107a006420d800f10ae269407f8005000600943aa8865098a004c4318015002e26f42c3884301ca152442584e50de6019419780db0d92214a00bc01310ca21c40048007107a006420d800f10ae269415b80a9000a009405f826d000611ac2f484ad0c96088c01380b712e10056009886510e20024003883d0032106c0078857134a0adc0028025017e09b4001856d01f208844b88185055202da009c865098a003c42b8007107a106c0048005000600943aa801910e209b441d88370dca159402a846d08d617a4256864b006212d4111897105461d1a007c007107a106c0048005004a21c405f80030052003c4318013001a016c1eb83df081e130c26284bf08ee124c2dc82231086212c429803b0342036c02181b9109e048c0db816302060482009c00f10c621c401483af07320eac00280030d9e02a4003883d083600240128755017e006413685910a62004c0108461002a21a428c8221108600e409b886f0dc613ac384861310ce013c00d801700561d0c2ff86a90d56068c20a8323024a022a00bc02509d621c40548007107a106c00480bf003209b400083b9106a20e441d88370cae198415782b7002e017c045827d00ee008a010c013001e218c43880290732000c0128755000e20f403286750042210c43781370dc613ac019865f0e861aa435581a3006d00ce00180250052008443786e3008221c41d280650026003c1d183af0732001436780a90eaa001c41e80bf003209b4024802b0e521cbc330868d055e0b0c03a401590e200a41d783ab000a000c36780a9004a1d54003883d017e00641368461002a1c1c3808869056e182411084f710dd004e007886310e200a41d78005000600943aa8007107a164429880b1006611840238869044200e443784310dc6184c43385ff10e202a40028003004a1d54003883d017e0064136873d0cc21b2c15782c5002500e643880a9000e20f420d8009017e0064136800309ee0adc3114033800e20f40078863016200a401280030b2214c4010886f0dc615d40208033001e218c01481a510e20e8c00280030d9e00943aa802b0e661ca429d8038808f003c431887100520ebc1d5800500061b3c0548007107a106c00480250eaa02fc00c826d08c21c1c38088690c1217d4110805110dd00ce007802910e202a40028025000e20f405f801904da000c28b80330ada03e411082af030a13dc05b400f90e200a41d5800500061b3c003883d0836009400c826d0a0610bc03286750ce60e94421800f001a0f7c25f84770d76011c2dc884b10a6024c01d80430195003e01280030a0621c401483ab000a1b3c21780410cea210c09b867300ca1b941d18399000e20f420d80090eaa02fc00c826d107620dc0078021082601243918729096a193422c88690126077c0f08111013e108a024c00500061b3c29d85530091008602080030ce6219c43883a5075e02a4003883d083600943aa80bf003209b427b82a9012e0b1c01086c48093001400180250eaa20ec41b8453096a1d1c2e4872a801f003c01280030a0621c401483ab000a1b3c21780410ce6219c03287550dca1c141d183af000e20f420d8009017e006413685910a6215ec2b9857900721c8c39485d70e661cc4318868d00ae05440ef814f0bfd0106001867310ce019443880a9000e20f420d8005003209b43478013012a21a201cc029000619d442181370ce60194003883d083600240028871017e0064136883b106e15542a981b708a607a40498070801f21c400180250a0600a41d580050d9e10bc1d286e5073202a43aa8007107a02fc00c826d107620dc0198565001e0abc0c2846d08d60a8c25a8746805321c40548007107a106c0048005000600943aa80bf003209b443284c5001600e4431846d08d617a4256806104460adc0334009800a000c0128755000e20f443880bf003209b441d8837001221cc31b8397044e2194293802f0052215c24a817b0dca159442184c10e4e162c04d83dd07d611b4235864b00ca19fc32a84b5131a024c3a382c30cb60aba014c003004a002431b88650a4e21c443983a1000a1d54003883d0c6a173c36785430016218c0b48843098200e4074858b07c61c340f584790d41002e2b2804107d2138a004c005004a000c003883d0012215c0bb817f092a05ec43285651086131433a809a8013000c1bb8005004a1d54003883d001206040b2884310c619d402440098006147400280250eaa001c41e8865098a150c02080390b16218c1f181eb02d20172002c003004a1d54003883d10e202fc00c826d10ee0e8c1c983a10512219443984c5083600a41f5846b0bd212b41118009000a215c4d28241056e009c157886f05461b8c01584450a121594307858b0e8e1bdc04784cb037a0242002c00910e2000c01485e9044621dc1d08873004a12b41d1886508d611b4003883d0836) (ReplayFast.packedGroup 6 0x3000e20f443880bf004a1d540028009000221cc31b822710ca004400583e9001a016c1ef840f098212f423a84250b72210c425885302b6193c35b80530039002e00880250006000431b886510e600143aa8871000e20f441d88370026145c290807b10ae210c07f81130272003c429800b07e6114423586d70a9e152442584e50186019417686df0666219c43485990b71002e0078853000621c40088025000218dc432801300f60adc28b8857001621cc1138009000e20f405f801904da14cc2988015050e25c400b802b004e21ac35885ba801f000c4388011004a000431b8865002601ec07f85211086145c42b800f0016218c4398009000a1d5439280db05da1bcc2f483ca802f00944388661053a21ba00ac00310e2004401280010c6e2194009807b01fe1484421851710ae003c43980050eaa001c41e883b106e21a432585870a922634425864109ca14dc176807e80270044007800b10c6009400180010c6e21944388873044e00240028755000e20f405f801904da20ec41b85330b22162c33385590a7215342a1884b07ba0fac23585e90c9626a403084b510ae19540de89710cb607dc05c864112d900460128003000218dc4328005000e20f4016804d005d003e0078857000221cc01280030c6e21942b48853025e15c4005886310e2089c0048007107a02fc00c826d0a6614c44d280ff024a0adc0088521108619bc2ec80db00ca0ca417684d90236219c199886b008a184c2ca865510de1db4157401190e20024003883d0032003c42b89a5066a0adc0008873004a000c31b88650ad2214c097855f0ada002c11380050eaa02fc13685330b220044143897100261134386865b005625b4013886b020e1acc39b80150b060f541f58356802b009400180010c6e21944388873044e0e9c00287550a921c7c4258707060e01941984013804a000c000863710ca00143aa815301d100464388009000e20f400c800f10ae269407f80250006000431b88650ad2214c0f5856d0016218c4398005107620dc434864b12b22634320853700fe0164176811e801f00044398025000618dc432856910a604bc2b6800b10c621c41d08227001200143aa8007107a02fc00c826d0a2e038c2a18231005e03a406383d508da08ec18d8061056a0cd4198400b804a000c000863710ca21c44398227072e00240028755000e20f400c826d107620dc372800b0a12159402a8857005e162c236846b0c96263425a89710cb61d1a000c009000a0094003883d10e202fc00c826d0006106c007885700c60004006805b07ae0f7c20784bf08ee124c2dc82231096214c01d8043003d00064388013075e0e640048007107a006420d800f10ae269415b81f7024a02a40028025017e09b40018035122e00041dc8835107220ec41b85910a620054157818509ee0a8c14b82a110de004401586e310c60fcc22885ff0b5e02c429680810a1a1aa435581a309d2214c056803d025a010c421811b010e039c00d827c8023001c41e801910e209b405480090836003c42b89a5056e02fc009801509ee00942098010802b21c400983af000a000c0128755007d004600a802500061b94438801307320024003883d0032106c0078857134a0adc0dd80a9000a1d5405f826d006a245c41c883b106a20dc00882c1115a20fc42082af030a))))))))))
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
def cut : Nat := 0x100000008000000000000000200000000000000000000000000000000
private def rows0 : List C6Projection.Row := [((.pin 0 0), 0x2),
((.pin 0 1), 0x82),
((.pin 12 0), 0x1a),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 0), 0x10),
((.pin 7 1), 0x90),
((.up 1 [2, 3, 65]), 0x10601c02803),
((.low 1 [2, 3, 5, 9, 17, 33]), 0x2041081101201401802003),
((.cycle [1, 2, 65, 66]), 0x10a20c02803),
((.cycle [1, 3, 65, 67]), 0x10e20c03803),
((.up 2 [1, 6, 10]), 0x2a03402803),
((.up 2 [1, 6, 18]), 0x4a03402803),
((.up 2 [1, 10, 34]), 0x8a05402803),
((.low 2 [4, 6, 10, 18, 34, 66]), 0x2082102202402803004005),
((.low 3 [4, 7, 11, 19, 35, 67]), 0x20c2182302602c03804007),
((.up 4 [3, 8, 20]), 0x5204404807),
((.up 4 [3, 8, 36]), 0x9204404807),
((.up 4 [2, 8, 12]), 0x3204404805),
((.up 4 [2, 8, 20]), 0x5204404805),
((.up 4 [2, 8, 36]), 0x9204404805),
((.up 4 [8, 12, 20]), 0x5206408809),
((.up 4 [8, 12, 36]), 0x9206408809),
((.up 4 [8, 20, 36]), 0x920a408809),
((.cycle [4, 8, 68, 72]), 0x12222408809),
((.up 6 [8, 2, 22]), 0x5a04406805),
((.up 6 [8, 2, 38]), 0x9a04406805),
((.up 6 [8, 14, 38]), 0x9a0740880d),
((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.cycle [6, 8, 70, 72]), 0x1222340880d),
((.up 7 [8, 3, 23]), 0x5e04407807)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.up 7 [8, 3, 39]), 0x9e04407807),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.cycle [7, 8, 71, 72]), 0x12223c0880f),
((.up 8 [7, 4, 72]), 0x12204407809),
((.up 8 [7, 16, 72]), 0x1220840880f),
((.up 8 [6, 4, 72]), 0x12204406809),
((.up 8 [6, 16, 72]), 0x1220840880d),
((.up 8 [4, 16, 72]), 0x12208408809),
((.up 8 [4, 40, 72]), 0x12214408809),
((.up 8 [16, 24, 72]), 0x1220c410811),
((.up 8 [16, 40, 72]), 0x12214410811),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x2201401802002203806008),
((.cycle [8, 16, 72, 80]), 0x14224410811),
((.cycle [8, 24, 72, 88]), 0x16224418811),
((.cycle [8, 40, 72, 104]), 0x1a224428811),
((.up 10 [12, 14, 42]), 0xaa0740c815),
((.up 10 [12, 2, 42]), 0xaa0640a805),
((.up 10 [12, 26, 42]), 0xaa0d40c815),
((.up 10 [12, 26, 74]), 0x12a0d40c815),
((.up 10 [12, 42, 74]), 0x12a1540c815),
((.up 10 [2, 26, 42]), 0xaa0d40a805),
((.up 10 [2, 42, 74]), 0x12a1540a805),
((.up 10 [26, 42, 74]), 0x12a1541a815),
((.low 10 [9, 14, 2, 26, 42, 74]), 0x2282502a03403805409004),
((.cycle [10, 12, 74, 76]), 0x1322540c815),
((.cycle [10, 26, 42, 58]), 0xea1541a815),
((.endpt 9 0), 0x8a903),
((.up 11 [12, 15, 27]), 0x6e07c0c817),
((.up 11 [12, 3, 27]), 0x6e0640b807),
((.up 11 [12, 27, 43]), 0xae0dc0c817),
((.up 11 [12, 27, 75]), 0x12e0dc0c817),
((.up 11 [12, 43, 75]), 0x12e15c0c817)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 11 [3, 27, 43]), 0xae0dc0b807),
((.up 11 [27, 43, 75]), 0x12e15c1b817),
((.cycle [11, 12, 27, 28]), 0x720dc0c817),
((.cycle [11, 12, 75, 76]), 0x13225c0c817),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x2302602c0380400640a008),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x2302602c0380400640b008),
((.low 12 [11, 10, 4, 28, 44, 76]), 0x2302602c0380320580a008),
((.low 12 [11, 10, 16, 28, 44, 76]), 0x2302602c0380400640b014),
((.low 12 [11, 10, 16, 4, 44, 76]), 0x2302602c0200320580a008),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x2301601c0200320580a008),
((.cycle [12, 28, 76, 92]), 0x1722641c819),
((.cycle [12, 44, 76, 108]), 0x1b22642c819),
((.endpt 11 1), 0x8c905),
((.endpt 11 2), 0x8c907),
((.endpt 11 7), 0x8c911),
((.up 13 [14, 15, 77]), 0x13607c0e81b),
((.up 13 [14, 29, 77]), 0x1360ec0e81b),
((.up 13 [15, 29, 77]), 0x1360ec0f81b),
((.up 13 [29, 45, 77]), 0x13616c1d81b),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x2341681d01e03806c0900a),
((.cycle [13, 14, 77, 78]), 0x13a26c0e81b),
((.cycle [13, 15, 77, 79]), 0x13e26c0f81b),
((.cycle [13, 45, 77, 109]), 0x1b626c2d81b),
((.endpt 12 0), 0x8d903),
((.up 14 [13, 10, 6]), 0x3a06c0a80d),
((.low 15 [16, 11, 7, 31, 47, 79]), 0x23c2782f03e04007c0b00e),
((.endpt 14 11), 0x8f919),
((.up 16 [15, 8, 48]), 0xc20840f811),
((.up 16 [14, 12, 8]), 0x420740c811),
((.up 16 [14, 8, 48]), 0xc20840e811),
((.up 16 [12, 8, 32]), 0x820840c811),
((.up 16 [12, 8, 48]), 0xc20840c811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.up 16 [8, 32, 48]), 0xc210410811),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 22, 2]), 0x5a0a412805),
((.up 18 [20, 22, 50]), 0xca0b414825),
((.up 18 [20, 22, 82]), 0x14a0b414825),
((.up 18 [20, 26, 2]), 0x6a0a412805),
((.up 18 [20, 26, 50]), 0xca0d414825),
((.up 18 [20, 26, 82]), 0x14a0d414825),
((.up 18 [20, 2, 82]), 0x14a0a412805),
((.up 18 [22, 26, 2]), 0x6a0b412805),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.cycle [18, 20, 26, 28]), 0x720d414825),
((.cycle [18, 20, 82, 84]), 0x15229414825),
((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [20, 23, 3]), 0x5e0a413807),
((.up 19 [20, 23, 51]), 0xce0bc14827),
((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 27, 3]), 0x6e0a413807),
((.up 19 [20, 27, 83]), 0x14e0dc14827),
((.up 19 [23, 27, 3]), 0x6e0bc13807),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.cycle [19, 20, 27, 28]), 0x720dc14827),
((.up 20 [28, 52, 84]), 0x1521a41c829),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.low 20 [19, 18, 24, 4, 52, 84]), 0x2502a03403005209812008),
((.low 20 [19, 18, 24, 28, 52, 84]), 0x2502a0340380600a413024),
((.low 20 [19, 18, 24, 28, 4, 84]), 0x2502a01c03005209812008),
((.low 20 [19, 18, 24, 28, 4, 52]), 0x2501a01c03005209812008),
((.endpt 19 1), 0x94905),
((.endpt 19 7), 0x94911),
((.endpt 19 11), 0x94919)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 21 [22, 23, 29]), 0x760bc1682b),
((.up 22 [21, 18, 30]), 0x7a0b415825),
((.up 22 [21, 18, 6]), 0x5a0ac1280d),
((.up 22 [21, 18, 54]), 0xda0b415825),
((.up 22 [21, 6, 54]), 0xda0b41580d),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 24, 18, 30, 6, 86]), 0x2582b01e03005a0a81200c),
((.endpt 21 1), 0x96905),
((.endpt 21 7), 0x96911),
((.endpt 21 11), 0x96919),
((.endpt 21 19), 0x96929),
((.up 23 [24, 21, 19]), 0x620bc15827),
((.up 23 [21, 31, 7]), 0x7e0bc1580f),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 31, 7, 55, 87]), 0x25c2b83703e0600bc1500e),
((.low 23 [24, 21, 19, 7, 55, 87]), 0x25c2b83703005e0a81300e),
((.low 23 [24, 21, 19, 31, 7, 87]), 0x25c2b81f03005e0a81300e),
((.endpt 22 7), 0x97911),
((.endpt 22 11), 0x97919),
((.endpt 22 19), 0x97929),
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
((.up 25 [26, 27, 29]), 0x760dc1a833),
((.up 26 [25, 18, 10]), 0x6a0cc12815)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.up 26 [10, 58, 90]), 0x16a1d41a815),
((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014),
((.low 26 [25, 28, 18, 10, 58, 90]), 0x2682d03a03806a0c812014),
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014),
((.endpt 25 11), 0x9a919),
((.endpt 25 19), 0x9a929),
((.up 27 [28, 31, 91]), 0x16e0fc1c837),
((.up 27 [25, 11, 59]), 0xee0dc19817),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x26c2d83b03e0700dc13016),
((.low 27 [28, 25, 31, 11, 59, 91]), 0x26c2d83b03e0700dc19016),
((.low 27 [28, 25, 31, 19, 11, 91]), 0x26c2d81f03806e0c813016),
((.endpt 26 11), 0x9b919),
((.endpt 26 19), 0x9b929),
((.up 28 [27, 26, 32]), 0x820e41b835),
((.up 28 [27, 26, 20]), 0x720dc1a829),
((.up 28 [27, 26, 12]), 0x720dc1a819),
((.up 28 [27, 26, 60]), 0xf20e41b835),
((.up 28 [27, 32, 20]), 0x820e41b829),
((.up 28 [27, 32, 12]), 0x820e41b819),
((.up 28 [27, 32, 60]), 0xf21041c837),
((.up 28 [27, 20, 12]), 0x720dc14819),
((.up 28 [27, 20, 60]), 0xf20e41b829),
((.up 28 [27, 20, 92]), 0x1720e41b829),
((.up 28 [27, 12, 60]), 0xf20e41b819),
((.up 28 [27, 12, 92]), 0x1720e41b819),
((.up 28 [27, 60, 92]), 0x1721e41c837),
((.up 28 [26, 32, 20]), 0x820e41a829),
((.up 28 [26, 32, 12]), 0x820e41a819),
((.up 28 [26, 32, 60]), 0xf21041c835),
((.up 28 [26, 20, 12]), 0x720d414819),
((.up 28 [26, 12, 60]), 0xf20e41a819),
((.up 28 [26, 12, 92]), 0x1720e41a819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.up 28 [32, 20, 12]), 0x820e414819),
((.up 28 [32, 20, 92]), 0x1721041c829),
((.up 28 [32, 12, 60]), 0xf21041c819),
((.up 28 [32, 12, 92]), 0x1721041c819),
((.up 28 [20, 12, 60]), 0xf20e414819),
((.up 28 [12, 60, 92]), 0x1721e41c819),
((.up 29 [25, 21, 13]), 0x760cc1581b),
((.up 30 [29, 32, 26]), 0x820f41d835),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 14]), 0x820f41a81d),
((.up 30 [32, 26, 94]), 0x17a1041e835),
((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [26, 22, 94]), 0x17a0f41a82d),
((.up 30 [26, 62, 94]), 0x17a1f41e835),
((.up 30 [22, 62, 94]), 0x17a1f41e82d),
((.up 31 [32, 29, 23]), 0x820fc1d82f),
((.up 31 [32, 27, 23]), 0x820fc1b82f),
((.up 31 [32, 27, 63]), 0xfe1041f837),
((.up 31 [32, 27, 95]), 0x17e1041f837),
((.up 31 [32, 23, 63]), 0xfe1041f82f),
((.up 31 [29, 27, 23]), 0x7e0ec1b82f),
((.up 31 [27, 23, 63]), 0xfe0fc1b82f),
((.up 31 [27, 63, 95]), 0x17e1fc1f837),
((.up 31 [23, 63, 95]), 0x17e1fc1f82f),
((.up 32 [30, 64, 96]), 0x3042083d),
((.up 32 [28, 16, 96]), 0x1821041c821),
((.up 32 [16, 64, 96]), 0x30420821),
((.low 32 [31, 30, 28, 24, 16, 96]), 0x2803002083e0780e018020),
((.endpt 31 7), 0xa0911),
((.endpt 31 11), 0xa0919),
((.up 34 [36, 38, 42]), 0xaa13424845),
((.up 34 [36, 38, 2]), 0x9a12422805)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.up 34 [36, 42, 50]), 0xca15424845),
((.up 34 [36, 42, 2]), 0xaa12422805),
((.up 34 [38, 42, 2]), 0xaa13422805),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [36, 43, 3]), 0xae12423807),
((.up 35 [39, 43, 3]), 0xae13c23807),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x290320340580a012422008),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x290320340580a012423008),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x2903202c05009211822008),
((.low 36 [35, 34, 40, 44, 52, 100]), 0x290320340580a012423044),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x2901a02c05009211822008),
((.endpt 35 1), 0xa4905),
((.endpt 35 2), 0xa4907),
((.endpt 35 7), 0xa4911),
((.endpt 35 11), 0xa4919),
((.endpt 35 19), 0xa4929),
((.endpt 35 21), 0xa492d),
((.endpt 35 22), 0xa492f),
((.endpt 35 26), 0xa4937),
((.endpt 35 31), 0xa4941),
((.up 38 [37, 34, 46]), 0xba13425845),
((.up 38 [37, 34, 6]), 0x9a12c2280d),
((.up 38 [37, 54, 102]), 0x19a1b42684b),
((.up 38 [34, 46, 6]), 0xba1342280d),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.low 38 [37, 40, 34, 46, 6, 102]), 0x2983302e05009a1282200c),
((.endpt 37 11), 0xa6919),
((.endpt 37 19), 0xa6929),
((.endpt 37 21), 0xa692d),
((.endpt 37 22), 0xa692f),
((.endpt 37 35), 0xa6949)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.up 39 [37, 35, 47]), 0xbe13c25847),
((.up 39 [37, 35, 7]), 0x9e12c2380f),
((.up 39 [37, 47, 7]), 0xbe13c2580f),
((.up 39 [35, 47, 55]), 0xde17c27847),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 47, 55, 7, 103]), 0x29c3383705e0a013c2500e),
((.low 39 [40, 37, 35, 47, 7, 103]), 0x29c3382f05009e1282300e),
((.low 39 [40, 37, 35, 47, 55, 7]), 0x29c1b82f05009e1282300e),
((.endpt 38 7), 0xa7911),
((.endpt 38 19), 0xa7929),
((.endpt 38 22), 0xa792f),
((.endpt 38 35), 0xa7949),
((.up 40 [39, 38, 8]), 0xa213c26811),
((.up 40 [39, 36, 8]), 0xa213c24811),
((.up 40 [39, 48, 8]), 0xc214427811),
((.up 40 [38, 36, 8]), 0xa213424811),
((.up 40 [38, 48, 8]), 0xc214426811),
((.up 40 [36, 48, 8]), 0xc214424811),
((.up 40 [36, 56, 8]), 0xe214424811),
((.up 40 [48, 56, 8]), 0xe218428811),
((.up 41 [42, 43, 57]), 0xe615c2a853),
((.low 41 [42, 45, 33, 57, 9, 105]), 0x2a43483905a0a814c21012),
((.endpt 40 0), 0xa9903),
((.endpt 40 12), 0xa991b),
((.up 42 [41, 34, 10]), 0xaa14c22815),
((.up 42 [46, 34, 58]), 0xea1742a845),
((.up 42 [46, 34, 10]), 0xba15422815),
((.low 42 [44, 46, 34, 58, 10, 106]), 0x2a83503a05c0b015422014),
((.low 42 [41, 44, 46, 58, 10, 106]), 0x2a83503a05c0b015429014),
((.low 42 [41, 44, 46, 34, 10, 106]), 0x2a83502e0580aa14822014),
((.low 42 [41, 44, 46, 34, 58, 106]), 0x2a83503a05c0b015429044),
((.endpt 41 1), 0xaa905)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.endpt 41 11), 0xaa919),
((.endpt 41 19), 0xaa929),
((.endpt 41 35), 0xaa949),
((.up 43 [41, 59, 107]), 0x1ae1dc2b853),
((.up 43 [47, 35, 107]), 0x1ae17c2b847),
((.up 43 [35, 59, 107]), 0x1ae1dc2b847),
((.up 43 [35, 11, 107]), 0x1ae15c23817),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.low 43 [44, 41, 47, 35, 11, 107]), 0x2ac3582f0580ae14823016),
((.low 43 [44, 41, 47, 35, 59, 11]), 0x2ac1d82f0580ae14823016),
((.endpt 42 11), 0xab919),
((.endpt 42 26), 0xab937),
((.endpt 42 35), 0xab949),
((.up 44 [43, 42, 48]), 0xc21642b855),
((.up 44 [43, 42, 60]), 0xf21642b855),
((.up 44 [43, 42, 12]), 0xb215c2a819),
((.up 44 [43, 42, 108]), 0x1b21642b855),
((.up 44 [43, 48, 36]), 0xc21642b849),
((.up 44 [43, 48, 12]), 0xc21642b819),
((.up 44 [42, 48, 36]), 0xc21642a849),
((.up 44 [42, 48, 60]), 0xf21842c855),
((.up 44 [42, 48, 12]), 0xc21642a819),
((.up 44 [42, 48, 108]), 0x1b21842c855),
((.up 44 [42, 36, 60]), 0xf21642a849),
((.up 44 [42, 36, 12]), 0xb215424819),
((.up 44 [42, 36, 108]), 0x1b21642a849),
((.up 44 [42, 60, 12]), 0xf21642a819),
((.up 44 [42, 60, 108]), 0x1b21e42c855),
((.up 44 [42, 12, 108]), 0x1b21642a819),
((.up 44 [48, 36, 12]), 0xc216424819),
((.up 44 [48, 60, 12]), 0xf21842c819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.cycle [44, 48, 60, 64]), 0x1e430859),
((.cycle [44, 60, 108, 124]), 0x1f23643c859),
((.up 45 [46, 41, 13]), 0xba16c2981b),
((.up 46 [48, 42, 38]), 0xc21742a84d),
((.up 46 [48, 42, 62]), 0xfa1842e855),
((.up 46 [48, 42, 110]), 0x1ba1842e855),
((.up 46 [48, 38, 110]), 0x1ba1842e84d),
((.up 46 [48, 62, 110]), 0x1ba1f43085d),
((.up 46 [42, 38, 62]), 0xfa1742a84d),
((.up 46 [42, 62, 110]), 0x1ba1f42e855),
((.cycle [46, 48, 62, 64]), 0x1f43085d),
((.up 47 [48, 45, 39]), 0xc217c2d84f),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 63]), 0xfe1842f857),
((.up 47 [48, 43, 111]), 0x1be1842f857),
((.up 47 [48, 39, 63]), 0xfe1842f84f),
((.up 47 [48, 39, 15]), 0xc217c2781f),
((.up 47 [48, 39, 111]), 0x1be1842f84f),
((.up 47 [48, 63, 111]), 0x1be1fc3085f),
((.cycle [47, 48, 63, 64]), 0x1fc3085f),
((.up 48 [47, 46, 64]), 0x1842f85d),
((.up 48 [47, 64, 16]), 0x1842f821),
((.up 48 [46, 64, 16]), 0x1842e821),
((.low 48 [47, 46, 44, 40, 16, 112]), 0x5803085e0b816028020),
((.endpt 47 1), 0xb0905),
((.endpt 47 2), 0xb0907),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919),
((.endpt 47 19), 0xb0929),
((.endpt 47 21), 0xb092d),
((.endpt 47 22), 0xb092f),
((.endpt 47 26), 0xb0937)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.endpt 47 31), 0xb0941),
((.endpt 47 35), 0xb0949),
((.endpt 47 37), 0xb094d),
((.endpt 47 38), 0xb094f),
((.endpt 47 41), 0xb0955),
((.endpt 47 42), 0xb0957),
((.up 49 [50, 51, 113]), 0x1c619c32863),
((.up 49 [50, 53, 113]), 0x1c61ac32863),
((.up 49 [50, 57, 113]), 0x1c61cc32863),
((.up 49 [51, 53, 113]), 0x1c61ac33863),
((.up 49 [51, 57, 113]), 0x1c61cc33863),
((.up 49 [53, 57, 113]), 0x1c61cc35863),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c8350660c818c21022),
((.endpt 48 0), 0xb1903),
((.endpt 48 12), 0xb191b),
((.low 50 [52, 54, 58, 34, 18, 114]), 0x2c83903a06c0d019422024),
((.endpt 49 19), 0xb2929),
((.up 52 [51, 36, 20]), 0xd219c24829),
((.up 52 [50, 36, 20]), 0xd219424829),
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
((.cycle [52, 56, 60, 64]), 0x1e438869),
((.up 53 [55, 49, 21]), 0xde1ac3182b),
((.up 54 [53, 38, 22]), 0xda1ac2682d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.up 54 [56, 62, 38]), 0xfa1c43684d),
((.up 54 [56, 62, 22]), 0xfa1c43682d),
((.up 54 [56, 62, 118]), 0x1da1f43886d),
((.up 54 [56, 38, 22]), 0xe21b42682d),
((.up 54 [56, 38, 118]), 0x1da1c43684d),
((.up 54 [56, 22, 118]), 0x1da1c43682d),
((.up 54 [50, 38, 22]), 0xda1942682d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.up 54 [38, 22, 118]), 0x1da1b42682d),
((.cycle [54, 56, 62, 64]), 0x1f43886d),
((.up 55 [56, 63, 23]), 0xfe1c43782f),
((.up 55 [56, 39, 23]), 0xe21bc2782f),
((.up 55 [56, 23, 119]), 0x1de1c43782f),
((.up 55 [53, 39, 23]), 0xde1ac2782f),
((.up 55 [51, 63, 23]), 0xfe1bc3382f),
((.up 55 [51, 39, 23]), 0xde19c2782f),
((.up 55 [63, 39, 23]), 0xfe1bc2782f),
((.up 55 [63, 23, 119]), 0x1de1fc3782f),
((.cycle [55, 56, 63, 64]), 0x1fc3886f),
((.up 56 [55, 52, 64]), 0x1c437869),
((.up 56 [54, 52, 120]), 0x1e21c436869),
((.up 56 [54, 64, 120]), 0x3c43886d),
((.up 56 [52, 64, 120]), 0x3c438869),
((.low 56 [55, 54, 52, 40, 24, 120]), 0x2e03c03886e0d81a028030),
((.endpt 55 7), 0xb8911),
((.endpt 55 11), 0xb8919),
((.endpt 55 19), 0xb8929),
((.endpt 55 21), 0xb892d),
((.endpt 55 22), 0xb892f),
((.endpt 55 35), 0xb8949),
((.endpt 55 37), 0xb894d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.endpt 55 47), 0xb8961),
((.up 57 [58, 49, 41]), 0xea1cc31853),
((.up 57 [49, 41, 25]), 0xe618c29833),
((.up 58 [60, 62, 42]), 0xfa1e43a855),
((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 62, 122]), 0x1ea1f43c875),
((.up 58 [60, 42, 26]), 0xf21d42a835),
((.up 58 [60, 26, 122]), 0x1ea1e43a835),
((.up 58 [62, 42, 26]), 0xfa1d42a835),
((.up 58 [62, 42, 122]), 0x1ea1f43a855),
((.up 58 [42, 26, 122]), 0x1ea1d42a835),
((.cycle [58, 60, 62, 64]), 0x1f43c875),
((.up 59 [60, 57, 27]), 0xf21dc39837),
((.up 59 [60, 63, 43]), 0xfe1e43b857),
((.up 59 [60, 63, 27]), 0xfe1e43b837),
((.up 59 [60, 43, 27]), 0xf21dc2b837),
((.up 59 [60, 43, 123]), 0x1ee1e43b857),
((.up 59 [60, 27, 123]), 0x1ee1e43b837),
((.up 59 [57, 43, 27]), 0xee1cc2b837),
((.up 59 [63, 43, 27]), 0xfe1dc2b837),
((.up 59 [63, 43, 123]), 0x1ee1fc3b857),
((.up 59 [63, 27, 123]), 0x1ee1fc3b837),
((.up 59 [43, 27, 123]), 0x1ee1dc2b837),
((.up 60 [59, 64, 124]), 0x3e43c877),
((.up 60 [58, 64, 52]), 0x1e43a869),
((.up 60 [64, 52, 28]), 0x1e434839),
((.up 60 [64, 52, 124]), 0x3e43c869),
((.up 60 [64, 28, 124]), 0x3e43c839),
((.low 60 [59, 58, 52, 44, 28, 124]), 0x2f03e03c8760e81a02c038),
((.endpt 59 7), 0xbc911),
((.endpt 59 11), 0xbc919),
((.endpt 59 19), 0xbc929)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.endpt 59 26), 0xbc937),
((.endpt 59 35), 0xbc949),
((.endpt 59 47), 0xbc961),
((.cycle [61, 62, 63, 64]), 0x1fc3e87b),
((.low 62 [61, 58, 54, 46, 30, 126]), 0x2f83f03e87a0e81b02e03c),
((.endpt 61 11), 0xbe919),
((.endpt 61 35), 0xbe949),
((.low 63 [61, 59, 55, 47, 31, 127]), 0x2fc3f83f87a0ec1b82f03e),
((.endpt 62 47), 0xbf961),
((.up 64 [63, 62, 48]), 0x1fc3e861),
((.up 64 [63, 60, 48]), 0x1fc3c861),
((.up 64 [63, 56, 48]), 0x1fc38861),
((.up 64 [63, 48, 32]), 0x1fc30841),
((.up 64 [63, 48, 128]), 0x4043f861),
((.up 64 [62, 60, 56]), 0x1f43c871),
((.up 64 [62, 60, 48]), 0x1f43c861),
((.up 64 [62, 56, 48]), 0x1f438861),
((.up 64 [62, 48, 32]), 0x1f430841),
((.up 64 [62, 48, 128]), 0x4043e861),
((.up 64 [60, 56, 48]), 0x1e438861),
((.up 64 [60, 56, 128]), 0x4043c871),
((.up 64 [60, 48, 32]), 0x1e430841),
((.up 64 [60, 48, 128]), 0x4043c861),
((.up 64 [56, 48, 32]), 0x1c430841),
((.up 64 [56, 48, 128]), 0x40438861),
((.up 64 [48, 32, 128]), 0x40430841),
((.low 64 [63, 62, 60, 56, 48, 128]), 0x6008007e0f81e038060),
((.endpt 63 0), 0xc0903),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803),
((.up 66 [65, 74, 82]), 0x14a25442883),
((.up 67 [65, 75, 83]), 0x14e25c43883)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.up 68 [72, 76, 84]), 0x15226448889),
((.up 68 [72, 76, 100]), 0x19226448889),
((.up 68 [72, 84, 100]), 0x1922a448889),
((.up 70 [72, 78, 102]), 0x19a2744888d),
((.up 70 [72, 86, 102]), 0x19a2b44888d),
((.low 70 [69, 66, 78, 86, 102, 6]), 0x3305609c11a2284200c),
((.up 71 [72, 79, 87]), 0x15e27c4888f),
((.up 71 [72, 79, 103]), 0x19e27c4888f),
((.up 71 [72, 87, 103]), 0x19e2bc4888f),
((.up 72 [71, 70, 8]), 0x12223c46811),
((.up 72 [71, 68, 8]), 0x12223c44811),
((.up 72 [71, 80, 8]), 0x14224447811),
((.up 72 [71, 88, 8]), 0x16224447811),
((.up 72 [71, 104, 8]), 0x1a224447811),
((.up 72 [70, 68, 8]), 0x12223444811),
((.up 72 [70, 80, 8]), 0x14224446811),
((.up 72 [70, 88, 8]), 0x16224446811),
((.up 72 [70, 104, 8]), 0x1a224446811),
((.up 72 [68, 80, 8]), 0x14224444811),
((.up 72 [68, 88, 8]), 0x16224444811),
((.up 72 [68, 104, 8]), 0x1a224444811),
((.up 72 [80, 88, 8]), 0x16228448811),
((.up 72 [80, 104, 8]), 0x1a228448811),
((.up 72 [88, 104, 8]), 0x1a22c448811),
((.low 72 [71, 70, 68, 80, 88, 104]), 0x340580a012223846088),
((.up 73 [74, 77, 65]), 0x13625449883),
((.up 73 [75, 77, 65]), 0x13625c49883),
((.up 74 [76, 78, 90]), 0x16a2744c895),
((.up 74 [76, 78, 106]), 0x1aa2744c895),
((.up 74 [76, 90, 106]), 0x1aa2d44c895),
((.up 74 [76, 90, 10]), 0x16a2644a815),
((.up 74 [78, 90, 106]), 0x1aa2d44e895)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.up 74 [90, 106, 10]), 0x1aa2d44a815),
((.low 74 [73, 78, 66, 90, 106, 10]), 0x3505a09c12a24842014),
((.low 74 [73, 76, 78, 66, 90, 10]), 0x2d04e09812a24842014),
((.cycle [74, 76, 106, 108]), 0x1b23544c895),
((.cycle [74, 90, 106, 122]), 0x1ea3545a895),
((.up 75 [76, 79, 107]), 0x1ae27c4c897),
((.up 75 [76, 91, 107]), 0x1ae2dc4c897),
((.up 75 [76, 91, 11]), 0x16e2644b817),
((.up 75 [76, 107, 11]), 0x1ae2644b817),
((.up 75 [79, 91, 107]), 0x1ae2dc4f897),
((.up 75 [79, 107, 11]), 0x1ae27c4b817),
((.up 75 [91, 107, 11]), 0x1ae2dc4b817),
((.low 75 [73, 79, 67, 91, 107, 11]), 0x3585b09e12e24843016),
((.low 75 [76, 73, 79, 67, 107, 11]), 0x3584f09812e24843016),
((.low 75 [76, 73, 79, 67, 91, 11]), 0x2d84f09812e24843016),
((.cycle [75, 76, 91, 92]), 0x1722dc4c897),
((.cycle [75, 76, 107, 108]), 0x1b235c4c897),
((.up 76 [75, 74, 92]), 0x1722644b895),
((.up 76 [75, 74, 12]), 0x13225c4a819),
((.up 76 [75, 92, 108]), 0x1b22e44c897),
((.up 76 [75, 92, 12]), 0x1722644b819),
((.up 76 [75, 108, 12]), 0x1b22644b819),
((.up 76 [74, 80, 12]), 0x1422644a819),
((.up 76 [74, 68, 92]), 0x1722644a889),
((.up 76 [74, 68, 12]), 0x13225444819),
((.up 76 [74, 92, 12]), 0x1722644a819),
((.up 76 [80, 108, 12]), 0x1b22844c819),
((.up 76 [68, 92, 108]), 0x1b22e44c889),
((.up 76 [68, 92, 12]), 0x17226444819),
((.up 76 [68, 108, 12]), 0x1b226444819),
((.up 76 [92, 108, 12]), 0x1b22e44c819),
((.low 76 [74, 80, 68, 92, 108, 12]), 0x3605c0a013225044018)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.low 76 [75, 80, 68, 92, 108, 12]), 0x3605c0a013225844018),
((.low 76 [75, 74, 80, 92, 108, 12]), 0x3605c0a01322584a018),
((.low 76 [75, 74, 80, 68, 108, 12]), 0x3605009912c25044018),
((.low 76 [75, 74, 80, 68, 92, 12]), 0x2e05009912c25044018),
((.low 76 [75, 74, 80, 68, 92, 108]), 0x3605c0a01322584a088),
((.cycle [76, 92, 108, 124]), 0x1f23645c899),
((.up 77 [78, 79, 13]), 0x13e2744d81b),
((.up 77 [78, 93, 13]), 0x1762744d81b),
((.up 77 [78, 109, 13]), 0x1b62744d81b),
((.up 77 [79, 93, 13]), 0x17627c4d81b),
((.up 77 [79, 109, 13]), 0x1b627c4d81b),
((.up 77 [93, 109, 13]), 0x1b62ec4d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x3685d09e13826c4908a),
((.up 78 [77, 80, 74]), 0x1422744d895),
((.up 78 [77, 74, 94]), 0x17a2744d895),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 78 [77, 70, 94]), 0x17a2744d88d),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.low 78 [80, 74, 70, 94, 110, 14]), 0x3705e0a013a2504601c),
((.up 79 [77, 75, 95]), 0x17e27c4d897),
((.up 79 [77, 75, 111]), 0x1be27c4d897),
((.up 79 [77, 71, 95]), 0x17e27c4d88f),
((.up 79 [77, 71, 111]), 0x1be27c4d88f),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b),
((.low 79 [80, 75, 71, 95, 111, 15]), 0x3785f0a013e2584701e),
((.up 80 [79, 72, 96]), 0x1822844f891),
((.up 80 [78, 72, 96]), 0x1822844e891),
((.up 80 [76, 72, 96]), 0x1822844c891),
((.up 81 [82, 65, 113]), 0x1c629451883),
((.up 82 [84, 86, 90]), 0x16a2b4548a5),
((.up 82 [84, 86, 18]), 0x15a2a452825),
((.up 82 [84, 90, 18]), 0x16a2a452825)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.up 82 [86, 90, 18]), 0x16a2b452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x3905a0ac14a28842024),
((.low 82 [81, 84, 90, 66, 114, 18]), 0x3905a0a814a28842024),
((.up 83 [84, 87, 91]), 0x16e2bc548a7),
((.up 83 [84, 87, 19]), 0x15e2a453827),
((.up 83 [84, 91, 19]), 0x16e2a453827),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x3985b0ae14e28843026),
((.low 83 [84, 81, 91, 67, 115, 19]), 0x3985b0a814e28843026),
((.low 83 [84, 81, 87, 67, 115, 19]), 0x398570a814e28843026),
((.up 84 [83, 92, 116]), 0x1d22e4548a7),
((.up 84 [82, 116, 20]), 0x1d22a452829),
((.up 84 [92, 116, 20]), 0x1d22e454829),
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 88, 68, 116, 20]), 0x3a0580a914c29044028),
((.low 84 [83, 82, 88, 92, 116, 20]), 0x3a05c0b015229852028),
((.low 84 [83, 82, 88, 92, 68, 20]), 0x2e0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 116]), 0x3a05c0b015229852088),
((.cycle [84, 92, 116, 124]), 0x1f23a45c8a9),
((.low 85 [87, 81, 93, 69, 117, 21]), 0x3a85d0ae1562884502a),
((.low 85 [86, 87, 81, 93, 69, 117]), 0x3a85d0ae1582ac5108a),
((.up 86 [85, 94, 118]), 0x1da2f4568ab),
((.up 86 [82, 94, 118]), 0x1da2f4568a5),
((.low 86 [88, 82, 94, 70, 118, 22]), 0x3b05e0b015a2904602c),
((.low 86 [85, 88, 94, 70, 118, 22]), 0x3b05e0b015a2a84602c),
((.cycle [86, 94, 118, 126]), 0x1fa3b45e8ad),
((.up 87 [85, 71, 119]), 0x1de2bc5588f),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x3b85f0b015e2984702e),
((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e),
((.low 87 [88, 85, 83, 95, 119, 23]), 0x3b85f0b015e2a85302e),
((.up 88 [87, 96, 72]), 0x1822c457891),
((.up 88 [87, 72, 120]), 0x1e22c457891)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.up 88 [86, 84, 72]), 0x1622b454891),
((.up 88 [86, 96, 72]), 0x1822c456891),
((.up 88 [86, 72, 120]), 0x1e22c456891),
((.up 88 [84, 96, 72]), 0x1822c454891),
((.up 88 [84, 72, 120]), 0x1e22c454891),
((.up 88 [96, 72, 120]), 0x1e230458891),
((.low 89 [90, 93, 81, 73, 121, 25]), 0x3c85d0b416628849032),
((.low 89 [90, 91, 93, 81, 73, 121]), 0x3c85d0b61682cc51092),
((.cycle [89, 90, 91, 92]), 0x1722dc5a8b3),
((.up 90 [89, 94, 74]), 0x17a2d459895),
((.up 90 [89, 94, 122]), 0x1ea2f45a8b3),
((.up 90 [92, 94, 74]), 0x17a2e45a895),
((.up 90 [92, 74, 26]), 0x1722d44a835),
((.up 90 [94, 82, 74]), 0x17a2d452895),
((.up 90 [94, 82, 122]), 0x1ea2f45a8a5),
((.up 90 [94, 74, 122]), 0x1ea2f45a895),
((.up 90 [82, 74, 122]), 0x1ea2d452895),
((.low 90 [92, 94, 82, 74, 122, 26]), 0x3d05e0b816a2904a034),
((.low 90 [89, 94, 82, 74, 122, 26]), 0x3d05e0b51642904a034),
((.cycle [90, 92, 94, 96]), 0x1822f45c8b5),
((.up 91 [92, 95, 83]), 0x17e2e45b8a7),
((.up 91 [92, 75, 27]), 0x1722dc4b837),
((.up 91 [89, 95, 75]), 0x17e2dc59897),
((.up 91 [95, 83, 75]), 0x17e2dc53897),
((.up 91 [95, 83, 123]), 0x1ee2fc5b8a7),
((.up 91 [95, 75, 123]), 0x1ee2fc5b897),
((.up 91 [95, 75, 27]), 0x17e2dc4b837),
((.up 91 [95, 123, 27]), 0x1ee2fc5b837),
((.low 91 [92, 95, 83, 75, 123, 27]), 0x3d85f0b816e2984b036),
((.low 91 [92, 89, 95, 75, 123, 27]), 0x3d85f0b816e2c84b036),
((.low 91 [92, 89, 95, 83, 123, 27]), 0x3d85f0b816e2c853036),
((.cycle [91, 92, 95, 96]), 0x1822fc5c8b7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.up 92 [91, 90, 96]), 0x1822e45b8b5),
((.up 92 [91, 90, 124]), 0x1f22e45b8b5),
((.up 92 [91, 96, 84]), 0x1822e45b8a9),
((.up 92 [91, 96, 76]), 0x1822e45b899),
((.up 92 [91, 96, 124]), 0x1f23045c8b7),
((.up 92 [91, 96, 28]), 0x1822e45b839),
((.up 92 [91, 84, 124]), 0x1f22e45b8a9),
((.up 92 [91, 76, 124]), 0x1f22e45b899),
((.up 92 [91, 124, 28]), 0x1f22e45b839),
((.up 92 [90, 96, 84]), 0x1822e45a8a9),
((.up 92 [90, 96, 76]), 0x1822e45a899),
((.up 92 [90, 96, 124]), 0x1f23045c8b5),
((.up 92 [90, 84, 124]), 0x1f22e45a8a9),
((.up 92 [90, 76, 124]), 0x1f22e45a899),
((.up 92 [90, 124, 28]), 0x1f22e45a839),
((.up 92 [96, 84, 76]), 0x1822e454899),
((.up 92 [96, 84, 124]), 0x1f23045c8a9),
((.up 92 [96, 76, 124]), 0x1f23045c899),
((.up 92 [96, 76, 28]), 0x1822e44c839),
((.up 92 [96, 124, 28]), 0x1f23045c839),
((.up 92 [84, 76, 124]), 0x1f22e454899),
((.low 92 [91, 90, 84, 76, 124, 28]), 0x3e05c8b61682a04c038),
((.up 93 [94, 95, 77]), 0x17e2f45d89b),
((.up 93 [94, 89, 77]), 0x17a2ec5989b),
((.up 93 [94, 77, 125]), 0x1f62f45d89b),
((.up 93 [95, 77, 125]), 0x1f62fc5d89b),
((.up 94 [93, 96, 90]), 0x1822f45d8b5),
((.up 94 [93, 96, 86]), 0x1822f45d8ad),
((.up 94 [93, 96, 126]), 0x1fa3045e8bb),
((.up 94 [93, 90, 126]), 0x1fa2f45d8b5),
((.up 94 [93, 86, 126]), 0x1fa2f45d8ad),
((.up 94 [96, 90, 86]), 0x1822f45a8ad)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.up 94 [96, 90, 78]), 0x1822f45a89d),
((.up 94 [96, 90, 126]), 0x1fa3045e8b5),
((.up 94 [96, 90, 30]), 0x1822f45a83d),
((.up 94 [96, 86, 78]), 0x1822f45689d),
((.up 94 [96, 86, 126]), 0x1fa3045e8ad),
((.up 94 [96, 86, 30]), 0x1822f45683d),
((.up 94 [96, 78, 126]), 0x1fa3045e89d),
((.up 94 [96, 126, 30]), 0x1fa3045e83d),
((.up 94 [90, 86, 126]), 0x1fa2f45a8ad),
((.up 94 [90, 78, 126]), 0x1fa2f45a89d),
((.up 94 [90, 126, 30]), 0x1fa2f45a83d),
((.low 94 [93, 90, 86, 78, 126, 30]), 0x3f05e8ba1682b04e03c),
((.cycle [94, 96, 126, 128]), 0x2023f4608bd),
((.up 95 [96, 93, 91]), 0x1822fc5d8b7),
((.up 95 [96, 93, 87]), 0x1822fc5d8af),
((.up 95 [96, 93, 127]), 0x1fe3045f8bb),
((.up 95 [96, 91, 87]), 0x1822fc5b8af),
((.up 95 [96, 91, 79]), 0x1822fc5b89f),
((.up 95 [96, 91, 127]), 0x1fe3045f8b7),
((.up 95 [96, 87, 79]), 0x1822fc5789f),
((.up 95 [96, 87, 127]), 0x1fe3045f8af),
((.up 95 [96, 87, 31]), 0x1822fc5783f),
((.up 95 [96, 79, 127]), 0x1fe3045f89f),
((.up 95 [96, 79, 31]), 0x1822fc4f83f),
((.up 95 [96, 127, 31]), 0x1fe3045f83f),
((.up 95 [93, 91, 127]), 0x1fe2fc5d8b7),
((.up 95 [93, 87, 127]), 0x1fe2fc5d8af),
((.up 95 [91, 87, 127]), 0x1fe2fc5b8af),
((.up 95 [91, 79, 127]), 0x1fe2fc5b89f),
((.up 95 [91, 127, 31]), 0x1fe2fc5b83f),
((.up 95 [87, 79, 127]), 0x1fe2fc5789f),
((.low 95 [93, 91, 87, 79, 127, 31]), 0x3f85f8ba16c2b84f03e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.cycle [95, 96, 127, 128]), 0x2023fc608bf),
((.low 96 [94, 92, 88, 80, 128, 32]), 0x400608bc1702c050040),
((.low 96 [95, 92, 88, 80, 128, 32]), 0x400608be1702c050040),
((.low 96 [95, 94, 88, 80, 128, 32]), 0x400608be1782c050040),
((.low 96 [95, 94, 92, 80, 128, 32]), 0x400608be1782e050040),
((.low 96 [95, 94, 92, 88, 128, 32]), 0x400608be1782e058040),
((.low 96 [95, 94, 92, 88, 80, 32]), 0x3045f0bc1702c050040),
((.low 96 [95, 94, 92, 88, 80, 128]), 0x400608be1782e0580a0),
((.up 97 [98, 113, 65]), 0x38c62883),
((.up 97 [99, 113, 65]), 0x38c63883),
((.up 97 [101, 113, 65]), 0x38c65883),
((.up 97 [105, 113, 65]), 0x38c69883),
((.up 97 [113, 65, 33]), 0x38c41843),
((.up 100 [104, 108, 36]), 0x1b234464849),
((.up 100 [104, 116, 36]), 0x1d234464849),
((.up 100 [108, 116, 36]), 0x1d236464849),
((.up 100 [116, 68, 36]), 0x1d232444849),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a0680c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x360680c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x3a06c0d019231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x3a06c0d019231862088),
((.cycle [100, 108, 116, 124]), 0x1f23a46c8c9),
((.low 102 [101, 98, 110, 118, 70, 38]), 0x3b06e0cd1943104604c),
((.low 102 [101, 104, 98, 118, 70, 38]), 0x3b0680cd1943104604c),
((.low 102 [101, 104, 98, 110, 70, 38]), 0x370680cd1943104604c),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x3b06e0d019a3286204c),
((.low 102 [101, 104, 98, 110, 118, 70]), 0x3b06e0d019a3286208c),
((.cycle [102, 110, 118, 126]), 0x1fa3b46e8cd),
((.low 103 [101, 99, 111, 119, 71, 39]), 0x3b86f0cf1943184704e),
((.low 103 [104, 99, 111, 119, 71, 39]), 0x3b86f0d019e3184704e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.low 103 [104, 101, 99, 111, 71, 39]), 0x378680cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x3b86f0d019e3286304e),
((.cycle [103, 111, 119, 127]), 0x1fe3bc6f8cf),
((.up 104 [103, 102, 72]), 0x1a233c66891),
((.up 104 [103, 100, 72]), 0x1a233c64891),
((.up 104 [103, 120, 72]), 0x1e234467891),
((.up 104 [102, 100, 72]), 0x1a233464891),
((.up 104 [102, 120, 72]), 0x1e234466891),
((.up 104 [100, 120, 72]), 0x1e234464891),
((.up 105 [106, 107, 109]), 0x1b635c6a8d3),
((.up 106 [108, 110, 122]), 0x1ea3746c8d5),
((.up 106 [108, 110, 42]), 0x1ba3646a855),
((.up 106 [108, 122, 74]), 0x1ea3646a895),
((.up 106 [108, 74, 42]), 0x1b23544a855),
((.up 106 [110, 122, 74]), 0x1ea3746a895),
((.up 106 [110, 122, 42]), 0x1ea3746a855),
((.up 106 [110, 74, 42]), 0x1ba3544a855),
((.up 106 [122, 74, 42]), 0x1ea3544a855),
((.low 106 [105, 110, 98, 122, 74, 42]), 0x3d06e0d51a43104a054),
((.low 106 [105, 108, 98, 122, 74, 42]), 0x3d06c0d51a43104a054),
((.low 106 [105, 108, 110, 98, 74, 42]), 0x3706c0d51a43104a054),
((.low 106 [105, 108, 110, 98, 122, 42]), 0x3d06e0d81aa34862054),
((.cycle [106, 108, 122, 124]), 0x1f23d46c8d5),
((.cycle [106, 110, 122, 126]), 0x1fa3d46e8d5),
((.up 107 [108, 111, 123]), 0x1ee37c6c8d7),
((.up 107 [108, 111, 75]), 0x1be3646b897),
((.up 107 [108, 111, 43]), 0x1be3646b857),
((.up 107 [108, 123, 75]), 0x1ee3646b897),
((.up 107 [108, 123, 43]), 0x1ee3646b857),
((.up 107 [111, 75, 43]), 0x1be35c4b857),
((.up 107 [123, 75, 43]), 0x1ee35c4b857),
((.low 107 [105, 111, 99, 123, 75, 43]), 0x3d86f0d71a43184b056)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.low 107 [108, 105, 111, 99, 123, 75]), 0x3d86f0d81ae34863096),
((.cycle [107, 108, 123, 124]), 0x1f23dc6c8d7),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 100]), 0x1b235c6a8c9),
((.up 108 [107, 106, 124]), 0x1f23646b8d5),
((.up 108 [107, 106, 76]), 0x1b235c6a899),
((.up 108 [107, 100, 124]), 0x1f23646b8c9),
((.up 108 [107, 100, 76]), 0x1b235c64899),
((.up 108 [107, 124, 76]), 0x1f23646b899),
((.up 108 [107, 124, 44]), 0x1f23646b859),
((.up 108 [106, 100, 124]), 0x1f23646a8c9),
((.up 108 [106, 100, 76]), 0x1b235464899),
((.up 108 [106, 124, 76]), 0x1f23646a899),
((.up 108 [106, 124, 44]), 0x1f23646a859),
((.up 108 [106, 76, 44]), 0x1b23544c859),
((.up 108 [100, 124, 76]), 0x1f236464899),
((.up 108 [100, 124, 44]), 0x1f236464859),
((.up 108 [100, 76, 44]), 0x1b23244c859),
((.up 108 [124, 76, 44]), 0x1f23644c859),
((.low 108 [106, 112, 100, 124, 76, 44]), 0x7c0d91a83204c058),
((.low 108 [107, 112, 100, 124, 76, 44]), 0x7c0d91ac3204c058),
((.low 108 [107, 106, 112, 100, 76, 44]), 0x6c8d61a83204c058),
((.low 108 [107, 106, 112, 100, 124, 44]), 0x7c0d91ac35064058),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 109 [110, 125, 77]), 0x1f63746d89b),
((.up 109 [111, 101, 77]), 0x1be36c6589b),
((.up 109 [111, 125, 77]), 0x1f637c6d89b),
((.low 109 [110, 111, 105, 101, 125, 45]), 0x3e86f0dc1b63486505a),
((.up 110 [109, 106, 126]), 0x1fa3746d8d5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.up 110 [109, 102, 126]), 0x1fa3746d8cd),
((.up 110 [106, 102, 126]), 0x1fa3746a8cd),
((.up 110 [106, 102, 78]), 0x1ba3546689d),
((.up 110 [106, 102, 46]), 0x1ba3546685d),
((.up 110 [106, 126, 78]), 0x1fa3746a89d),
((.up 110 [106, 126, 46]), 0x1fa3746a85d),
((.up 110 [102, 126, 78]), 0x1fa3746689d),
((.up 110 [102, 126, 46]), 0x1fa3746685d),
((.low 110 [112, 106, 102, 126, 78, 46]), 0x7e0dd1a83304e05c),
((.low 110 [109, 112, 102, 126, 78, 46]), 0x7e0dd1b43304e05c),
((.low 110 [109, 112, 106, 102, 126, 46]), 0x7e0dd1b43506605c),
((.up 111 [109, 107, 127]), 0x1fe37c6d8d7),
((.up 111 [109, 103, 127]), 0x1fe37c6d8cf),
((.up 111 [109, 127, 47]), 0x1fe37c6d85f),
((.up 111 [107, 103, 127]), 0x1fe37c6b8cf),
((.up 111 [107, 127, 79]), 0x1fe37c6b89f),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f),
((.up 111 [103, 127, 79]), 0x1fe37c6789f),
((.low 111 [112, 109, 107, 127, 79, 47]), 0x7f0df1b43584f05e),
((.low 111 [112, 109, 107, 103, 79, 47]), 0x6f8da1ac3384f05e),
((.up 113 [114, 97, 49]), 0x39471863),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 114 [113, 122, 82]), 0x1ea394718a5),
((.up 116 [120, 124, 100]), 0x1f23c4748c9),
((.up 116 [120, 124, 84]), 0x1f23c4748a9),
((.up 116 [120, 124, 52]), 0x1f23c474869),
((.up 116 [120, 100, 84]), 0x1e23a4648a9),
((.up 116 [120, 100, 52]), 0x1e23a464869),
((.up 116 [120, 84, 52]), 0x1e23a454869),
((.up 116 [124, 100, 84]), 0x1f23a4648a9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.up 116 [124, 100, 52]), 0x1f23a464869),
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
((.up 118 [126, 102, 86]), 0x1fa3b4668ad),
((.up 118 [126, 102, 54]), 0x1fa3b46686d),
((.up 118 [126, 86, 54]), 0x1fa3b45686d),
((.low 118 [117, 114, 126, 102, 86, 54]), 0x3f0768ea1c83305606c),
((.low 118 [117, 120, 114, 102, 86, 54]), 0x3c0768ea1c83305606c),
((.low 118 [117, 120, 114, 126, 86, 54]), 0x3f0780ed1d43905606c),
((.cycle [118, 120, 126, 128]), 0x2023f4788ed),
((.up 119 [120, 127, 103]), 0x1fe3c4778cf),
((.up 119 [120, 127, 87]), 0x1fe3c4778af),
((.up 119 [120, 127, 55]), 0x1fe3c47786f),
((.up 119 [120, 103, 87]), 0x1e23bc678af),
((.up 119 [120, 87, 55]), 0x1e23bc5786f),
((.up 119 [127, 103, 87]), 0x1fe3bc678af),
((.up 119 [127, 103, 55]), 0x1fe3bc6786f),
((.low 119 [117, 115, 127, 103, 87, 55]), 0x3f8778ea1cc3385706e),
((.cycle [119, 120, 127, 128]), 0x2023fc788ef),
((.up 120 [119, 118, 116]), 0x1e23bc768e9),
((.up 120 [119, 116, 88]), 0x1e23bc748b1),
((.up 120 [118, 116, 104]), 0x1e23b4748d1),
((.up 120 [118, 116, 56]), 0x1e23b474871)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.low 120 [118, 116, 128, 104, 88, 56]), 0x400788ec1d034058070),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x400788ee1d034058070),
((.low 120 [119, 118, 128, 104, 88, 56]), 0x400788ee1d834058070),
((.low 120 [119, 118, 116, 104, 88, 56]), 0x3c4770ec1d034058070),
((.low 120 [119, 118, 116, 128, 88, 56]), 0x400788ee1d83a058070),
((.low 120 [119, 118, 116, 128, 104, 56]), 0x400788ee1d83a068070),
((.up 122 [124, 126, 106]), 0x1fa3e47a8d5),
((.up 122 [124, 126, 90]), 0x1fa3e47a8b5),
((.up 122 [124, 126, 58]), 0x1fa3e47a875),
((.up 122 [124, 106, 90]), 0x1f23d46a8b5),
((.up 122 [124, 90, 58]), 0x1f23d45a875),
((.up 122 [126, 106, 90]), 0x1fa3d46a8b5),
((.up 122 [126, 106, 58]), 0x1fa3d46a875),
((.up 122 [106, 90, 58]), 0x1ea3545a875),
((.low 122 [121, 126, 114, 106, 90, 58]), 0x3f07a8f21c83505a074),
((.low 122 [121, 124, 126, 114, 90, 58]), 0x3f07c0f51e43905a074),
((.up 123 [124, 121, 127]), 0x1fe3e47b8f3),
((.up 123 [124, 127, 107]), 0x1fe3e47b8d7),
((.up 123 [124, 127, 91]), 0x1fe3e47b8b7),
((.up 123 [124, 127, 59]), 0x1fe3e47b877),
((.up 123 [124, 107, 91]), 0x1f23dc6b8b7),
((.up 123 [127, 107, 91]), 0x1fe3dc6b8b7),
((.up 123 [127, 107, 59]), 0x1fe3dc6b877),
((.low 123 [121, 127, 115, 107, 91, 59]), 0x3f87b8f21cc3585b076),
((.low 123 [124, 121, 115, 107, 91, 59]), 0x3e07b8f21cc3585b076),
((.low 123 [124, 121, 127, 115, 91, 59]), 0x3f87c0f71e43985b076),
((.up 124 [123, 116, 108]), 0x1f23dc748d9),
((.up 124 [123, 108, 92]), 0x1f23dc6c8b9),
((.up 124 [128, 108, 60]), 0x2023e46c879),
((.up 124 [116, 108, 92]), 0x1f23a46c8b9),
((.up 124 [116, 108, 60]), 0x1f23a46c879),
((.up 124 [108, 92, 60]), 0x1f23645c879)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.low 124 [122, 128, 116, 108, 92, 60]), 0x4007c8f41d03605c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x4007c8f61d03605c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x4007c8f61e83605c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x4007c8f61e83a05c078),
((.low 124 [123, 122, 128, 116, 108, 60]), 0x4007c8f61e83a06c078),
((.low 124 [123, 122, 128, 116, 108, 92]), 0x4007c8f61e83a06c0b8),
((.up 125 [126, 127, 109]), 0x1fe3f47d8db),
((.up 125 [126, 127, 93]), 0x1fe3f47d8bb),
((.up 125 [127, 109, 61]), 0x1fe3ec6d87b),
((.cycle [125, 126, 127, 128]), 0x2023fc7e8fb),
((.up 126 [125, 122, 94]), 0x1fa3ec7a8bd),
((.up 126 [125, 118, 110]), 0x1fa3ec768dd),
((.up 126 [125, 118, 94]), 0x1fa3ec768bd),
((.up 126 [125, 110, 94]), 0x1fa3ec6e8bd),
((.up 126 [122, 118, 94]), 0x1fa3d4768bd),
((.up 126 [122, 110, 94]), 0x1fa3d46e8bd),
((.up 126 [118, 110, 94]), 0x1fa3b46e8bd),
((.low 126 [128, 122, 118, 110, 94, 62]), 0x4007e8f41d83705e07c),
((.low 126 [125, 128, 118, 110, 94, 62]), 0x4007e8fa1d83705e07c),
((.low 126 [125, 128, 122, 110, 94, 62]), 0x4007e8fa1e83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0x4007e8fa1e83b05e07c),
((.low 126 [125, 128, 122, 118, 110, 62]), 0x4007e8fa1e83b06e07c),
((.up 127 [125, 123, 95]), 0x1fe3ec7b8bf),
((.up 127 [125, 119, 111]), 0x1fe3ec778df),
((.up 127 [125, 119, 95]), 0x1fe3ec778bf),
((.up 127 [125, 111, 95]), 0x1fe3ec6f8bf),
((.up 127 [123, 119, 111]), 0x1fe3dc778df),
((.up 127 [123, 119, 95]), 0x1fe3dc778bf),
((.up 127 [123, 111, 95]), 0x1fe3dc6f8bf),
((.up 127 [123, 95, 63]), 0x1fe3dc5f87f),
((.up 127 [119, 111, 95]), 0x1fe3bc6f8bf),
((.up 127 [111, 95, 63]), 0x1fe37c5f87f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.low 127 [125, 123, 119, 111, 95, 63]), 0x3fc7d0f61dc3785f07e),
((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e),
((.low 127 [128, 125, 119, 111, 95, 63]), 0x4007f8fa1dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e),
((.low 127 [128, 125, 123, 119, 95, 63]), 0x4007f8fa1ec3b85f07e),
((.up 128 [127, 126, 124]), 0x2023fc7e8f9),
((.up 128 [127, 126, 120]), 0x2023fc7e8f1),
((.up 128 [127, 126, 96]), 0x2023fc7e8c1),
((.up 128 [127, 124, 120]), 0x2023fc7c8f1),
((.up 128 [127, 124, 96]), 0x2023fc7c8c1),
((.up 128 [127, 124, 64]), 0x4047f8f9),
((.up 128 [127, 120, 96]), 0x2023fc788c1),
((.up 128 [127, 120, 64]), 0x4047f8f1),
((.up 128 [127, 96, 64]), 0x4047f8c1),
((.up 128 [126, 124, 120]), 0x2023f47c8f1),
((.up 128 [126, 124, 96]), 0x2023f47c8c1),
((.up 128 [126, 124, 64]), 0x4047e8f9),
((.up 128 [126, 120, 96]), 0x2023f4788c1),
((.up 128 [126, 120, 64]), 0x4047e8f1),
((.up 128 [124, 120, 96]), 0x2023e4788c1),
((.up 128 [124, 120, 64]), 0x4047c8f1),
((.up 128 [124, 96, 64]), 0x4047c8c1),
((.up 128 [120, 96, 64]), 0x404788c1),
((.extra 38 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 51 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 57 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f03dc7b0f41e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.dbl 9 1), 0xca894),
((.dbl 10 0), 0xcb816),
((.dbl 10 1), 0xcb896),
((.dbl 11 0), 0xcc818),
((.dbl 11 1), 0xcc898),
((.dbl 17 1), 0xd28a4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.dbl 18 1), 0xd38a6),
((.dbl 19 0), 0xd4828),
((.dbl 19 1), 0xd48a8),
((.dbl 20 1), 0xd58aa),
((.dbl 21 1), 0xd68ac),
((.dbl 22 1), 0xd78ae),
((.dbl 24 1), 0xd98b2),
((.dbl 25 1), 0xda8b4),
((.dbl 26 0), 0xdb836),
((.dbl 26 1), 0xdb8b6),
((.dbl 27 0), 0xdc838),
((.dbl 27 1), 0xdc8b8),
((.dbl 29 0), 0xde83c),
((.dbl 29 1), 0xde8bc),
((.dbl 30 0), 0xdf83e),
((.dbl 30 1), 0xdf8be),
((.dbl 31 0), 0xe0840),
((.dbl 33 1), 0xe28c4),
((.dbl 34 1), 0xe38c6),
((.dbl 35 1), 0xe48c8),
((.dbl 36 1), 0xe58ca),
((.dbl 37 1), 0xe68cc),
((.dbl 38 1), 0xe78ce),
((.dbl 40 1), 0xe98d2),
((.dbl 41 0), 0xea854),
((.dbl 41 1), 0xea8d4),
((.dbl 42 0), 0xeb856),
((.dbl 42 1), 0xeb8d6),
((.dbl 43 0), 0xec858),
((.dbl 45 0), 0xee85c),
((.dbl 45 1), 0xee8dc),
((.dbl 46 0), 0xef85e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.dbl 46 1), 0xef8de),
((.dbl 47 1), 0x1e1),
((.dbl 51 0), 0xf4868),
((.dbl 51 1), 0xf48e8),
((.dbl 53 0), 0xf686c),
((.dbl 53 1), 0xf68ec),
((.dbl 54 0), 0xf786e),
((.dbl 54 1), 0xf78ee),
((.dbl 55 0), 0xf8870),
((.dbl 57 0), 0xfa874),
((.dbl 58 0), 0xfb876),
((.dbl 58 1), 0xfb8f6),
((.dbl 59 0), 0xfc878),
((.dbl 59 1), 0xfc8f8),
((.dbl 60 1), 0xfd8fa),
((.dbl 61 0), 0xfe87c),
((.dbl 62 0), 0xff87e),
((.dbl 62 1), 0xff8fe),
((.dbl 63 1), 0x100900),
((.nth 9 19 42), 0x6b8a912a15c14815),
((.nth 11 19 26), 0x5b8a91320dc14819),
((.nth 11 19 31), 0x608a913210414819),
((.nth 11 19 41), 0x6a8a913215414819),
((.nth 11 19 42), 0x6b8a913215c14819),
((.nth 11 19 55), 0x788a91321c414819),
((.nth 11 19 57), 0x7a8a91321d414819),
((.nth 11 19 58), 0x7b8a91321dc14819),
((.nth 11 19 59), 0x7c8a91321e414819),
((.nth 11 19 62), 0x7f8a91321fc14819),
((.nth 11 22 31), 0x608af13210417819),
((.nth 11 22 55), 0x788af1321c417819),
((.nth 11 24 31), 0x608b313210419819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows32 : List C6Projection.Row := [((.nth 11 26 31), 0x608b71321041b819),
((.nth 11 26 59), 0x7c8b71321e41b819),
((.nth 11 31 35), 0x648c113212420819),
((.nth 11 31 38), 0x678c113213c20819),
((.nth 11 31 42), 0x6b8c113215c20819),
((.nth 11 31 46), 0x6f8c113217c20819),
((.nth 11 31 55), 0x788c11321c420819),
((.nth 11 31 59), 0x7c8c11321e420819),
((.nth 11 31 62), 0x7f8c11321fc20819),
((.nth 11 35 59), 0x7c8c91321e424819),
((.nth 11 35 62), 0x7f8c91321fc24819),
((.nth 11 38 42), 0x6b8cf13215c27819),
((.nth 11 41 42), 0x6b8d513215c2a819),
((.nth 11 42 51), 0x748d71321a42b819),
((.nth 11 42 59), 0x7c8d71321e42b819),
((.nth 17 19 59), 0x7c8a914a1e414825),
((.nth 19 26 35), 0x648b71521241b829),
((.nth 19 31 35), 0x648c115212420829),
((.nth 19 31 59), 0x7c8c11521e420829),
((.nth 19 41 42), 0x6b8d515215c2a829),
((.nth 19 41 59), 0x7c8d51521e42a829),
((.nth 24 35 37), 0x668c916613424833),
((.nth 31 55 59), 0x7c8f11821e438841),
((.nth 35 37 46), 0x6f8cd19217c26849),
((.nth 35 42 59), 0x7c8d71921e42b849),
((.nth 41 42 59), 0x7c8d71aa1e42b855),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b),
((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93),
((.pair 11 0 32 1), 0x4c018),
((.pair 16 0 32 1), 0x23)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows32OK : C6Projection.checkRows cut rows32 = true := by decide +kernel
private def rows33 : List C6Projection.Row := [((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 19 0 35 0), 0x1902a024028),
((.pair 19 0 59 0), 0x1f02a03c028),
((.pair 21 0 25 0), 0x1682b01a02c),
((.pair 21 0 32 1), 0x5602c),
((.pair 21 0 37 0), 0x1982b02602c),
((.pair 21 0 55 0), 0x1e02b03802c),
((.pair 22 0 25 0), 0x1682b81a02e),
((.pair 22 0 32 1), 0x5702e),
((.pair 22 0 41 0), 0x1a82b82a02e),
((.pair 25 0 32 1), 0x5a034),
((.pair 25 0 35 0), 0x1902d024034),
((.pair 25 0 38 0), 0x19c2d027034),
((.pair 25 0 41 0), 0x1a82d02a034),
((.pair 25 0 47 0), 0x2d030034),
((.pair 25 0 55 0), 0x1e02d038034),
((.pair 26 0 32 1), 0x5b036),
((.pair 31 0 32 1), 0x60040),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 41 0), 0x6a054),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 47 0), 0x60),
((.pair 32 1 55 0), 0x78070),
((.pair 32 1 59 0), 0x7c078),
((.pair 32 1 61 0), 0x7e07c),
((.pair 32 1 62 0), 0x7f07e),
((.pair 35 0 41 0), 0x1a83202a048),
((.pair 35 0 42 0), 0x1ac3202b048),
((.pair 35 0 59 0), 0x1f03203c048)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows33OK : C6Projection.checkRows cut rows33 = true := by decide +kernel
private def rows34 : List C6Projection.Row := [((.pair 37 0 41 0), 0x1a83302a04c),
((.pair 37 0 55 0), 0x1e03303804c),
((.pair 37 0 61 0), 0x1f83303e04c),
((.pair 41 0 55 0), 0x1e035038054),
((.pair 47 0 55 0), 0x3c038060),
((.hole 1), 0x81042004),
((.firstc true 0 1), 0x295205),
((.hole 2), 0x81843006),
((.stayc true 1 1), 0x29f52b),
((.firstc true 1 2), 0x29f207),
((.incc true 1 2 2), 0x150295a07),
((.hole 4), 0x8284500a),
((.incc true 2 2 4), 0x15529fa0b),
((.incc true 2 3 4), 0x155aa0a0b),
((.stayc true 3 2), 0x2b4555),
((.stayc true 3 3), 0x2b5557),
((.hole 8), 0x84849012),
((.incc true 4 3 8), 0x15fab4a13),
((.incc true 4 4 8), 0x1602b5a13),
((.stayc true 5 3), 0x2c957f),
((.stayc true 5 4), 0x2ca581),
((.hole 13), 0x8704e01c),
((.stayc true 6 3), 0x2d3593),
((.stayc true 6 4), 0x2d4595),
((.incc true 6 4 13), 0x16a2c9a1d),
((.incc true 6 5 13), 0x16aacaa1d),
((.hole 14), 0x8784f01e),
((.stayc true 7 4), 0x2de5a9),
((.incc true 7 4 14), 0x16f2d3a1f),
((.stayc true 7 5), 0x2df5ab),
((.incc true 7 5 14), 0x16fad4a1f),
((.incc true 7 6 14), 0x1702d5a1f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows34OK : C6Projection.checkRows cut rows34 = true := by decide +kernel
private def rows35 : List C6Projection.Row := [((.hole 16), 0x88851022),
((.incc true 8 5 16), 0x174adea23),
((.incc true 8 6 16), 0x1752dfa23),
((.incc true 8 7 16), 0x175ae0a23),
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
((.stayc true 13 7), 0x31d627),
((.hole 28), 0x8e85d03a),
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
((.stayc true 18 7), 0x34f68b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows35OK : C6Projection.checkRows cut rows35 = true := by decide +kernel
private def rows36 : List C6Projection.Row := [((.stayc true 19 6), 0x35869d),
((.stayc true 19 7), 0x35969f),
((.stayc true 20 6), 0x3626b1),
((.stayc true 20 7), 0x3636b3),
((.stayc true 21 6), 0x36c6c5),
((.stayc true 21 7), 0x36d6c7),
((.hole 44), 0x9686d05a),
((.stayc true 22 6), 0x3766d9),
((.stayc true 22 7), 0x3776db),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 6), 0x3806ed),
((.stayc true 23 7), 0x3816ef),
((.hole 49), 0x99072064),
((.stayc true 24 7), 0x38b703),
((.incc true 24 7 49), 0x1c5b80a65),
((.incc true 24 8 49), 0x1c6381a65),
((.hole 50), 0x99873066),
((.stayc true 25 8), 0x396719),
((.incc true 25 8 50), 0x1cb38ba67),
((.incc true 25 9 50), 0x1cbb8ca67),
((.hole 52), 0x9a87506a),
((.stayc true 26 9), 0x3a172f),
((.incc true 26 9 52), 0x1d0b96a6b),
((.incc true 26 10 52), 0x1d1397a6b),
((.stayc true 27 9), 0x3ab743),
((.stayc true 27 10), 0x3ac745),
((.hole 56), 0x9c879072),
((.stayc true 28 10), 0x3b6759),
((.incc true 28 10 56), 0x1db3aba73),
((.stayc true 29 10), 0x3c076d),
((.stayc true 30 10), 0x3ca781),
((.stayc true 31 10), 0x3d4795)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows36OK : C6Projection.checkRows cut rows36 = true := by decide +kernel
private def rows37 : List C6Projection.Row := [((.capc true), 0x7a9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows37OK : C6Projection.checkRows cut rows37 = true := by decide +kernel
private def rows : List C6Projection.Row := (((((rows0 ++ rows1) ++ (rows2 ++ rows3)) ++ ((rows4 ++ rows5) ++ (rows6 ++ (rows7 ++ rows8)))) ++ (((rows9 ++ rows10) ++ (rows11 ++ (rows12 ++ rows13))) ++ ((rows14 ++ rows15) ++ (rows16 ++ (rows17 ++ rows18))))) ++ ((((rows19 ++ rows20) ++ (rows21 ++ rows22)) ++ ((rows23 ++ rows24) ++ (rows25 ++ (rows26 ++ rows27)))) ++ (((rows28 ++ rows29) ++ (rows30 ++ (rows31 ++ rows32))) ++ ((rows33 ++ rows34) ++ (rows35 ++ (rows36 ++ rows37))))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((((rows0 ++ rows1) ++ (rows2 ++ rows3)) ++ ((rows4 ++ rows5) ++ (rows6 ++ (rows7 ++ rows8)))) ++ (((rows9 ++ rows10) ++ (rows11 ++ (rows12 ++ rows13))) ++ ((rows14 ++ rows15) ++ (rows16 ++ (rows17 ++ rows18))))) ((((rows19 ++ rows20) ++ (rows21 ++ rows22)) ++ ((rows23 ++ rows24) ++ (rows25 ++ (rows26 ++ rows27)))) ++ (((rows28 ++ rows29) ++ (rows30 ++ (rows31 ++ rows32))) ++ ((rows33 ++ rows34) ++ (rows35 ++ (rows36 ++ rows37))))) (C6Projection.checkJoin cut (((rows0 ++ rows1) ++ (rows2 ++ rows3)) ++ ((rows4 ++ rows5) ++ (rows6 ++ (rows7 ++ rows8)))) (((rows9 ++ rows10) ++ (rows11 ++ (rows12 ++ rows13))) ++ ((rows14 ++ rows15) ++ (rows16 ++ (rows17 ++ rows18)))) (C6Projection.checkJoin cut ((rows0 ++ rows1) ++ (rows2 ++ rows3)) ((rows4 ++ rows5) ++ (rows6 ++ (rows7 ++ rows8))) (C6Projection.checkJoin cut (rows0 ++ rows1) (rows2 ++ rows3) (C6Projection.checkJoin cut rows0 rows1 rows0OK rows1OK) (C6Projection.checkJoin cut rows2 rows3 rows2OK rows3OK)) (C6Projection.checkJoin cut (rows4 ++ rows5) (rows6 ++ (rows7 ++ rows8)) (C6Projection.checkJoin cut rows4 rows5 rows4OK rows5OK) (C6Projection.checkJoin cut rows6 (rows7 ++ rows8) rows6OK (C6Projection.checkJoin cut rows7 rows8 rows7OK rows8OK)))) (C6Projection.checkJoin cut ((rows9 ++ rows10) ++ (rows11 ++ (rows12 ++ rows13))) ((rows14 ++ rows15) ++ (rows16 ++ (rows17 ++ rows18))) (C6Projection.checkJoin cut (rows9 ++ rows10) (rows11 ++ (rows12 ++ rows13)) (C6Projection.checkJoin cut rows9 rows10 rows9OK rows10OK) (C6Projection.checkJoin cut rows11 (rows12 ++ rows13) rows11OK (C6Projection.checkJoin cut rows12 rows13 rows12OK rows13OK))) (C6Projection.checkJoin cut (rows14 ++ rows15) (rows16 ++ (rows17 ++ rows18)) (C6Projection.checkJoin cut rows14 rows15 rows14OK rows15OK) (C6Projection.checkJoin cut rows16 (rows17 ++ rows18) rows16OK (C6Projection.checkJoin cut rows17 rows18 rows17OK rows18OK))))) (C6Projection.checkJoin cut (((rows19 ++ rows20) ++ (rows21 ++ rows22)) ++ ((rows23 ++ rows24) ++ (rows25 ++ (rows26 ++ rows27)))) (((rows28 ++ rows29) ++ (rows30 ++ (rows31 ++ rows32))) ++ ((rows33 ++ rows34) ++ (rows35 ++ (rows36 ++ rows37)))) (C6Projection.checkJoin cut ((rows19 ++ rows20) ++ (rows21 ++ rows22)) ((rows23 ++ rows24) ++ (rows25 ++ (rows26 ++ rows27))) (C6Projection.checkJoin cut (rows19 ++ rows20) (rows21 ++ rows22) (C6Projection.checkJoin cut rows19 rows20 rows19OK rows20OK) (C6Projection.checkJoin cut rows21 rows22 rows21OK rows22OK)) (C6Projection.checkJoin cut (rows23 ++ rows24) (rows25 ++ (rows26 ++ rows27)) (C6Projection.checkJoin cut rows23 rows24 rows23OK rows24OK) (C6Projection.checkJoin cut rows25 (rows26 ++ rows27) rows25OK (C6Projection.checkJoin cut rows26 rows27 rows26OK rows27OK)))) (C6Projection.checkJoin cut ((rows28 ++ rows29) ++ (rows30 ++ (rows31 ++ rows32))) ((rows33 ++ rows34) ++ (rows35 ++ (rows36 ++ rows37))) (C6Projection.checkJoin cut (rows28 ++ rows29) (rows30 ++ (rows31 ++ rows32)) (C6Projection.checkJoin cut rows28 rows29 rows28OK rows29OK) (C6Projection.checkJoin cut rows30 (rows31 ++ rows32) rows30OK (C6Projection.checkJoin cut rows31 rows32 rows31OK rows32OK))) (C6Projection.checkJoin cut (rows33 ++ rows34) (rows35 ++ (rows36 ++ rows37)) (C6Projection.checkJoin cut rows33 rows34 rows33OK rows34OK) (C6Projection.checkJoin cut rows35 (rows36 ++ rows37) rows35OK (C6Projection.checkJoin cut rows36 rows37 rows36OK rows37OK))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H2_R1.H2 := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h64 h97 h112
  have m64 : Higher.Six.model (C6Projection.ofZ z) d' w' 64 = true := (C6Projection.modelSeenZ z d' w' 64 (by decide)).mpr h64
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  have m112 : Higher.Six.model (C6Projection.ofZ z) d' w' 112 = false := Bool.eq_false_iff.mpr (fun e => h112 ((C6Projection.modelSeenZ z d' w' 112 (by decide)).mp e))
  apply Case0.close hs hc sub
  intro k hk
  change (0x100000008000000000000000200000000000000000000000000000000 : Nat).testBit k = true at hk
  rw [show (0x100000008000000000000000200000000000000000000000000000000 : Nat) = (2^129) ||| ((2^195) ||| ((2^224))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl <;> simp [m64,m97,m112]
