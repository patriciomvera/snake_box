import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H2_R1_H1_R1_H1_R1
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
  | 0, xs => .tip (Replay.readBits 16 (xs.headD 0))
  | _+1, [] => .tip 0
  | _+1, [a] => .tip (Replay.readBits 16 a)
  | d+1, a::b::t => .fork (mkStore d (evens (a::b::t))) (mkStore d (evens (b::t)))
end C6Projection
namespace C6R7LiteralCase0
def rootWords : List Nat := [0x2,0x82,0x1a,0x9a,0x62,0xe2,0x10,0x90,0x10601c02803,0x2041081101201401802003,0x10a20c02803,0x2a02402803,0x2a03402803,0x8a05402803,0x2082102202402803004005,0x8e05c03803,0x8e09c03803,0x20c2182302602c03804007,0x5204404807,0x9204404807,0x5204404805,0x9204404805,0x5206408809,0x9206408809,0x920a408809,0x12222408809,0x9606c05803,0x5a04406805,0x9a04406805,0x5a0740880d,0x9a0740880d,0x9a0b40880d,0x1222340880d,0x5e04407807,0x9e04407807,0x5e07c0880f,0x9e07c0880f,0x9e0bc0880f,0x12223c0880f,0x1220440780d,0x12204407809,0x1220840880f,0x1220c40880f,0x1221440880f,0x12204406809,0x1220840880d,0x1220c40880d,0x1221440880d,0x12208408809,0x1220c408809,0x12214408809,0x1220c410811,0x12214410811,0x12214418811,0x2201401802002203806008,0x14224410811,0x16224418811,0x1a224428811,0x6606c09803,0x740c815,0x640a805,0xd40c815,0xd40e815,0xd40a805,0x2540a805,0x2541a815,0x2282501a01c03005409004,0x2540c815,0x8a903,0x6e07c0c817,0xae07c0c817,0xae0640b807,0xae0dc0c817,0xae0dc0b807,0x12e15c1b817,0x22c2582b03603c05c09006,0x22c2581b01e03005c09006,0x25c0c817,0x8b903,0x640b815,0xe40c817,0xe40c815,0xe410819,0x2301601c0200320580a008,0x2e41c819,0x3642c819,0x13607c0e81b,0x1360ec0e81b,0x1360ec0f81b,0x2341681d01e03806c0900a,0x13a26c0e81b,0x13e26c0f81b,0x17626c1d81b,0x1b626c2d81b,0x8d903,0x8d915,0x2382702e03c0400740a00c,0x23c2782f03e04007c0b00e,0x8f911,0x820840f811,0xc20840f811,0x420740c811,0xc20840e811,0x820840c811,0xc20840c811,0xc210410811,0xc60cc11803,0x6a0b414825,0x5a0a412805,0xca0b414825,0x14a0b414825,0x6a0a412805,0xca0d414825,0x14a0d414825,0x6a0b412805,0xca0d416825,0x14a0d416825,0x2482903203405009411004,0x2482903202c05009411004,0x720d414825,0x15229414825,0x92903,0x6e0bc14827,0x5e0a413807,0x14e0bc14827,0x6e0a413807,0xce0dc14827,0x14e0dc14827,0x6e0bc13807,0xce0dc17827,0x14e0dc17827,0x24c2983303605c09c11006,0x24c2983303605009c11006,0x720dc14827,0x93903,0x2502a0340380600a412008,0x2502a0340380600a413008,0x2502a03403005209812008,0x2502a0340380600a413024,0x2501a01c03005209812008,0xf21a41c829,0x94911,0x94919,0x760bc1682b,0xd60bc1682b,0x2542a83503a0580ac1100a,0x9591b,0x5a0ac1280d,0xda0b415825,0x2582b03603c0600b41200c,0x2582b03603c0600b41500c,0x2582b01e03005a0a81200c,0xfa1b41e82d,0x96929,0x620bc15827,0x25c2b83703e0600bc1300e,0x25c2b83703e0600bc1500e,0x25c2b83703005e0a81300e,0x25c2b83703e0600bc15026,0x25c2b81f03005e0a81300e,0xfe1bc1f82f,0x97919,0x97929,0x9792d,0x620bc16811,0x620bc14811,0x820c417811,0xe20c417811,0x620b414811,0x820c416811,0xe20c416811,0x820c414811,0xe20c414811,0xe210418811,0xe60dc1a833,0x1660ec1b833,0x2642c83903a06c0cc11012,0x2642c83903a0680cc11012,0x720dc1a833,0x99903,0xea0f41a833,0x16a0d419825,0x16a0f41a825,0x2682d03a03c0700d412014,0x2682d03a03c06a0c812014,0x2682d03a03806a0c812014,0x2682d03a03c0700d419014,0x2682d03a03c0700d419024,0x9a919,0x9a929,0x16e0fc1c837,0x7e0dc19817,0xee0dc19827,0xee0dc19817,0x26c2d83b03e06e0c813016,0x26c2d83b03e0700dc13016,0x26c2d83b03e0700dc19016,0x26c2d83b03e0700dc19026,0xf21dc1c837,0x9b919,0x9b929,0x9b92f,0x820e41b835,0x720dc1a829,0x720dc1a819,0xf20e41b835,0x1720e41b835,0x820e41b829,0x820e41b819,0xf21041c837,0x720dc14819,0xf20e41b829,0x1720e41b829,0xf20e41b819,0x1720e41b819,0x1721e41c837,0x820e41a829,0x820e41a819,0xf21041c835,0x720d414819,0xf20e41a829,0xf20e41a819,0x820e414819,0xf21041c829,0xf21041c819,0x1721e420839,0xf20e414819,0x2e420839,0xf60f41d81b,0xf60ec1981b,0xf60ec1581b,0xfa1041e83b,0xfa0f41d835,0x820f41a82d,0xfa1041e835,0xfa1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0x17a0f41a82d,0xfa0f41a81d,0x17a1f41e835,0xfa0f41681d,0x17a1f41e82d,0x2782f03e04007a0e81a01c,0x2f42083d,0x9e91b,0x820fc1d82f,0x820fc1b82f,0xfe1041f837,0x17e1041f837,0x820fc1781f,0xfe1041f82f,0xfe1041f81f,0x7e0ec1b82f,0xfe0fc1d837,0xfe0fc1d82f,0xfe0fc1b82f,0xfe0fc1b81f,0x17e1fc1f837,0x17e1fc1f82f,0x2fc2083f,0x1041f83d,0x1041f839,0x1041f821,0x1041e839,0x1041e831,0x1041e821,0x1041c821,0x5002083e0780e018020,0xa0929,0x13424845,0xca13424845,0x19424845,0x12422805,0x19426845,0x13422805,0x16424845,0xae13c24847,0xce13c24847,0x9e12423807,0xce15c24847,0xae12423807,0xce12423807,0xae13c23807,0x28c3183305609c11c21006,0x28c3183304e09011c21006,0xa3903,0xd212423845,0xd216424847,0xb212423809,0xd212423809,0x1921a424847,0xd216424845,0xd212422809,0x1921a424845,0xd216428849,0x290320340580a012422008,0x290320340580a012423008,0x2903203405009211822008,0x2903202c05009211822008,0x290320340580a012423044,0x2901a02c05009211822008,0xa4905,0xa4907,0xa4911,0xa4919,0xa491f,0xa4929,0xa492d,0xa492f,0xa4937,0xa4941,0xb613c2684b,0xd613c2684b,0x2943283505a09c12c2100a,0x2943283505a09812c2100a,0xa5903,0xa5915,0xba13425845,0x9a12c2280d,0xda1742684b,0xda17426845,0x2983303605c0a01342200c,0x2983303605c0a01342500c,0x2983303605009a1282200c,0x2983302e05009a1282200c,0x2983303605c0a013425044,0x2981b02e05009a1282200c,0xa6911,0xa691f,0xa6929,0xa692f,0xa6949,0xbe13c25847,0xde13c25847,0x9e12c2380f,0xde17c2784b,0xbe13c2580f,0xde13c2580f,0xde17c27847,0xbe13c2380f,0xde13c2380f,0x29c3383705e0a013c2300e,0x29c3383705009e1282300e,0x29c3382f05009e1282300e,0x29c3383705e0a013c25046,0xfe1bc2f84f,0xa7911,0xa792d,0xa792f,0xa7935,0xa7949,0xa213c24811,0xc214427811,0xe214427811,0xa213424811,0xc214426811,0xe214426811,0xc214424811,0xe214424811,0xe218428811,0x16c2b853,0x1cc2b853,0x2a43483905a0ac14c21012,0xa9903,0xa9915,0x1742c853,0x1d42e853,0x17429815,0x1d429845,0x14c22815,0x35429845,0x1d429815,0x35429815,0x1d42c845,0x3543a859,0x1d42e845,0x17422815,0x1d422815,0x5506a0740b816022014,0x5506a0740b814822014,0x5506a0740b014822014,0x5506a0740b816029014,0x5506a05c0b014822014,0x5506a0740b816029044,0x5503a05c0b014822014,0x1842e859,0xaa929,0xaa949,0xaa94d,0xbe15c29847,0xee15c29847,0x1ae1dc2b853,0x1ae15c29817,0xee17c2b847,0xbe15c23817,0x1ae17c2b847,0x1ae15c23817,0x2ac3583b05e0b015c23016,0x2ac3583b0580ae14823016,0x2ac3583b05e0b015c29016,0x2ac3582f0580ae14823016,0x2ac3583b05e0b015c29046,0xf21dc2c857,0xfe1dc2f857,0xab937,0xab949,0x1842c857,0x1642b849,0x1e42c857,0x1642b819,0x3642c857,0xc21642b849,0xf21842c857,0xf21642b849,0xf21642b819,0x1842c849,0x1e430859,0x1842c819,0x36430859,0x1e42c849,0x16424819,0x3642c849,0x1e42c819,0x3643c859,0xf21842c849,0xc216424819,0xf21842c819,0xf617c2d81b,0xf616c2981b,0xf616c2581b,0x1842e85b,0x1742d84d,0x1f42e85b,0xfa1742d84d,0x1842e84d,0x1f43085d,0x1842e81d,0x3743085d,0xfa1842e84d,0x1f42e84d,0x1742681d,0x3742e84d,0x1f42e81d,0x3743e85d,0x1c23743085d,0xfe1842f85b,0xc217c2b84f,0xfe1842f857,0x1be1842f857,0xfe1842f84f,0x1be1842f84f,0xfe1842f81f,0x1be1fc3085f,0xbe16c2b84f,0xfe17c2d857,0xfe17c2b84f,0xfe17c2b81f,0x1be1fc2f857,0x1be1fc2f84f,0x1c237c3085f,0x1c21842f85d,0x1c21842e821,0x580700610b816028020,0x580700610bc16028020,0x580700610bc17028020,0x580700610bc1702c020,0x2c03803085e0b816028020,0x580700610bc1702c050,0x5803085e0b816028020,0xb0907,0xb0911,0xb0919,0xb091f,0xb0929,0xb092d,0xb092f,0xb0935,0xb0937,0xb0941,0xb0949,0xb094d,0xb094f,0xb0955,0xb0957,0x1c619c32863,0x1c61ac32863,0x1c61cc32863,0x1c61cc33863,0x2c41c8350660c818c21022,0xb1903,0xb1915,0xb191b,0xb1933,0xb194b,0xb1953,0xd219431845,0xda19431825,0x2c83903a06c0d019422024,0xb2929,0xb2961,0xee1a433863,0xee1bc33863,0xde19c31847,0xee19c31847,0xe21a433849,0xf21a433849,0xd219c24829,0xe21a432849,0xf21a432849,0xd219424829,0xf21c434849,0xf21c434829,0x1d21e438869,0xe21a424829,0x1d21c434849,0x1d21c434829,0xf21a424829,0x1d21e434849,0x1d21e434829,0x1d21a424829,0x1e23a438869,0x1f23a43c869,0xde1b435863,0xf61b435863,0xf61bc35863,0xde1ac3184b,0xde1ac3182b,0xf61ac3184b,0xf61ac3182b,0xd618c2582b,0x2d43a83d06e0d81ac2502a,0xfa1c43686b,0xe21b43584d,0xfa1b43584d,0xfa1b43582d,0xfa1c436865,0xe21b43284d,0xfa1c43684d,0xfa1c43682d,0x1da1f43886d,0xe21b42682d,0x1da1c43684d,0x1da1c43682d,0xfa1b43284d,0xfa1b43282d,0xfa1b42682d,0x1da1f43684d,0x1da1f43682d,0x1da1b42682d,0x2d83b03e06d0d41902602c,0x1e23b43886d,0xb6903,0xfe1c437867,0xe21bc3384f,0xfe1c43784f,0xfe1c43782f,0x1de1fc3886f,0xe21bc2782f,0x1de1c43784f,0x1de1c43782f,0xfe1bc3584f,0xfe1bc3582f,0xfe1bc3384f,0xfe1bc3382f,0xde19c2782f,0xfe1bc2782f,0x1de1fc3784f,0x1de1fc3782f,0x1de1bc2782f,0x2dc3b83f06f0d41982702e,0x2dc3b83806f0d41982702e,0x2dc3b83f0700de1a83304e,0x1e23bc3886f,0xb7903,0xb7963,0xe21bc36869,0xe21bc34831,0x1e21c436869,0x5c0780710d81a028030,0x5c0780710dc1a028030,0x5c0780710dc1b028030,0x2e03c03886e0d81a028030,0x5c0780710dc1b034050,0x5c03886e0d81a028030,0xb8905,0xb8911,0xb8929,0xb892d,0xb892f,0xb8935,0xb8937,0xb8941,0xb8949,0xb894d,0xb894f,0xb8955,0xb8957,0xb8961,0xb8965,0xf61dc39863,0xee1cc31853,0xf61cc31833,0x1e43a873,0xf21d439835,0x1f43a873,0x1f43c875,0xfa1e43a835,0x1e43a865,0x1e43a835,0x3d43c875,0x1f43a865,0xfa1d432835,0x1f43a835,0x3d43e875,0x3d43a835,0xfe1e43b873,0xf21dc39857,0xf21dc39837,0xfe1e43b867,0xfe1e43b857,0xfe1e43b837,0x1ee1fc3c877,0xf21dc33857,0xf21dc2b837,0x1ee1e43b857,0x1ee1e43b837,0xfe1dc39857,0xfe1dc39837,0xee1cc2b837,0xfe1dc33857,0xfe1dc33837,0xfe1dc2b837,0x1ee1fc3b857,0x1ee1fc3b837,0x1ee1dc2b837,0xf21dc3a869,0x1f21e43b869,0x1f21e43a869,0x1f21e434839,0x5e07c0790e81a02c038,0x5e07c0790ec1a02c038,0x2f03e03c8760e81a02c038,0x5e07c0790ec1d02c038,0x5e07c0790ec1d034038,0x5e07c0790ec1d034058,0x5e03c8760e81a02c038,0xbc911,0xbc919,0xbc91d,0xbc929,0xbc92d,0xbc92f,0xbc935,0xbc937,0xbc941,0xbc949,0xbc94d,0xbc94f,0xbc955,0xbc957,0xbc961,0xbc971,0xfe1f43d873,0xfe1f43d86b,0xfe1f43d85b,0xfe1f43d83b,0x1f61fc3e87b,0x1f61f43d873,0x1f61f43d86b,0xfe1ec3585b,0x1f61fc3d86b,0x2f43e83e07b0e41a82d03a,0xbd963,0x1fa1f43d86d,0x5f07e07d0e81b02e03c,0x5f07e07d0f41b02e03c,0x5f07e07d0f41d02e03c,0x5f07e07d0f41d03603c,0x5f07e07d0f41d03605c,0xbe929,0xbe92d,0xbe92f,0xbe935,0xbe941,0xbe949,0xbe94d,0xbe94f,0xbe955,0xbe957,0xbe961,0xbe96b,0xbe971,0xbe979,0xfe1ec3b86f,0xfe1ec3b83f,0xfe1ec3785f,0x1fe1fc3d86f,0xfe1ec2f83f,0x1fe1fc3785f,0x5f87f07f0ec1b82f03e,0x5f87f07f0f41b82f03e,0x5f87f07f0f41d82f03e,0x5f87f07f0f41d83703e,0x5f87f07f0f41d83705e,0xbf91f,0xbf929,0xbf92f,0xbf937,0xbf941,0xbf949,0xbf94d,0xbf94f,0xbf955,0xbf961,0xbf971,0xbf979,0xbf97d,0x21441803,0x21c41803,0x14a23442883,0x14a25442883,0x12e23c43883,0x14e25c43883,0x2a448889,0x32448889,0x1922a448889,0x15a2744888d,0x19a2744888d,0x19a2b44888d,0x3305609c11a2284200c,0x15e27c4888f,0x19e27c4888f,0x19e2bc4888f,0x3385709e11e2284300e,0x12223c46811,0x12223c44811,0x16224447811,0x1a224447811,0x12223444811,0x14224446811,0x16224446811,0x1a224446811,0x14224444811,0x16224444811,0x1a224444811,0x1a228448811,0x1a22c448811,0x340580a012223846088,0x13625449883,0x13625c49883,0x2d44e895,0x3544e895,0x2744a815,0x3545a895,0x2d44a815,0x3505a09c12a24842014,0x3646a895,0x2dc4f897,0x35c4f897,0x35c5b897,0x2dc4b817,0x35c4b817,0x1ae2dc4f897,0x1ae2dc4b817,0x3585b09e12e24843016,0x2e45b897,0x3646b897,0x25c4a819,0x25c44819,0x3645c897,0x2e44b819,0x3644b819,0x3644a819,0x3645c889,0x2e444819,0x36444819,0x3645c819,0x6c0b814025044018,0x6c0b814025844018,0x6c0b81402584a018,0x6c0a012c25044018,0x5c0a012c25044018,0x6c0b81402584a088,0x13e2744d81b,0x1762744d81b,0x1b62744d81b,0x17627c4d81b,0x1b627c4d81b,0x3685d09e13826c4908a,0x13a26c4a88d,0x17a2744d895,0x1ba2744d895,0x17a2744d88d,0x1ba2744d88d,0x1ba2f44e89b,0x3705e0a013a2504601c,0x13e26c4b88f,0x17e27c4d897,0x1be27c4d897,0x17e27c4d88f,0x1be27c4d88f,0x1be2fc4f89b,0x3785f0a013e2584701e,0x2844f891,0x1c22844f891,0x2844e891,0x1c22844e891,0x50891,0x38450891,0x38450891,0x1c629451883,0x16a2b4548a5,0x15a2a452825,0x16a2a452825,0x16a2b452825,0x3905a0ac14a28842024,0x3905a0a814a28842024,0x17a2d4568a5,0x16e2bc548a7,0x15e2a453827,0x16e2a453827,0x16e2bc53827,0x3985b0ae14e28843026,0x3985b0a814e28843026,0x398570a814e28843026,0x15229c52889,0x1d22a4538a5,0x1d22a452829,0x1d22a444829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a0580a914c29044028,0x2e0580a914c29044028,0x3a05c0b015229852088,0x1f23a45c8a9,0x1762bc568ab,0x15e2b45582b,0x3a85d0ae1562884502a,0x3a85d0ac1562884502a,0x17a2b4558a5,0x1da2f4568ab,0x17a2b45288d,0x1da2f4568a5,0x17a2b45282d,0x1da2b45288d,0x3b05e0b015a2904602c,0x3b05e0ad1542904602c,0x3b05e0b015a2a84602c,0x3b0580ad1542904602c,0x3b05e0b015a2a85202c,0x2f0580ad1542904602c,0x1fa3b45e8ad,0x17e2bc558a7,0x1de2fc578ab,0x1de2bc5588f,0x17e2bc5388f,0x1de2fc578a7,0x17e2bc5382f,0x1de2bc5388f,0x1de2fc5788f,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x3b85f0b015e2a85302e,0x2f8580af1542984702e,0x2c457891,0x1e22c457891,0x1622b454891,0x2c456891,0x1e22c456891,0x2c454891,0x1e22c454891,0x3c458891,0x3c85d0b616628849032,0x3c85d0b416628849032,0x17a2d4598a5,0x17a2d459895,0x1ea2f45a8b3,0x16a2cc52895,0x17a2d452895,0x1ea2f45a8a5,0x1ea2f45a895,0x1ea2d452895,0x1ea2d452835,0x3d05e0b816a2904a034,0x3d05e0b816a2c84a034,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x2f45c8b5,0x17e2dc598a7,0x17e2dc59897,0x1ee2fc5b8b3,0x16e2cc53897,0x17e2dc53897,0x1ee2fc5b8a7,0x17e2dc53837,0x1ee2fc5b897,0x17e2dc4b837,0x1ee2fc5b837,0x1ee2dc53897,0x16e29c4b837,0x3d85f0b816e2984b036,0x3d85c0b71642984b036,0x3d85f0b816e2c84b036,0x3d85f0b816e2c853036,0x2f85c0b71642984b036,0x2fc5c8b7,0x2e45b8b5,0x2e45b8a9,0x5c8b7,0x3e45c8b7,0x2e45b839,0x2e45b8a9,0x1f22e45b8a9,0x2e45b839,0x2e45a8a9,0x5c8b5,0x3e45c8b5,0x2e45a839,0x2e45a8a9,0x1f22e45a8a9,0x5c8a9,0x3e45c8a9,0x7c8b9,0x5c839,0x17e2f45d89b,0x17a2ec5989b,0x17a2ec5589b,0x1f62f45d89b,0x17e2ec5589b,0x1f62fc5d89b,0x1f62ec5589b,0x2f45d8b5,0x2f45d8ad,0x3f45e8bb,0x2f45a8ad,0x2f45a89d,0x3f45e8b5,0x2f45a83d,0x2f45689d,0x3f45e8ad,0x2f45683d,0x3f45e89d,0x2f44e83d,0x3f45e83d,0x1fa2f45a8ad,0x4047e8bd,0x2fc5d8b7,0x2fc5d8af,0x3fc5f8bb,0x2fc5b8af,0x2fc5b89f,0x3fc5f8b7,0x2fc5b83f,0x2fc5789f,0x3fc5f8af,0x2fc5783f,0x3fc5f89f,0x3fc5f83f,0x1fe2fc5b8af,0x3f85f8ba16c2b84f03e,0x4047f8bf,0x4045f8bd,0x2fc5e841,0x2fc58841,0x2fc50841,0x4045f841,0x4045e8b9,0x2f45c841,0x2f458841,0x4045e841,0x2e458841,0x40458841,0x800bc1702c050040,0x800be1702c050040,0x800be1782c050040,0x800be1782e050040,0x800be1782e058040,0x5f0bc1702c050040,0x800be1782e0580a0,0x38c62883,0x38c63883,0x38c65883,0x38c69883,0x38c41843,0x1ae33c648c7,0x1d2364688c9,0x1b234464849,0x1d234464849,0x1d236464849,0x1b232444849,0x1d232444849,0x3a06c0c918c31044048,0x3a0680c918c31044048,0x360680c918c31044048,0x3a06c0d019231862048,0x3a06c0d019231862088,0x1f23a46c8c9,0x1b633c668cb,0x1da3746688d,0x1da3746684d,0x3b06e0d019a3104604c,0x3b06e0cd1943104604c,0x3b0680cd1943104604c,0x370680cd1943104604c,0x3b06e0d019a3286204c,0x3b06e0d019a3286208c,0x1fa3b46e8cd,0x1de37c6788f,0x3b86f0cf1943184704e,0x3b86f0d019e3184704e,0x3b8680cf1943184704e,0x378680cf1943184704e,0x3b86f0d019e3286304e,0x1fe3bc6f8cf,0x1a233c66891,0x1a233c64891,0x1c234467891,0x1e234467891,0x1a233464891,0x1c234466891,0x1e234466891,0x1c234464891,0x1e234464891,0x1e238468891,0x3746c8d5,0x3d46c8d5,0x3646a895,0x3d46e8d5,0x3746a895,0x3d46a895,0x1be3646b857,0x1ee3646b857,0x1ee37c6b897,0x1be35c4b857,0x1ee35c4b857,0x3d86f0d71a43184b056,0x3d86c0d71a43184b056,0x3786c0d71a43184b056,0x3d86f0d81ae34863056,0x1f23dc6c8d7,0x1fe3dc6f8d7,0x1c23646b8d5,0x3646b8d5,0x1c23646b8c9,0x1f23846c8d7,0x3846c8d7,0x1f23646b8c9,0x3646b8c9,0x3e46c8d7,0x1f23846c8d5,0x3846c8d5,0x1f23646a8c9,0x3646a8c9,0x3e46c8d5,0x1f23846c8c9,0x3846c8c9,0x1c236464859,0x3e4708d9,0x1f23846c859,0x3846c859,0x3e46c8c9,0x1f236464859,0x36464859,0x3e46c859,0x3e0700d91ac35064058,0x1be3746d89b,0x1f63746d89b,0x1be36c6589b,0x1f637c6d89b,0x3e86f0dc1b63486505a,0x1c23746d8d5,0x1c23746d8cd,0x1fa3846e8db,0x1ba36c6a8cd,0x1fa3746d8cd,0x1c23746a8cd,0x1fa3846e8d5,0x1c23746a89d,0x1fa3846e8cd,0x1c23746689d,0x1c23746685d,0x1fa3846e89d,0x1fa3846e85d,0x1fa3746a8cd,0x1fa3746689d,0x3f0700dd1a83304e05c,0x3f06e8da1a83304e05c,0x3f0700dd1b43504e05c,0x3806e8da1a83304e05c,0x3f0700dd1b43506605c,0x1c237c6d8d7,0x1c237c6d8cf,0x1fe3846f8db,0x1c237c6b8cf,0x1fe3846f8d7,0x1c237c6b89f,0x1c237c6b85f,0x1fe3846f8cf,0x1c237c6789f,0x1c237c6785f,0x1fe3846f89f,0x1fe3846f85f,0x1be36c6b8cf,0x1fe37c6d8d7,0x1fe37c6d8cf,0x1fe37c6b8cf,0x1fe37c6b89f,0x1fe37c6b85f,0x1fe37c6789f,0x1fe37c6785f,0x3f86f8da1ac3384f05e,0x3f8700df1b43384f05e,0x3f8700df1b43584f05e,0x3806f8da1ac3384f05e,0x3f8700df1b43586705e,0x1c237c6e8d9,0x2023846f8dd,0x1c237c6e861,0x1c237c6c8d1,0x1c237c6c861,0x2023846f8d1,0x1c237c68861,0x2023846f861,0x1c23746c8d1,0x1c23746c861,0x1c237468861,0x2023846c861,0x400708dc1b034050060,0x400708de1b034050060,0x400708de1b834050060,0x400708de1b836050060,0x400708de1b836068060,0x400708de1b8360680a0,0x39471863,0x39c71863,0x3ac71863,0x3cc71863,0x1ea394718a5,0x1de39c718a7,0x1ee39c718a7,0x1f23c4748c9,0x1f23c4748a9,0x1f23c474869,0x1e23a4648a9,0x1e23a464869,0x1e23a454869,0x1f23a4648a9,0x1f23a464869,0x1f23a454869,0x3e0748e61c832054068,0x3c0748e61c832054068,0x3e0780e91cc39054068,0x3e0780e91cc39064068,0x2023e4788e9,0x1da3ac718ab,0x1fa3c4768cd,0x1fa3c4768ad,0x1fa3c47686d,0x1e23b4668ad,0x1e23b46686d,0x1e23b45686d,0x1fa3b4668ad,0x1fa3b46686d,0x1fa3b45686d,0x1da3345686d,0x3f0768ea1c83305606c,0x3c0768ea1c83305606c,0x3f0780ed1d43905606c,0x3f0780ed1d43906606c,0x2023f4788ed,0x1fe3c4778cf,0x1fe3c4778af,0x1fe3c47786f,0x1e23bc678af,0x1e23bc5786f,0x1fe3bc678af,0x1fe3bc6786f,0x1fe3bc5786f,0x1de33c5786f,0x3f8778ea1cc3385706e,0x3f8780ef1d43985706e,0x3f8780ef1d43986706e,0x2023fc788ef,0x1e23bc768e9,0x2023c4778e9,0x2023c477871,0x1e23bc68871,0x1e23b474871,0x2023c474871,0x1e23a468871,0x2023c468871,0x400788ec1d034058070,0x400788ee1d034058070,0x400788ee1d834058070,0x3c4770ec1d034058070,0x400788ee1d83a058070,0x400788ee1d83a068070,0x400788ee1d83a0680b0,0x1fa3e47a8d5,0x1fa3e47a8b5,0x1fa3e47a875,0x1f23d46a8b5,0x1f23d45a875,0x3f07a8f21c83505a074,0x3e07a8f21c83505a074,0x3f07c0f51e43906a074,0x1fe3e47b8f3,0x1fe3e47b8d7,0x1fe3e47b8b7,0x1fe3e47b877,0x1f23dc6b8b7,0x1f23dc6b877,0x1f23dc5b877,0x1fe3dc6b8b7,0x1fe3dc6b877,0x1ee35c5b877,0x3f87b8f21cc3585b076,0x3e07b8f21cc3585b076,0x3f87c0f71e43985b076,0x3f87c0f71e43986b076,0x1f23dc7a8e9,0x2023e47b8e9,0x2023e47b8d9,0x1f23dc748d9,0x1f23dc748b9,0x1f23dc74879,0x1f23dc6c879,0x1f23d4748d9,0x1f23d474879,0x1f23d46c879,0x2023e4748d9,0x2023e474879,0x2023e46c879,0x1f23a46c8b9,0x1f23a46c879,0x1f23a45c879,0x1f23645c879,0x4007c8f41d03605c078,0x4007c8f61d03605c078,0x3e47b0f41d03605c078,0x4007c8f61e83605c078,0x4007c8f61e83a05c078,0x4007c8f61e83a06c0b8,0x1fe3f47d8db,0x1fe3f47d8bb,0x1fa3ec6d87b,0x1fe3ec6d87b,0x3f87d8f21d43685d07a,0x3f07d8f21d43685d07a,0x3f87e0fb1e43a85d07a,0x1fa3ec768bd,0x1fa3ec6e8bd,0x1fa3d4768dd,0x1fa3d4768bd,0x1fa3d46e8bd,0x1fa3b46e8bd,0x1fa3b45e87d,0x1fa3745e87d,0x4007e8f41d83705e07c,0x4007e8fa1d83705e07c,0x4007e8fa1e83705e07c,0x4007e8fa1e83b05e07c,0x4007e8fa1e83b06e07c,0x2023fc7b87f,0x1fe3ec7b8bf,0x1fe3ec6f8bf,0x1fe3dc778df,0x1fe3dc778bf,0x1fe3dc7787f,0x1fe3dc6f8bf,0x1fe3dc6f87f,0x1fe3dc5f87f,0x1fe3bc6f8bf,0x1fe3bc6f87f,0x1fe37c5f87f,0x4007f8f61dc3785f07e,0x4007f8fa1dc3785f07e,0x4007f8fa1ec3785f07e,0x4007f8fa1ec3b85f07e,0x2023fc7e8f1,0x2023fc7e8e1,0x4047f8fd,0x2023fc7c8f1,0x2023fc7c8e1,0x4047f8f9,0x2023fc788e1,0x4047f8f1,0x4047f8e1,0x2023f47c8f1,0x2023f47c8e1,0x4047e8f9,0x2023f4788e1,0x4047e8f1,0x4047e8e1,0x2023e4788e1,0x4047c8f1,0x4047c8e1,0x404788e1,0x808fe1f83e0780e0,0x6b8a912a15c14815,0xc912a12420815,0xd712a15c20815,0xe112a18420815,0x708c912a18424815,0x708d712a1842b815,0xe112e18420817,0x14a10412819,0x14e10413819,0xb71520dc14819,0x15210414819,0xc915212414819,0x1aa2a414819,0xd715215c14819,0xf11521c414819,0xf51521d414819,0xf71521dc14819,0xf91521e414819,0xff1521fc14819,0x15610415819,0xc915612415819,0x15a10416819,0xb515e0d417819,0x15e10417819,0xf115e1c417819,0xf915e1e417819,0xff15e1fc17819,0x16610419819,0x16a1041a819,0x16e1041b819,0xe116e1841b819,0xef16e1bc1b819,0xf917a1e41e819,0xf117e1c41f819,0x19212420819,0x19a13420819,0x19e13c20819,0x35420819,0x1ae15c20819,0x1ba17420819,0x1be17c20819,0x1c218420819,0x1da1b420819,0x1de1bc20819,0x1e21c420819,0x1ea1d420819,0x1ee1dc20819,0x1f21e420819,0x1f61ec20819,0x1fa1f420819,0x1fe1fc20819,0xcd19213424819,0x1aa32424819,0xe119218424819,0xf11921c424819,0xf91921e424819,0xff1921fc24819,0x1aa33426819,0xfd19a1f426819,0xd719e15c27819,0x1ae3542b819,0x1c235430819,0x1e235438819,0x1fe3543f819,0xe11ae1842b819,0xf11ae1c42b819,0xf11be1c42f819,0xf91be1e42f819,0xe91c21a430819,0xf11c21c430819,0xf51c21d430819,0xf71c21dc30819,0xf91c21e430819,0xff1c21fc30819,0xf91da1e436819,0xf51e21d438819,0xf91e21e438819,0xff1e21fc38819,0xff1f21fc3c819,0x1aa29420825,0xf114a1c420825,0xf714a1dc20825,0xc915212420829,0xcd15213420829,0x1aa2a420829,0xd715215c20829,0xe115218420829,0xf11521c420829,0xf51521d420829,0xf71521dc20829,0xf91521e420829,0x6b8c915215c24829,0xd71aa2a42b829,0xe11aa2a430829,0xf91aa2a43c829,0x708d71521842b829,0x7c8d71521e42b829,0xcd1561342082b,0x668c916613424833,0xc916e12420837,0xf116e1c420837,0xe117a1842083d,0xf917a1e42083d,0x7c8e117a1e43083d,0xcd19213424841,0x1aa32424841,0xdd19217424841,0xe119218424841,0xf11921c424841,0xf91921e424841,0xe119a18426841,0xf119a1c426841,0xf919a1e426841,0xff19e1fc27841,0x1c235430841,0x1d235434841,0x1e235438841,0x1f23543c841,0x1fa3543e841,0xe11ae1842b841,0xf91ae1e42b841,0xf11ba1c42e841,0xf91ba1e42e841,0xe11be1842f841,0xf11be1c42f841,0xf91be1e42f841,0xe91c21a430841,0xed1c21b430841,0xef1c21bc30841,0xf11c21c430841,0xf71c21dc30841,0xf91c21e430841,0xfd1c21f430841,0xf91da1e436841,0xf91de1e437841,0xf51e21d438841,0xf71e21dc38841,0xf91e21e438841,0xfb1e21ec38841,0xfd1e21f438841,0xff1e21fc38841,0xfb1f21ec3c841,0xfd1f21f43c841,0xff1f21fc3c841,0xd519a32426849,0x6f8cd19217c26849,0x708cd19218426849,0x7b8cd1921dc26849,0x7c8cd1921e426849,0xe11aa32430849,0xf11aa32438849,0xf91aa3243c849,0x7c8d71921e42b849,0x788e11921c430849,0x7b8e11921dc30849,0x7f8e11921fc30849,0x7c8f11921e438849,0x788e119a1c43084d,0x7e8f119a1f43884d,0xe11ae35430857,0xf91ae3543c857,0xf11c235438861,0xf91c23543c861,0xf91e23543c871,0x7c8ed1c21e436861,0x7c8ef1c21e437861,0x7b8f11c21dc38861,0x7c8f11c21e438861,0x7f8f11c21fc38861,0xb,0x8b,0x13,0x93,0x23,0xa3,0x54028,0x1902a024028,0x1f02a03c028,0x1682b01a02c,0x5602c,0x1982b02602c,0x1e02b03802c,0x1682b81a02e,0x5702e,0x5a034,0x1902d024034,0x19c2d027034,0x1c02d030034,0x1e02d038034,0x5b036,0x64048,0x6604c,0x6704e,0x6b056,0x70060,0x78070,0x7c078,0x7e07c,0x7f07e,0x1f03203c048,0x19c3302704c,0x1e03303804c,0x1ac3382b04e,0x1c03383004e,0x82044008,0x155209,0x8304600c,0x15f2ab,0xb0155a0d,0x8384700e,0x1692bf,0x16a2c1,0xb515fa0f,0x8504a014,0x1732d3,0x1742d5,0xba169a15,0x8584b016,0x17d2e7,0x17e2e9,0xbf974a17,0x1872fb,0x1882fd,0x1892ff,0x88050020,0x192311,0xc9187a21,0xc9988a21,0xca189a21,0x19c325,0x19d327,0x19e329,0x89853026,0x1a6339,0x1a733b,0x1a833d,0xd419da27,0x1b034d,0x1b134f,0x1b2351,0x8c058030,0x1bb363,0xdd9b0a31,0xde9b2a31,0x8c859032,0x1c5377,0xe31bba33,0x1c737b,0x8e05c038,0x1d038d,0xe81c5a39,0x1d138f,0xe91c7a39,0x1da3a1,0x1db3a3,0x1dc3a5,0x1e43b5,0x1e53b7,0x1e63b9,0x91062044,0xf79e4a45,0xf81e5a45,0xf89e6a45,0x91863046,0x1f93df,0x1fa3e1,0xfd1efa47,0x1fb3e3,0x9286504a,0x1021f9a4b,0x2053f7,0x1029faa4b,0x94068050,0x20f40b,0x107a04a51,0x108205a51,0x94869052,0x21941f,0x21a421,0x10d20fa53,0x10da10a53,0x223433,0x224435,0x225437,0x9706e05c,0x22e449,0x117223a5d,0x22f44b,0x117a24a5d,0x23845d,0x23945f,0x242471,0x243473,0x24c485,0x24d487,0x256499,0x25749b,0x9b87706e,0x2604ad,0x2614af,0x130a56a6f,0x9d07a074,0x26b4c3,0x135a60a75,0x9d87b076,0x2754d7,0x13b26ba77,0x27f4eb,0x2804ed,0x140100,0x28a501,0x14527fa81,0x515,0x81042004,0x295205,0x81843006,0x29f52b,0x29f207,0x150295a07,0x8284500a,0x15529fa0b,0x155aa0a0b,0x2b4555,0x2b5557,0x84849012,0x15fab4a13,0x1602b5a13,0x2c957f,0x2ca581,0x8704e01c,0x2d3593,0x2d4595,0x16a2c9a1d,0x16aacaa1d,0x8784f01e,0x2dd5a7,0x2de5a9,0x16f2d3a1f,0x2df5ab,0x16fad4a1f,0x1702d5a1f,0x88851022,0x1742dda23,0x174adea23,0x1752dfa23,0x175ae0a23,0x2f25d1,0x2f35d3,0x2f45d5,0x2f55d7,0x2fc5e5,0x2fd5e7,0x2fe5e9,0x2ff5eb,0x3065f9,0x3075fb,0x3085fd,0x3095ff,0x31060d,0x31160f,0x312611,0x313613,0x31a621,0x31b623,0x31c625,0x31d627,0x8e85d03a,0x325637,0x192b1aa3b,0x326639,0x19331ba3b,0x32763b,0x193b1ca3b,0x32f64b,0x33064d,0x33164f,0x33965f,0x33a661,0x33b663,0x343673,0x344675,0x345677,0x34d687,0x34e689,0x34f68b,0x35769b,0x35869d,0x35969f,0x3616af,0x3626b1,0x3636b3,0x36b6c3,0x36c6c5,0x36d6c7,0x9686d05a,0x1bb36ba5b,0x3776db,0x1bbb6ca5b,0x3806ed,0x3816ef,0x99072064,0x38b703,0x1c5b80a65,0x1c6381a65,0x99873066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x9a87506a,0x3a172f,0x1d0b96a6b,0x1d1397a6b,0x3ab743,0x3ac745,0x9c879072,0x3b6759,0x1db3aba73,0x3c076d,0x3ca781,0x3d4795,0x7a9]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x1e143d34dd3826e374624e848a9b9f2ebc1d083c905f137363c086bc98ff31fc63c4dcb8eaa36ba6e4cdbd0745371e25783a09b57194450f8daa9b8b24344a94dc38eb636ba3eac5b3122e1f526e0c48b0b3215ea2c9c2af0b2615ea6dfc06500c20e846dec52d0a0919ae082866a9b7714bc2824db9895e122a6dbc6590cb61a126dac33d074536ce3bc86bc8cd719ac5cc4db18d9a28743ce4daf8ca2287c3ce4dad92c626ba6d5c87911a536a63aa879c9b4f1b2c47b86809b4b17dc04a8bac9b471d543d44da18ee61e7a6cfc6cb1b3b23bc34047238c9e211c3914d9b8c9e210c30c4d9987020aba6cbc6cb11e61a026cac4af0745364e3a2874717662e9c5c4884d11f21f0a2fac5f5174936463368ba49b1f179c39586169b1b18e42fe4d8b8ea21e724a0c9591282254a493c955124e25626c4c0df0052043a6c3c3d707a9361638e85f30c31360e44486269b03035c09545ff8c3a17fc30b4d7f81ea04426beca0f1af7224446a4d79943621b44694d778be61c8a6baca2111de2552398c5e70e62185a391c5a90e4618626b9c439092535c644986269adf225c50788d49acb35941ea49098b5224226b6c459058e122a6b5c64f11a51ed63da87c69ac30e9c64dc5970af51aae07a80d7022d1a9635286ab0d5132663fb890091c323846b548e391c63582647cc9b1931237e46f8c8e9ad323bc47881109acb0f5c0094c978706136c2bd4c938372130428149098e6a1a1a1acc0d106b20e8a475c5ab0f8d23a65d887490e8a122c2468401086e10e421d8ba711cf2ea45c887f111cb16cc3ec48e39aca35a4470cd6d1ade35cc6b848df9926326c64b400b9212002a42ec8eb0015216e474800a90b3239c00540098016239400448578016238c00448038016238400448018016237c004400790ba001a3ffc85b000d1ff642c80068ff7215c003400f9006003a3fcc801001d1fde3ff800e8feb1ff400747f38ff6003a3f8c7f9001d1ece3fb800e8f631fd400747af8fe6003a3d6c7f1001d000e00587b300051eae00587b100051d2600587af00051d1e00587ad00051d1600587ab00051d0e3a480068e831d1c003473f8e8a001a39ec743000d1b4e3a080068da31cfc00346cf8e7a001a366c6d3001d1b2e368800e8d931b3c00746c78d9a003a362c6cb001d1966364800e8caf1b1c00746558d8a003a329c0030cb2002a328c657001d193e32a800e8c9b194c007464b8ca2003a323c64f001d1916326800e8c87192c00746418c8e001a31fc645000d18f632180068c73190400346378c7e001a31ac63d000d18ce31c80068c6318dc003462f8c6a001a316c633000d18ae31880068c5318bc00346278c5a001a002c0070c560012312c0070c520012311c0070c4e00122efc0070c4a00122eec0070c4600122edc0070bbe000a2ecc0070bba000a2ebc5db001d003600785d90019175600785d70019174e00785d50019174600785d30019173e00785d10019173600785cf0019172e00785cd0019172600785cb0019171e00785c90019171600785c70019170e00785c50019170600785c3001916f600785c1001916ee2de800e8b7316ec00745b58b72003a2d9c5b5001d16c62d9800e8b5f16c400745ad8b5e003a2d5c5ad001d16a62d5800e8b4f16a400145a58b4e000a2d1c5a5000516862d180028003000c2d080008b3f000c2cf8000896f12dc00444b5896a0022259c4b30011109e2138008884b1094004442388460022210c4210011107e20f8008883b1074004441b8836002220cc41900110fce1f9800887e30fc400443ef87de00221f6c3ed00110f961f2800887c70f8c00443d587aa00221e9c00907a6002a1e8c00907a2002a1e7c009079e002a1e6c009079a002a1afc35f00090d761ae800486b70d6c00242d385a60032168c2d100190b3e167800c859b0b3400642cb85960032164c2c900190b1e163800c858b0b1400642c3858600320e6c1cd0009072e0e5800483930724002415b82b600320acc1590019055e0ab800c82ab0554006415382a600320a8c1510019053e0a7800c829b0534006414b829600320a4c1490019035600080d50011034e069800c81a3034400640cf819e0032066c0cd0019032e065800c8193032400640c7818e003205dc0050176001a05cc0050172001a05bc005016e001a05ac005016a001a059c0b3000902c600280b1000d02be00280af000d02b600280ad000d01d60028075000101ce0068073001d01c60068071001d01be006806f001d01b6036800c80d70034035800e80d30034034800e80cf0034033800e80cb0034032800e80c70034031800e80c30034030800e80bf003402f800e80bb003402e800e80b7003402d800e80b3003402c800e80af003402b800e80ab003402a800e80a70034029800e80a30034028800e809f0034027800e809b0034026800e8097012c006404980920032023c04700190116022800c8087010c0064041801a0104007403f807e003201ec03d001900ee01d800c807300e40064037806e003201ac001006a0012019c00d0066003a018c031001900be017800c805b00b4006402b80560032014c0290019009e013800c804b009400640218042000200fc01f0001006e00d8000803300640004017802e000200ac001002a000a009c0130001004600080110005) (ReplayFast.packedGroup 6 0x3cce02582ae9e631b243668b89080e2ec2797cb9b0cb62e22796c7b114263cae44b88d69bd7053c1018dea9e5314bc2494f27807e2e42792c897176d3b863a487471dc1362e3948d8a9e4724ac5074f2182b2122277fc92f1dfd3c7e3a887a69e3b00fc09545418a82270a78dc22d1e33225c5d54f178f3a1b3c3cf4f15974e1d1c3a288f30ff21f1241dcba711f220ec7764f13926a1fb2788cb8316fe39123d2cb8316fe1e943ce86471bc904165cc800110062e1c08286709e1f053c5cc4be9829e2fa2786cbb112aa256c3fa8ba9050e11244878bb49e172ea43fa87490e8a10c448988e517213c2608f81389e0f196c5c84eef976a2ec442b880112b6255477487f5123d280e3fa891112b127b65018eee8fdb1fb42e287e493c7278c4f689549e0b1d243a38bab114e3c02781cbab1e0324a43d987ec9dff1d243a38bab0f663baa77dc7470e8a3bea77ecbb3080a2ec447ac8f511ee104277dc073059e3be63e38ba69def1ff445189fc9deb1ca43a887a89de72844778c7790f513bbe486895a9ddb1d1c3a287c3174d3bae2dd87e89d8b1eac3a38ec49dd3244c2248ba88d9f2e0c5bf86cf1d9d3b9e3a48745086e10e421d8ba917221eb44724ee583e6075474a4ee38d921b145c48b9101ae39d216dc2db00253b863f58baa9dbf1a045c44edd8f66254a3e4cb9908b615ea1e7c7ab0e8e0f3a3e1c7c30ba61f2276dcba70e8e1d1400685d10f8d22ae1c688ab176d3b661d183ad06e23b5e3a4874517521fcc3ed4ed58fb62ea2769c43909113b4633f8b889d9f19043134ecd8b961f62765c38907022082764c5c70fb53b1e3a3874500e60b3c76387c9174d3b1e16982cf176223b45d34ec5863622ac4104ec387020ea2760cb891aff052c6bf4ebf90da21ac5da8ebd886e2ea2044c08900253aee5c18b7f0caf1dac3bb862688e311bc2388b990cae255275cca270f3d3ade2d687c69d6b3a542c6857a91b7236c2ea88d89d6714bc2484eb19ada2ec2757c5a90cfd358e3d5874709ba138c2738d63176d3ab63288a27001e2352755c7ab0e8e25cc6b1c89110410f460ad8488879f18dc320881e879b0f341e783d11aa6356c6b38d571abe23864708d62867f136c19f85049d5316c43d685d69c630b247184ea7804e08c412a4ea58e6e342e506879e99ff341c6858cfe9d4713a416b83269d430e0c1d14e9f880210143e24a2191de28844a946458c8a227446b4e9d88b6123274dc73312c626da74cc1b91d2f13142814419891210642454e9582b6086a747ca191d1d002e34f86a900162492749c4a7094a0a1c02c82529d230b4421b821f06e615242ae856b04a6018c2444e8f8eb61e72746c5af0eb218ea05ec0b3017a004a745c5310a6614d429b83db87aa0f6c0594e89801e289c4aa4a0f801e283c4aa401f803e3592743c1d501a615242b383a09d0b280c48689569d0723bc50489549d0320e443588d29cff1d2c3a986269cfb1b1450f8e7b8eb61ea24fbc9f7126215ea6bec00f1af939e627184db174a1dcc5db4bb9801a17445dc40e98cba03a45c84e778b9a171c5dcc7450e8e1f125c6c5c90b8e187a5c5c65317222e6c0748662882310445c5840f1719104620884131771190e32186470c4d39d60ac8407021d39ce11682ae9ce309a412a4dd197d2117c6e84e6f86d6152425f8969136939b64578897074539ae2b685489cd312fc2814e6792e626042824e65847608fe11f80129cc7148c1294e6180a604da72fc86310e637926bdc82b1af539762818e5b8a5e122272cc04b026d395e08885170a0539561a18e309ca7094c14d82869baf12742474be98096375a5f1cbe917c539463aa8b9a9c9f131428b85069c9b225c46a4e4b89320442724c2d30702117c1d184af0919391e03d8e429c8b1d3c3af86269c8703440168091034a029a08ac0d7032e0452720c49b0932044c02c812a9b0f004c0908d869c7f0dac25f85489c7b0d542824e3b89c60cf42824e398d9a28443cf4e3781a6055c0df821a9c6b111c0eb85489c6708b412a4e31843e094a717c38707590e9e1d38069075538b60eb821a9c5726f43134e298c9a1ce43cf417782fe05da713c79f0d9e1e72711c8351c450a061d483b107860f1c036825905020aca712c0bb10bd388e4b989b09c4327ac3d44e1f925a38760a281369c3703340648e19997a331c6688cc29c2f23b44d8411b823601b270ac7690ee2189a709c0d71c1b05bc0bd810e82f305e40b74dd380ca018c0288dd29237277c4ee87e11241209640e8825103d113648c891b089905a60ca83a11be20efc1e0818b02d2086a5dec4cd06d637c25cac36b1c1a2e4e25f836b05f12486490844d889a110421f8b92889b2e542268bbc9c23068c27185049bc71e743cf874f1bc5383e1c383a49c1b0f241d04e0b8b66245c34f4e09893604aa703c2f90a521432702c45b0915380e2ec85ea9c0312bc2444dff8a5a0eb21f0c3e107a937f621e812a9bf711642bd4df987020e8a6f7c6591bdd37de44686269beb222c3134df3801e35e26f8c3a107920be26f7c5b30bad0f761ee83d49bdb1d5410587a89bd7116c09b4de98eaa379e3d48de58eda378e3be86269bc321946efc88d11ad37763aa8a1f0f51376e3208741000e189a50ac8ed142a26ba2facda50be9376632d867e9baf117c09b4dd58f3a))) ((.seq (ReplayFast.packedGroup 6 0x41160878b88a08700cc017802d1e2a2e220edc1db173541063ec8ba89fff1eac3a384db1ffd40a67c08451176a40a43eb503f992e15ec1cb88d69e4b2eac3a4874708fa3edc79287eca07b2eac44b87eca077166c2bd50399c663c6281bcba711da3bb281ac75517353cbe0dd81c51e5d3de6334876f0e193c4e5d58bb10e921d1c2458f791e262eda819c721037607145cd8b890d92372a818c4c1205f06ec281502d8cb61a7a789c8971e2540ae1c284631f0940a621e8fb2a04f012c5cc50258e3e25d450689b683b7075c0ed8b910cb61baa811c45908b611745d58b990cd216ec35e50218cd22e6280fc65b0ea21baa80ec1c517113a760a78e9ca037239c5d350198b6a405e3d687e891cf1d243a28437087610e44735015837a404e3378110a023116c22c8f769eeb3dd45d54eb797623da440088030e8e1d145d38eed0fee3adc481467597322e240008803170e03e607c8674a01f019c1d14ffb975e2ec40ad80d3074212bc2458eb108c2117c5db8b990f031e047fd500d88c2117c5cc868b0d7d39d60188e74a0172ec403886c5091210e45c84fd78f561d1c7eb500997062dfc70a4fff89be3ffc5d65007941a36827b9cbb1176a3e0442b88010e921d145d487d7124616cc3ed87f10f5a3dca802c6ff0f3d400e3b78b989dd7116422e8ed917322eac4638eea9417282c4ba89b0a00316ac3e549798f561d1c5d689791fff17cc40e427f855e0ad4028827f04ad3ff65d887490e8a1224245843b086e10e47738ba917222eac2d9865908c2117c3ec8b990b8a3fee33486bc9ff310247b389ae9fef2ec47fac4891fe73ac47a94ff1975a17cc4124fef891a3fb625783ac9fd72ebc1cb839311aa3fa63d88baa9fcf2ebc0078d6a904b1eac3a388249fcb0abc15e81368ce72e240008803170e19ca7f1cda50e093dbe06b8f6e9ef72e0c5bf8f7a93db24ac4f64df3975e193c6f94fe18a5a14226c6c001170636946c64df39be62eba7efc7ab0e8e3f764108bac9fb72e6c7ecc7551b611c160008b830e0a18dc2fe470b97662eb4271864d0d9a3bf42068b890b521cd4340861f0e1604146d28f391dfd3f5e5d685f3103d3f562238548904b20945d64fd3974e1fe44754fd19dfa200440185ab0b5223fa7e7c38d10413f360c380f51dbd271e29c89c69f970e341d54fc9879e2eb27e3c6b502093f162d48616926324c42398b989f872ea448887d69d7b3ba44af895b0fea3af27e0c387176d3efe77487490e8a10e421b894f1f7b2e444728ba89f7723bc5c44f998b522e2270ec0f51c3a35fa75fcebf1f312dde5bb857a9f732e0c5bf889d1bca189c3a687a88a8b15141ea4fb788b2116c7a4435588be2e62142cbb105a61d243a3848b1d62117476c845b17560e345cc85bb0fd21ebc5d3835507460eac030828504a53ed65d88fb1091201c40ad81551baa3ece3ad8b909f63281c5d88b8316fe11347c087d7087a2e443ad89db13761b146f347d78e921d143eb4de3940e378a6eccdd917113ebe16985230a5a14bc1d083ab00c2019c12a82a909153eb63ae8b908ab315242ac81709f57116c76c845917322eac4508eba9f4b3e942a44fa9871a3b62772c1951dc93e9e5d881591eb612227d2c55902dd3e8e0188b889f43116c76c8b990ff63aea19dc33b1f3f0e0c1d54f9d971219ac3404ee581a63b927c0c7490e8a10dc21d87d78fae2ea23eecb8316fe1eac3a38bad1f0225cc31388a310411f5e3eb85cd0fb93e6e5d387f111d53e1e01985ab04a93e063d58747175a17c4412467381fe19ca1cfca0d02b60e7a76cc7490e8e3e1a1cfc0711f010e765d88bb51f320b4c42b88010e921d142b584af0a920e7c1ce83711db22ea42e685b312461f727ccc439086e2e445d485b31dad3e5e5d38f958fee23aa7c9c0311c6523ae3a3874511d53e4631c8da50e722894327800117063c5c71488890e0a17f27c7c3930af53e362b585489f1707540f181dd0f3a1b145c84f799ef22ec27c4c5cd1dad3e1e22c845d1f0b1fb45d54f83902a236a7c0c14f1c521de45cc4f799ef2122a740c7f31d013dfe3fb87b11ee53aae7558bac9ecf10147b34f7d8336069c5cd8b890b52363a7bdc88d113a379478887a09ef32ec43a487471ada116c7bbc45d17562e647bac7b11dd5358e6b184e317593dce7198baa9ee31d1c3a2807305a223ae4758ba69edf05440874f6d8ff22eac77f89291732255477e88f31d813c0e1c28f029ed7144c0534f038e921d1c1c183811e053da65d98efd1ecf10047764f6597561d243a38f4313de1fb27b1c2030af53d863a387450b5a23e43fb87ca9ebf07cc2bd4f4587023d127aec7e917553ce61c08f389eb7101c2058eec9eb316ac47687ca9c6738cc5d34f578f5a1f6c2de87ea9eab2e9c5d883c3095e0954244822d1ea73b9c5d5493387463a841c08933176d3d463a38745152a16ac7a7c7f70f8d3d361d183cb063d3d2e05383b3074124ce3a48747175616ec4998e6d0fc93d2677f8b989e073c0c5db4eff9dfe2eaa798c6cd17621b245c48f3108162ee65dc8ba69e8f26ec4ee4f45870a3cfa7a1cbad1006002427c870713d626127a0cbab1dc21fbc3f44f3f8e921d1c5d587ed126a24a44998bb117323b9c0a7848c9e7b1eb47704f3b83e607c45db892b17313ce6116831e9e6f03d40c34f35845a) ((.seq (ReplayFast.packedGroup 6 0x2e0c5878651119a22fc4678eab1f7a0cc458c8f4f00663be47a98b01005e2c9c48084890e6e185c2b584af0c3218b451883ad0bea17ac1c08bab1dc216e42fe877312ea1ea457a8e6e9e9f002c5d988cd1d562c641988bb1176a233c7de865105a60dac069815b1e9e2c9c7ad8b890e6e26c45058ba51f8a1ea43bc8f6517320e0422f8fee9f8b00244008bb300163d3c5938fe3119a2ec47ad8b890e6e3fe45878bb5099e25ac32886e514fa3f127a7c00b17662334755833117622ed44678fbd117e1944169836b01a6056c5c18b7f091215ac25784a5075a0e045d58ee10b8216e477c8b011c622ea443988631bca0d3c39c87a89df31d1c3a28ef880172ecc5da8bb1100200245d7865100163cb45d590a91b4a3f8c2038b890e6e42ac019802f1da2211c30b8ff9101e3d3a855cbb3176a2ebc328800b1e5a2eac8548bb11b4a3f8c2038b89058e3e0442390aaa15f2e6c856c751172142ae5d98737175e3f8c3288f2d17562ed475588d311b63d844d8822d0666173444e888d13de3b5c3d48373043e0d3c2ae8258a1532ec41638f81175e056c24484a7094a3ff402c90a7108e234a853c5cd0fee1fcc76b8ba706e6429610f82869ffb2ebc0758849108220b47198bac81d72ebc75588d30fee3dfc1998ba680172ebc5d98bb100163f8c7a980eb108e3ff27dec7490e8a10ec21b84391f793ff65d98baf1fc6101c5c487370ca22ed440080091ff226c4505880b099e2e944b58ffd0f521de44f7810511aa174c3404ffd97122ebc3288b8316fe1b8c33f85d311aa1fec44e8e7e9fc72e9c4208eec9ea700cc3288bb3176a2004004802f00622e2439a8847135e3b4430b880b1e9f133c78cc6e712d503ae0058baf176603ac42087f7200103ae5d78bb3108e2ecc39c80ea945f21047b0483b9c663d4c2a440eb97622e9c168800b175e19445d9815b13623aac5888a0b12e60ccc3d48ba50ef23d945cc8e3308be1294245400b975e2ecc5d8880110061d1c3a28da5001600cc0758b89120200c44208f4e81d72ec45d98da5001601940198059175e19445c280030002167c5be8b8117061cdc47c8ba7005e00c4013802b0026211c0798eab0c2e1864199880d0c5a17d407587a90ee61df43bc8ba5145e17f2075cbb506f62ec40ad8b8503d620ec5c88439091215ac24d85490256133426480eb0dc22e6a6d2c40911f62e9a005cbb506f62ebc3288bb31762056c40088030016240442087f711ce23543fd889d112e2eac16384890ad612641a78ad50e721ea256acb890ee61de441bcba51732067c760434f976a2e0c5bf81eb106d002e5da837b175e19445d98bb102b62e0c5bf873711f22e9c168800b0ee63ff43d4856b094a07ac588834f105a22ec46582551c622eb41168ba917563b844318ee70b7220de73f85490cfb13345cd400b976623e439b8bb5106e2ebc3288ba5001619f44238eab16222b543d48a3f1fc61862005cba517661cdc5d786510b3e3c6400580cf108e16a47558b110c2e18643d4862d1b4a1de43828a2f820a25cc5178685136a1b9c7014f19974a2ecc39b8baf0ca206840ca8b9b108e16a458886170c321ea46d287790e0a04144b981f58d0a1b9c4da400b974a1cdc5d78651176a2ec40ad8801108e3aac58887a903ea1de40828f19043607540eb8b9b172236dc32d85d30b8e235434f87fb08763ee4439800a9e332e9c1998bb105a209c42518ebf9c663c4a588c1eb17622e9c1688baf0ca22ed40ad8eab066620ec5c88439091212947bf8e331e32235241dc633174e2ebc3288bb517621d445cd84cd1d222ea43f988631f72235241bcbaf1762056c40088031d7e20dc4358b111d562ea41668489094a20ec4808afd1f2d20ee41b883b1ec20ccc71850a3921a1a7a850c6750e19098e131806ca13f2ea448587d6883f107c13c509d92220a1a780c7490e8e2eac44b8f00a13722ac7ef5099939e254a84bc93112ad42562de87e8a1273e6476850918b7a1f6a847c6f50dbe1a12846c64d0f3e1ea40da90349fab171c768437186e23f52845c6df0e21271e5db8bb510ae00244e350898cb63b42843c3711c6942165c488010b3e17542e987a90cfe420e3ad8b8aa0ff1d243a3874500e60b3c16282cb20fe2e9a840cee90aa141fe5d58ba90fae1f6c2de8e7712861fa283ecbb7072e222c5d5822d058611bc0258592a0f716f477042b9857201b283ccb8316fe235c3228df6a0ef3c443d45075871a3b822fdc0d1175d025e5d28bad0bf62e140018b7d1702025a839c14d173141c61d08bae8bf32eb44bf87ab0e8e17e4454881aa0df2eac3d98ee0a0db2e640a681f90435365e2d68d969e2b3c545d3506b8b5638cc77050698e8e1d143e28ba6a0cf19a433781111711419637a86ec9e3b111c78e50618b5a4182831cee90fb11b763b987a90dba1c42800c7470e8a4002830c7470e8a23cc3e5505f92521fa276ecedd175541764988f0c828315fc0a08582a0b724c475e50598b823b8282bc7490e8e24c42378f84a0ab14d42a65053975608b45d650518b52367a827ceff0cc941367748bb48ccb07e45cc40e397122e6c400859f170e038c332504b8d2a1afa20ac4150e8e1d142008403174e2e243fc85ad0f89076e0ea81daa093193438e87731c71025e009809d012d411e7f88fd7071a2eda78ac5ad1e29) (ReplayFast.packedGroup 6 0x2ed45d8815b001612fc0bb80d306d60d1416981c316620d541d080330ace14b425783d7174e239c743854909122e6c0eb840508061cb46ec8b9087af2ed45d8815b11d212fc5c2800316fa2e040188027005610045c48013091210647a983d71dce10cc5cd8bab036a075422b850f0a9a12cc1ea41c397620b4c1a28bb506d6034c25f815b082e0e842b3852d095e070c5d388e71d0e15242448b9b03ae3bf42018b9117121ca42d6908883872ed425f8bb10802070c2818ee71f7a068c0df8bab0b8a2e947fd8b8886ab2ec40bb82d300160d145da836b01a6056c59883a1095e0d545d388e7091221347b3435580162ed45d8815b02ee0b4c1b580d3068a2cc41d084af11d22cdc5a488570012100458284891eaa3e0477384391f7a2eb45d58b910b8a25cc22f8b990ef2403477b8a01168a27120bbc00b175e105c0bb866717120d5457bca2f174d0d560058baf082e05dc3338b890e6e01941ce8bb1176a0d3c32884bf02b60d2c2008489108e15ac2978eab0a920d5457b87a88ccf00c45d388411f2914ee6db8b88882f2ec45da834f073a070c75b8843174d070e25f834b05a210040e1439d97622ed41a7885710020dcc1bd8ba91dae1f5c2d98922869f10dc7de87f31751070e0ad84890ad614bc2a482130a0505de5d78651176a002c25f8bb102b605dc5d38fe310821fdc47389ab082e3aac46988d5066a2c7c3fd889d112e2eac16384890ad614bc1a783550f5105de0058b49175e19445da84bf1762056c42b800906960b442008b05038626b44cc882d175a0e740bb88bb06aa27fc3d487fd168a1cf44e241c380162c145d8840105a20d2c5d78bb5097e056c75581770a761c7c0e18ba51ac6143a29dcbb51762002c25f834b08022ebc755815b05a22c140bb8355073a194458887a886ab1dcc73c8ba50346143a0bbc5230a5e3afa005cbb30a76002c4268ba6801719345d8800b05a62ed40bb8f8102b60dac06983550a760d241d084af0912101c5c485a917662e2439b8bb100160b4c5da81771f02056c1b580d306aa14ec1a483a1095e12246d283b90ace1a04768866715eb1ea4467c7730ef204160828ba48ccf2ec45da8f8102b6215c40081eb0a9213345cd86670cbe2e44491812b007e1f5a29dc35517622ed40bb8f8100160b4c1b580d31766056c7378567095e12246d28f5b1dda2e241a187371ff226c4267897512e63a1c2a48ba51736075c7248b910b9e42221aac17700162ecc5da8355108e00cc02c865117623e04169836b01a62ecc0ad8eab06622c6429d84891e8a2c9c7ad83ad1fc62e241e2802f0e6e429c30c8a0b11ba36345d2453b8ca20dac06984a7095e429c29d83ac86ab2ecc4238354873b2e9c5d88bb51f02056c24484a51c623dca1aac65117622ed40bb8f8100160b4c1b580d31766056c75583311632191c5938f5b1fc62e2439b8ff9141626c42678ba5073a12347a283ad0ace15240f587a90ef20d547b2439d80162c64198865102ee2ec41698bb506d6034c257839d075a07ac1c08f650f51191e198865117620b4c069815b091212bc25283ad1efe14ee59088dc82ef2ed4005836b01a62ecc5d888cf0c8e00cc29d8da515ea201443f88870c9a05da443cba70fe241a243fc87f0c46221a0bbcbb100160b4c5da836b01a6233c5d986470a762bd41a483a107960ef41e088051b4a00c45c481770e6a406a57acda500660b4c5da836b100200247ad8eed17120d0c017824d0e6e3fe4326880b099e185c6e785e912d514ee32388cf1762002c1698bb506d6034c5d9815b170a215c0018b7d1702002457a880506920e841e083bd07860f2c2578489091610647fb8ee711ce10e42198fbd17562e9c5c885c508ae117c2308ea7006200ac5cc817700261de44c983d7201a28041ea87fd0a76271257ac03317620b4c1b580d302b6167c73784af0912122c77388e71f7a2eac5d385d508be00bc0188b9917121de439a8f530f52185c5cd8633104720343c6c0831c05191e7e28647174e21345d9464797622ecc00582d3176a0dac06988cf1f8a0d241d084af15ea36941e583bd078220140ad840717121cdc0bb848d2036191c3c688830ff61ff479f8ed91fdd05de5d98b890e6e0d240698bb502b620040048ee71f7a3d4c5d585d317363b4426681d501d225ac81289b7174a208c4bb8195175a3ce40bb821aa0372e245d882d3176a0dac0698349074212bc0ad87490e8e123480d87a90ee61de45d28b99020a117c23186811756174c2e087e8a0370b4c5da836b01a60d241d084af0ace20143c481eb0c66152c44185750ff61ff479f8fef88c227f27e2c8cf1762002c1698bb506d6034c5d98801001239bc2b384af15ea36947ad8eed17120d0c39b8ff91362202c267897512e625ac5d28f530c9a39227a9c43b08723ef45c885cd1e9f1d448164e49975a2ed41b580d31762056c2a481eb0f521de47b28e4917312bd65d8800b05a62ed40ad8af520361222737d071074a0cc45d6897321352bd64678bb100160b4c5da836b01a62ecc0ad8b8510ae000c5be8b8100120d0c1d083c3095e122424584191fee3b9c473843908663ef45d58f5504a62e442e28ea708ae117c2308bad044a2e644b980130ef228041eb900d1dee271429d83d4919f2ec400582d3176a0dac0698bb302b62004000859f1006))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x16a476848c397662e2439b8a070e921d1c5d589350fda1fec4568f110f521de43b981050b521a022c2cc1f1766002c5d88651118614442038b890e6e161459481c3087a2e4473e87790ee604142d486808b0b2ecc5d88c1f1186101c5c487370a221944168800b140e056c400859f183a16142468b2b11ea117c5cc87791cfa1ea45c88755185e2e2c7ea8ed6985f2c04069834306d2087c5838c2504b20a6c614c03f050d309614f82a9051e0f141d648f58e921d1c81e458597662e2439b8b0f1602034c50388010b3e12ac25784a50b0a25944b188f51752070c76b89170b8e30865c58ed091eb0d0c1b4821f06060eb412c830f175a20d475548c38ca22c045d882d10016281c0ad88c3094a23d4244875b16522e4421e81c291870d0c3a487451c622ea43f988710fb616f461088c3105a3b847198bac98433aac81c88dc983f2ec45d9800b175e3064288840717121cdc60e88490ef21dcc08285a90d0130763288a0718361ea44e8858498372e0c5bf886510ee379260ccbaf0a2a19445d882d10016281c0ad80eb07be070c21e821f17221d6c47a825d04a621043fb8eab1e36235247ac6510016281c5d8815b094a122c789845f17321de439c87a883872ea443887d681d72ebc28a865117620b4450381c3091221043fb84a51d5603ac46a8871112e2ea45d5821f045a0972424cbaf0ca2281c3d4874f0ebe1d5484290788b0b2ecc42389ae83872ebc28a865117620b445038489094a38c45d488711ffa0d545d5400b80161e6c5068a131766070c5d7400b97622ed40ad885710021d243a2800b001a172c3628f311f7a2e4449181d70f32161425f85490ad6122416690408b0b2ed400587990d922e245d98673006216123ccc5cb001a1d243a2837306f63b52339cba717721f3476d458597662ed400586c51722075c3648b890caa2e645d8800d1f7a1e64798880110060b44805856b093215242678569174a25d481289b50f7a24022b4c19f1afd145642483331d5514466d28efc896319cc5d244979cee2e9a240cb8908ff19ac6c8445391e223d2226c5ab174d0f7e487844c87ab12041ea43d987be0f520f6c3d907a902ce0f680b2824b049405940bf817e02ca009c47f002510a6229801284f709ec009416782ce004a086c10d002503ce0798012813b027400943eb8ad210a21f3c4b107cd0fa61f483e6818b0fac1f340c3818a030a133c26701850ed61da80c2852b0a5406144958b0a030a060c515018101b624b806c818b031403643b1876201b2149c29300d90986288806c8047098401143af875e008a00ec4950039097e12f801c9827304c6294c17982e314a609cc1f1895304660e8c4a981f30646254c099812310a606cc0f1885302e6068c429813304461c4c07981230c2602cc071861300e6028c3097ff300c60d4bfb97fe306a5fbcbf718252fce5f98c1297ef2fdc6054bf997f2302a5facbf518152fc66128c6297d730846314be397e22fea5f0cbe317d52f765f08bea97b72f6c5f54bd7985231f25eacbdd17ae2f525e4cbc917a9237e46f8c8a979b30bc64548df91be32125e3cbc7179928165028cb297bf2f7c6594a05940a32a25a2cb4519512d265a48ca891c323846b348e391c6356a640cc811ab52f0e5e18d5a91c7238c6a94be597ca354a640cc811aa52f0e5e18d4a91c7238c6a54be597ca352a63dcc7b1a95311e6238cd4988b311466a4c419882335261fcc3f19a930f661e8cc6986b30d46634c83999a331a61ecc3d197930ee61d8cbc986f30dc65e4c5f98be341a62dcc5b1a0d31de63b8d3e98eb31d469f4bc39abe2f0a640cd5f1aad31ee6a78d4698f3350c69e4c779a8a34ea63acd411a7131ce69b8d3098e334d46974c6f9a6634b2636cd2b1a4931ae6948d2298d3349c6904c679a3e3462632cd1d1a2d318668d8d1498bf344c6814c5d9a1a340a62dcd0f1a0131666848d0098af341467e4c5599f233c2628ccf719dd313e67a8cec989b33cc6754c4999ce337a623cce519b931166718cda9883338466c4c3f99ae332261eccd3198930ee6678cc4986f332c6614c3599a23302619cccb19812f7e65c8cb4968b2d145ef4b49968a2d2246fc8df191130be46f8c86985b32346434c2b990231ea614cc8318f12f4663b8bd0979731d45e54c2798d23182612cc6b18bd308e6328c5e9843319c62e4c1f98b6314260ecc5718a1306662a8c4e982f31646264c15988e3102608cc49187d303e6248c3c981b311461d4c09986e30ba603cc35185930166198c2a980730a46114c01984e30825ffcc25183d2ff66128c1c97f330646084bf7982e303a5facc15181d2fce60b8c0c97e330246014bef981230025f6cc0717fd2f9e6028bfc97c72fe45f94be197ee2fc25edcbf517dd2f665fa8bec97af2f8c5ed4bc997922f6a5e9cbc917b12f165e28bd6978f2f4c5e34bcf979e2f1a471c8e317c12f966ae8be19ab235425e1cd551aa1281665d8cb714092d166578caa940b2d145e18a0497bf328c5024b37966e32425e8cc7318dd2f2e6388c6c97932f9c5f04bc597ca2f7a588cbd1178a2c425e3cbc916212f165e58bc69787329c6504b49994a32825a2ccb119592cde6478c9496232f145e14a05993e327222bc1511c81105e1c18db4880b28146f043d78d9a3bca1aac6511e5905de3d88f2a8017) (ReplayFast.packedGroup 6 0x56c323835517561f1c3bc8773119e2e645d2845f091614bc3e68e110d022eb42e9889111ad1f364008803120a1fdc3de88d28f8f19445038801100621243d489050e9e1d7c3fb90788c8f19445d882d1069610045038b8316fe21944388877183637a45d4908d0c8739f45cd8b91098a10f472e45cf97621614005815b0b9e28c432187c7135626b477646438b0a002c2e787cd068a28c4032806100662d1c5d88a0702b61004018802f171221ec39b864d16521e243b988cf174a1a044ce89a9132e277430c89e70bea3f7c58d87048b9f2ec42c2800b02b620c432186470b9e213c06982d31186100c56f873910820edc24c907109122c7c1b48b349083281c42048c3974e2e2439b85ad163120c65d885850016056c2008b0506960b4460c80d316621ce460f8c31175219344cd8adf118620c459acb350fad230e0698a0717062dfc1b7887d10d241c46f283b7118530c61b48e31078641c260fcb3101a62ec4168834b0e921d142e985c7183e41c458f83691da9307e2e385d317620b44582840102b61d243a283c3095e39542448ba9166a1f624cdc00b176216142008c1905a20d2c59880d302b6266c544887a983b1d5443e88691bcd266e5c4800b176216142008c1906962cc439c80d3168e281c0ad883116522cd43c488cf13b22674340458580162ec40ad8bb30b0a28c44cd87390f8f173c5d387cd00ca01840198a0717621d1c3a28b19109a1f1c7ad8f9b0f5e2ea45d583691cde12bc244848b087a117c5c88b990eb63bc258cc5cf174e281c5c488f920d21a0446787a90eaa42124cdc58500662ecc0058a07176220042cf803117121cdc326899b0a2230724cdc585005e19345d9803117121cdc00587cd068628c45d8806500c200cc503815b10f62ca43c48773119e2e9434086851632266c41a8bad15aa12bc24483df1f02276256ad07115aa0e8a58cc343176620042cf86190c2e17d43828973136a25844b2896317362e2c0418af706d2087c6f84af79752245c3eb487b8c9a2e2439b8bb117062dfc3a4874706de41c42578489091621ec3bc877317322e9422f846317561fb43fd88a71bca3634316861e90f719345c48737140e20042cf87a90eaa1d6c4e58b91171610f433f8ba910f621a47888a370c2e187c4c986391db227fa51bc7551736020c60f4a318f9a00cc3338b890e6e2bdc5878651140e00045c188470c2e3aac30c8a31163228dc60f87a90efa1dcc2fe4c1f8b3e2e0c3af87550bd51f360198baf0cce2e2439b87cd15ef00bc57b47cd975e194450380011706211c30b86190bea1f3446d888d113a224478885fd16431dcc3d447cd8ca2281c2cf8b8316fe219443688771bd217ac0418b9a8b0b2ecc5d88585174e1f34288884d1dd92b561b48381185d1f365d985850b9e1ce456a45cf974e173c2ea8ef90f9a41a256acb211762002c5d985850c8e213c32182d301a62ca43bf87790ee62e645d28c1f17122b5407a83b7028a2fa48388369185d307e5d38bb311f221347764b2997620b4c50387a90ebe3ed4257907107460da43eb8c2f13920e041c48387175a25cc4ff4b219762002c5d985850c8e213c32182d301a62e9c503815b06de41c41db84af0e721224245864d18722c843d48ad50ef223e42d68b9920d2117c593c7af17552c865d3875b18962e4447c85ad087a221c5d4484f8c860b4c0698ba7140e1d1c3a2884f060e1f0c737851111f2193439c83b71712210656a88c28c8f2ec4005864305a6034c5d38a070ca23f8c42087f7164e23e47558ef9066217042e38b2911ba3b5c5908369075a191c1db843d0e722b5473e8b9096530cc45c4865101a6281c45f887918363b841c083ad076e1ce4461cc4b0f51190e5d38baf10821fdc47545859766002c5038bb117062dfc1688c1f0686034c2c288c307be2ca47c087d7087a0da410f8b910eb627644ed873912c225944b189bd137637c45cd8643010601f47468fb096532ec45d9800b140e1ce43268c310a22101c59487a91712233c2d4868098a72e4432d8b9a9653101c5c485111002167c3aa875b17162ca2618cbb105a2161460f834301a60dbc83884af02b6122c5d9873907860edc0058a0717062dfc3a4874718622eac49a87ed114a22b478887a915aa379443e8ba91caa2b3c61c4c3197620b442c28c1f0686034c1b79071095e056c2458bb30e720f0c1db800b140e35b422f846117321de461887a918722b3c625c7550eb62e6c5c88c4383623dba61ccbb3171223e461c4c3197062dfc7188e3317522eb443e886912e627ec50088a91c55230e2c28c1f01a60d0c5d882d11766002c0ad88c3106214442038c31091a193461ccbb318722e2439b8a071002167c22f8b990ef21ea43aa875b171616a47684c3997662e2439b8a070e921d1c5d589350fda22944568f110f52233c2d486809863034c5d987ab0e8e12bc83883a306d230bc1c08389175a25cc41a882090630d0c5d882d10f561d1c24484af094a41c41d18369185e0e246188381175a25cc4188820986309547198bad12e620d47624c2f97521d243a38745175639b47ab48c38b0a307c069834317620b44005815b06de41c42578489091a19344614c1d8d023b4446787a916571d5484148c39766101c5c487370a22281c400859f1186117c5cc87790f521d543ad8b8b1653))) ((.seq (ReplayFast.packedGroup 6 0x71c00685cb06aa0b343628b911e62056c33980eb175e034c1a182aa86ab1d243a289e685572ebc5d8843d06d21224152c4af20e103ae0e385cb001a002c07587490e8a2ea443887da81d7071c339851517620b443648b8900621b145c88f310016056c21e821f01d612241b48b01160e3a4a0e3cbb102b616142e782a50556071c1aa84030e6a2e221aac0331002200c1aa8baf0e6a2e244818031004a00a444383ef06d22ea21aac80110061cd45c4890300623bb44218ba685570a9401985cf0b0a002c5038bb105563bf420084030ffa41a2155c00b0b0a0aac152806500c2173c5d8815b06aa2ebc1a2842d006200940148ba707de0dbc1b487d717520f7c7cd8489106612bc56a8bac87df2ebc1a2806500c22ec45c2800316fa2e046df90710a5a12bc1f7442d86aa002c2c282ab054a019403080330b9e2ec40ad87490e8a10b45d486430b9217544ce464397522e0c5d78345140e2ec4400880316fe1d243a2887b0fae2bdc1ef88310912241429787f10a061f6c25f84c5098e16c4321442d86aa0a94019864d13350fbe281848b0832130c25c83ef1ac90d5615285cf06aa00c45d388431d6d0d56328800b0b0a0aac15280650066173c5d88a0702b620044018b8316fe1d243a283551752070c3f98871122e1f6c3c988310b6214bc482842d0a0612fc26284c70c872e6c3aa8f471bd110b61a2884511a50d56328800b0b0a0aac15280650b9e2ec4503815b06aa2e9c75b87f706a620ac5d6842d119a1e4c29785050a0639e42628e510f5110b63288405085a1e4c3e3852f086b39e4282442d8ca2281c5d88b8316fe21dc60d8de90c850d56005858505560a9403285cf1762056c5c2800316fa2e041a5802b004e191c3e6821f0f262c041b48b070a5e129474985050a06096c216843509720fcc6b242a58b9e2ec42c28355054a21042018735171121065d88801100621045d7834501a60b4c39a8903109e41c41b78369175226b44434841974e210c75b42a586aa2e9c2e785850016281c5d887470e8a0a9477e8403171216b474f87fd9dbe17544678e7b10610a96326800b0b0a0aac5d88849175e0b4c0698355174e173c0ad87fd17521fc443d82a5135a2fd45e78be717b62f123feca31001616141558bb110922ebc16980d3068a173c503815b06d241c429683b7095e3a64281884109122e6c25f8adb15a62b441ef843d0eaa27644ef8b910ffa407c3168884946319341aa8ba7171216b45e78bc5001616141558849175e034c2e78bb102b62f6c4cd8be717522fd43f882a48557281c0d1908d0ee62e92152cba917622ebc1698345140e2cdc6168c2b17a2309c3a487ab0e8e1d145fd887b0fae1f6c1ef8041091201b429784af0a0641c41d18c2f05e60b8415582a51806304c604487b97062ebc1a28a0716fe0dbc434887d20e237a4296887a93372e245d88baf05a6034c2c283450b9e002c503815b06d241c429684af091210f44cd484986aa2e9c2e788431d6d0d562e78bb10b0a002c0ad840106960b441aa8baf01a6212439a8b891462213c838836f0fae0f7c244852f1d321cac5cd484f971214b44274a31975e2ec4168834b08020da4838872b0a5a3a645cd48498c9a21224f3cba9133b1f643f087da909326741aa8baf01a62ec41688585069610042e7800b140e056c4f388490f521dfc3bc877317322e9407a8a310fae0f7c24484af093a2fa46174a31975e034c1b48c3120e22b3c1db884093cf16144ce81bf17060d545d780d317620b441a584010b9e002c503815b16fe0dbc838852d076e12bc74c8503108212245cd84bf15b62b3c1ef875513be30c43d487fd175226ae43e8de4933b19344d58355175e034c5d882d10b0a0d2c20085cf0016056c4008803133a1f5c57b83df091214bc25783a315aa30bc1c48bad135a20c448287bd1fbe399c4bf89bd83462e924d6cba90e921d142e98ec8933b0d545d780d317620b442c2834b0802173c005815b06d241c429684af133a12224d5c355175e034c5d882d10b0a0d2c20085cf0016056c1b79071095e1224326834b17062ebc06982d106de41c42968401140e2dfc4ce8ba910fa21a46f28de9211a21ea4cecb89175e034c168834b0802281c618843d0b5a266e5c8875b0f521dcc4678ba51b6e068c43dce9717350d565d882d10b0a0d2c20085cf0016056c3a4874506aa034c580899b038e1cd45c4887b1c62094c12a8ba903861fcc43883df0fb61224020852f095e01b42818c2f05560bcc1d6499b900620045d885850802173c1aa8b01120a1944168834b0016056c3238793093212947188ed715ee171c4188ad7108120c650388010b3e2e243408ed1119e368c5c547938ca2281c5d8848b1e263ed422f875f1de22e621aac6510b0a2ec42e7800b140e056c41881bf06aa1e4c4ce899b17620b441a584011752070c76b87f307be16c424490790a5e26f428184bf098e27724cecbb102b6002c2c285cf10620d5450388711752266e10f865117620b441a5840110f638c412e87f710862354448889720a5230e1168baa90f7148c427ce990e562e6a1aac65117620b442008a070c8e0d545d588490f521dfc3bc877317322e9407a8dd090932ec4168834b08021d7c3aa8fb5173614bc74c483197121cd43e6cb890ca22ec41688585069610042e7800b140e) ((.seq (ReplayFast.packedGroup 6 0xcdc05345a38c56168c37085ea9adf003c6b747338e6636b26d2c4030a09103e207840d0cfd0d060488341014d368e2e488d311aa18c46fb49bb937638aa6ccc92f12a9364626d84bf190e046608c85089b0b16f42e685c914221de449587a12096255a358c5c50d62255a6c0c75b214535c60078d2c9ad7281c3d04d6987c20b62328ca250ca21e726b3c19b0a11357e2968d249abb1de471c4d5b8a5a105a6acc75b1b61355e03580671a4935560078a1b1b89354e0f984dd030d256e508892b12b535461c383a29a9f00342ea872d1b51352e39c8e229a8f298436a4d45870208b41d183c304a9350e2098e711ad1350612a82a9074534fe33490128b6f19a480a45a18c5e16842db46f38f421bcc3cf47198e2e1c6473f87710f3d34f606b8cc29a771b1438c8f1e8403019c029845b040132be3d88cae81ff03fc2404d37925a34da69cc187032604dc5f4892d141d34de22f89549a6b0f740b04d3380d2019c2454d3181ea30240c981369a5f1b2451287371a5b235426588d29a571ec45098e4c9a331bcc73f86370f3d1c6e364871b1b41344629485089a0711642bd85991ad9315e28b8504989f1b8c4b54c4780d2019c0308255094a122a61eca25108e235261ac79d1c4e18ac31346cb880635b2265c7fb1a0502c63278d18815f1b2433f40ad91e61b2c33f401b803602bc05684ca8037344462b8c4f188e30f461d80b10035132e61a801b98be311467d8c4c802f006c00b825287d3009c11a8254844300c407084cb04420fa408747ff8fce1ffc3f440ef822203bc0894c33832e35fa59acc5d19f631346228c33186a31040588b34993b1944202889d1c89222e328879d0ebe222c64e47d58fe621c43ea4d29908e35aa66dc65519b5349e1638459091925764ae800d12b534961a2836b0741348e3d986cd125228444aa4d2188b6124a683c87105a2087c6834d1f9b76309a618c40318610cae2be832b0b01347607b8043026d346e3628e8e9a331ec42eb4d178ca2289438f8cf69a2b1b143a887169a2701ec26682f89a1f136c27a89b09a1b136c27a89b49a131154277857a9a0f00fc21e8377050d341650c879c8d371a6c6824aff95fe1e9a682c1e71e39314e62986be9a071e743cf8e270c663b3a680c03f1bf933e646a88d31126222467c4cf1805a33c232bc6550cad33f60e2811099f318cc31346578f3a1e7c319865699ef19543b7879e99df1ec46774cc58c7239fa62cc377198930de262850e840308047844c1998b231546748c41197e30dc60c8c3e99eb1224297832899e703ac81f4cf1834a35fa672c71919c930c60d38c27093230c2677c88f11a933b64328e1499d712f4298855099cf00b40db8f6e99cb1d543d14ce388b63d8a670ccbb0a5e31f2614c43d1851337e0f2803b0255023e0478239063d33761b29054819714dc1008580818302d406581e500760de403b80c099b7195c3d04cd98a2e3dba66bcd7f0322302266ac2031c39334e03d8e0c99a31124223869e999f0f6413b4ccd88de3cca665c88910ca236a664c8991be9331e3288a1f10e2234a285c8950a1532de0a88cb7025533161a8807b05f10ade15982b70561330e0dd807b02dd32b63a8869e898313046564cc18e9a189a65ec5bb0bad32ee0aa8ed2997306ac63e423d847e08f2659c1bb19652efe0ac8d808a17226c1cc8bbe8653140c194850a8f2319443c8874d0eb235c446a40dd8cc203745c84cb781b603646b24cb58c7222c2436c86d11b532ce1a88cb1898a141a657c88b11ad32b60ee8548995713141a8902e995303d472c4ca7838a31f2652c36505aa0bfa651c4f71311328626d83350a19327e0ee8d80993b2f6c7138ece992b218c70a4c918c7a16fa5c7c1e70eba2e3a647c0950bf932362988d6499171d6c38b4c899112224c73f4c8789b60cd4642c4bf0a19009601280fb022107460e881e107b5318e2158c62820f04340834c7d86a239a2631c5330aa1314e3698626989714cc6b2486f90c221bc32b493f88ba24fa61cc02901b2044a618c45b1afe03d41018dd2984f053c7024c1f82aa122a60cc0af189233fc6284b298cd22ca2609c0df003930261018f36968f2d1c6414bfb84062fd607a8be88f6b1ebc3da4bdb8f3e1d9c3d34bc58ede1e9a37bc6ed0dee187a5a3cc41166b316c62a8ce896531dbc35e47178f3a1c5c3d04b198c9a3612433c8670c4d2c1e38d86690d092bfe35686a895b71ca46db4ad589ba06ac2824ad18a5e140a518c1b51d2d279e5d68e33175527663a387450fee210c3e547958e921d1c3ca499d86d60da4416499b9b322eaa43dc83f12c226ba427c835175921265d3884d1dd9211679c8bac90830d54418c9230fb120b61aa8bb48ffb07540eb8c528f9b363430c403d807200f405e47c79c0210b23cac46308be3d723c9c87110f20a1a323c5c3001a2eac44b8ee08c871d9481645cf8b3e1e345cd44ed85ae13b4190458597521d243a38bab0f5a24d484a8354885b2ebc83883491cdd0fbe1a78bb507be070a166ce31174d0aae5d6882d1d55071e5c18b7f01d7219443b862680172ec40ad88571002200c0058a07038e00342e586c51e621e543648b9117120d54166843d007e03ac5d98903037e2ee42448031043e0d2c29784a7094a140c71884bf098e2bec490828715fe2762075cbb10016) (ReplayFast.packedGroup 6 0x66c2814b5b8fee2ebc3f88ba906d21fe41a28bb3001623e45fa41358ff22ec43fb8baf0fe22ea41b4813516b6002c5fa4b5b8ff22ec428887f70fe22d6a5facbb10a22003403985d51002200c5c48903141a1ce471490071baa1de43bf8ba51d1e2e6414c8bf4826b019c0ad813496b72ebc5d483691762003403985d516b6034c39a8dd51d1e129c2448437087a3ecc5da4e8f975230a41438b91086e3a3a5adcbaf17520da45d88b5b20e10a8e3f88ba9007208a43fc8eed0056002c1514b5b878a12bc1d8828d054e122a151c7f7175e3bb41a187f917621fc400685d300e617540008b83026a019c06882a31e66283439c8e290c32185c71390071baa1df42fa862b0bfa1f745ad8d4a9e672ebc1a18ba906d22ec47b483ab078a0f0c257828d04ba0a7c24542a380ce0d0c5d4836917621eac3a3838107122eb441089731ed23ccc24582a305520a3414d825c9e67129c252828d053a097209acbaf17520da403983a1175200342e680730baa215c5bf8b87078a0eec6148287172210dc21f8bb5140e1d6c3d086a31ad61db43bf8b990d1e2fa409a8e1980960ec2363cc7718e231ac6328c5d19f631346228e1917be00462cf80010021037e2d986c70bad005600a807f01be097a796c08100f2185a50bc871142e23724eac9d508763922795c157037e10340874f1f94461b344aa4f1d8c9a1cac3ce406b80ce01ac1d04f1b83723622753c2c31d4d0e161c283810fd5334e0168cd2857300bc11682b89643281c5904d6b8ef235aa6cac1f302a6086a394c3451909196639487510cb2362c6ea8a2880db054401f806c80ab014c02a8d949e27255c4838958836f034403d81b71e953c261ef890b0911286e4858a1a9cc701a40308e630a090ae615c82ae9437003c50d8952897712ec26985089df312242b5854a90db285c4364ef3800e2782778c45917553b562bd858d04353b4e22d81f91b8139ce1618e729d9f07042824ec980720a1a1abc2cf06ae0e8a398c5a90e613afe03d834702ea060c053464b90ee192c0078a1b11a51a8635085cb0d4d3ade1348e309d2f05146194e179412385a747c75b176936566ca848a9cf72eac1618f349cef05146544e7181ae07740b74e6f809e0a1a736cd7f17490a4e149828694971fd45254e69870e0b141d14e5d870e15ea64fc151193d39663fb8d2c9ca3087c17c4e4d88be2eaa724c36b099a1522721c36b06623e7a720c1971edd38f61138e8a9c57148c7184e1d82b2122c24c811498af069c62b8e0c9c1f1b345118e28812702dc0494b498fc618fc2df4b458d9a193439c8a230f3900465a48011168938360d38d7e9c0b17cc30f4e03911623726fecf6f19ce06e430c8703136937e62e986189bef08941118d6499a706dc66946539c620da41e183a683db07b404243db859e003c3d987f506760f0c3294237846e0f6a08cc1190a1937d622d848c978700ac50243d397860f4c4704de9837e140a6f0c4eb0a6215fa6efc4b31ac9376641989049ba713dc2bd4dd186d60eb26e7d03b0a093736239857a9b8b11cc64b405f80be016c42388531d41356e05b805b009e02346ad4d999ada2eaa6c3c40d1c79356e1ca83b4995332a45cc447388e6116c2378bb117561b343d989549a0b265c4104ccf806616ac129844c978311645d5845b08ba2e642dd87470e921fa248ec43f123a2ea25ddc8971cda2eba5d1c9351252122a5d0c2c51c1d176e5cd80830fae17662ec880d1b5907f61b783690fad03560fe811f027d01d603a80d51ac9169e30f86170bb61bf431b85a70bea18042fe4b9f8f6636625cec67f1736196c5c84035806a108c1af8cce922b01ac02e891521392e5e1a18b968c9324443fa89528ac70be42b18548812717c432440238126008a341c6830d121a12392c6690e4a1a125cbc06b00ce018c1b48e5507860e82525c90b12a528f64958dcc8e8727ec50080070e86189a45bc9fb1402001c45b4971826e04f40218d8690b7114c20089268fcf0e341c387e6867b0cf426d8da505a6356a31ac85b0d6a19c21b3c2c105360d9c13982b3009e0a322d2c5a50c6a17f247ec8fd11f209522e4c5cd0b92284c6ef47cf8f9e1eb43f548598fd6217c3d6887e8d2f1d54682467b80963f922d0c6970b41194e12a822d178239545dd432d806203d40a581a7081a045a137c7b312521ffa0c7c67b141a1cd432686c9149a28fc51e8e231c5237546e28dcf031e1b8c4d789b710a6211c4268779173225dc3bf81a501ea061c1968baf12ee2e9c79c8f64831f1b245068a3f1c521de40c780f51731063e6e2864d0d921cd451f8a0d1c521dfc0d28a3d149a167c33d80f10ca625c441f818f030e292c4db8a4910b2198c747800912d5063e4b8884710a6373c0c7826f1c862eba137c19112e2213442388531b9e37143648735147e283471487790cf6293471181a5005a03c45cb814b022e2e8c5238d2300f60cb41378ba1173a2e7c167822d070209641738324974701ec5ce8407174525c632686c90e6a28fc506867b149a167c0788653136226bc4b88a4910b2198c7478a4312d5373e39a8a0d0cf629347118bac9b8b1cd4506867b149a388c0488bac972f01ec5cb485d8e1221744c24dbf941a388a6ddc0d3043513e627184f9136136de1628df89b6b193c42186209b5b18b42f54da98122))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x2e6407a806700c2200440187bb176a12fc3b2878112063bb40858e568f7701843b98ba50ef22e645c481a71d8205140c880f5175a1dfc3d58747115220942fa818709ce20844538bab17d22ec436687ba91531de4029877f0ee62e945cc8b8901ea019c03081a71d82051409b82690f0a1db43be80691002200c1a988a910662e9c72a88ff175216145f48bb10d9a1fd469b48a980c201bc5c18b7f175e224441580eb174e38c47c488d68f772ec45d6877917321dfc3b98ba501ea064428b81a70efa28445c18b7f0f561d1c4128fd30bea042c0c384e71ac620845d788a301a6391478e8e9917351e060308ba51712069c07a8067097e1d947e9810b1cad1d9625f8ba51712069c07a806700c20d4c72b472f975a1eac3a38973106a2082396c0d1175e3c043b98ba5171203d45d9877f00ce014c0308e79012234e40c38efd03223b02344cec3175d17563a3874508063a7c2d68b8888930f7c2248bb48a2b1ecc5d544d78016034c0078bae88132e9c039800f0f662ebc5d58381045a0ea41e1825884e7003c3fa8baf06d22ea212fcbaf07560e0409ac8331759020603987490e8e2eac3d688af17521fb45cb8ba2805301cc3a4874700522eac3d687af0f621ecc5d48ba7175e2ec4114802b02160da409a8b8902b23d6c12983c3094a0eac5d188af0fd900a600685d300e61754400880300522e9c112802b021602045d487f50fe62ec45d7827317663da412989050a460f0c2528409175a0f8412f897f1cce26045d281af034e1ca40d18edf176a233c5ed43e1975e2ec45d483e1074510265d78bb117520e046db83e1874e019c1b5836f09122ed448c87d684e702045d487f3175e1fd45d887ad00522e9c085802b044a0034039800b141a09cc5d6838107c109ce0408ba90fea002c50687f3175e2ec43d68029174e042c0158225001a01cc4b9825f04e60f861168259058238a43bc8b990096117c739427392e62ebc5d3810b001a01cc2ea8b8316fe1eac3a388211152228c1f08253078609cc1b58bb51c8a1ce46ea43e1941a10242008d4a84e72ebc03983aa84bf1eac3a38eca810300a45d3810b0056089403980390102003c5d7836904be09cc1e183e101a60e821f0c029174e089401580390102097c13983c31412003c5d78369021600342e980730baa00045c183e1175a0e041d480d10e7238a482486190efa323c5d243e184be02040078baf0f561d1c4b98ecb00522e9c040800f175e0da412f8225005600e413983c300e6042c1d54305986a185a139ca09001e2ebc5d3810b001a174c0398e5504b2114c1168bad12e63b141398305119e1ce46a5840d1dbd0c16504800d1c5109ce229800f175e0da43fa800d00e6034c1d483c5050e0a3424382a11e1a0ec4495907284bf02040078baf06d21fd401c8029174e042c0158225001a171403985d5170a000c5c087ab1766097c28a845307ee0ff42068b890d120964116872d01a619841e4852d078a0a3413a827305420ec40a6815317322e444f6892b176a1e0425f8ba50346142426b83e105b20c14181807900fe1cc45cd472d971200342e985d514221cd43cf88cf1b4d1a265c4800f175e00342e980730baa0a6c1e1866114223c3438d892b020a1cd434045158102003c5d7836900522e9c085802b044a01cc12983c30a2a198606983a08a2b00a45d382250102003c039802b0216094c1e1852317662ebc1b48ba7021600342e980730baa1eac3a3865320e20e041c480d1175a20844c08b191cce1cec30b850d174a3df46ea84bf146e2ed212fc00f175e0da43fa8ba70216003403985d50f561d1c20a8949129e25441298e531d7a194c29183c3087a2ed41c0838920e22e445d6882101a625fc7338d59035e2e92040c029174e042c0158225001a01cc2ea8bb101021fcc5d7836904be3da41298b9707861294838848b0912034c22f8437087a2e645da8b9108c31d6c6b5425f80522e9c0858bb1007200ac112800d0ba601cc2ea800b04be2e247528737119e1de476f8b990a22053c22f8253094a122a12fc00b141a2ec45d3810b0056089400680730baa3d6c12984a5002a2e6c3968d4f1baa2ed43a88cbb1721042e1a58343176614545d74081976200e40148ba70056089400685d30b9a01cc2ea859f08c22e240ac8f5b04a60a6c134801517361a241b48e53185210dc21f8b91176a1d9434f8661021e097c08980790102042c2ff8ba48d132e9c039825304d22ec40058baf0d120e745da84371ca51a265098b89001a17543aa8dcb1ad61c5c3978e6d1731118601c8029174e00ac112800d0baa2e0c5bf813500162ebc509846106ee0e7446d889d111a391439a8dd488c317545d88ba7001a01cc1518f6904a60a6c74787351ba904d65d88039174e00ac112800d0ba61734039859f06d204d41518bb31ed2094c7298523086e10f421f8bb51722190c5cd807f1d32097c32e87350cfd0a8e09a8bb1174e00342e980730baa002c7528737119e375476f8e8f1eb60a6c129413597622e9c00680730baa20044018511120a094c005868905363a3c6ea4029801a174c2e685c500e61fe43fb87f117622ebc5d48369045200e415187bb0a222d6c09a806100c600a45c48d9311f241c429683c5095e30a4143848b172210dc21f845f08c22ed43218b990f022e6c5d284c517eb) (ReplayFast.packedGroup 6 0x2e945c18601191d0c4e39a806f0d921e745d88339173201a403380530e921d1c404862b146e173c5da8d8b0dc22e443428909087203d420583098612211c5d7836b091212bc24e83ab026e2fa48154309976201a40338bb3034e12fc67a40db9002200c41a8dd8812b167c08b8773174a1e143be88cf00d2019c03788010e921eac06d86c90b521cd430c8617012a1c1440c8817060a064c3ce862306122ec41898edf0d0a14443708b8b0b9e1d6c34c875d101a2ed42ed8e251f020dcc4e08ef886272ec43c2806f0d920c143ce81170b3e2e0c5158ae30bd628dc6c586e5176a2e4421c8313136a2eca189cbb11eb6045c3b98ba500d2019c0d384bf15d633d2184c7850e6a01bc36483050f3a045c3dd8773174a233c034806117063f4c782822d06122ebc1858a2b15c62b842d18909082623bc12a8bb30a4639e40d38d8686171b2403480610d0a367c6d38d970dc22ecc12a8b9b0336148c18643098d922e0c7568a3515d22da42d18684860b01bc069800b1afa2eba06dc1170ef22e643b98ba50f0a233c030806f17062dfc18580db01a6002c5d78fe71d5a35f44468d8d1bca18b430d40db80c2233c3b98ba50ef22e6408b830b17121e1403787490f560c1406d8f311eb61e043ce8bb11766114c4d889af13de27944f58e251e3e283c40589d10fea09cc43f40db80c2233c3b98ba50ef22e6408b830b060a2e2407a877f0f0a019c029806f061209a41368e0d186604dc5d98b9b0046186430b80950e0a206418940238ef2014c3bf859f00021dcc5d28b99171203d4033826d026e04fc210806104d230cc5cd81130c46045c3c2876d0efa01bc5c2885710022df44018b8117062dfc5c385d30b82174422687950f3a2ec43a88b911872036c137822d08da238c6a48c7918e631b4633801b00462812137c74704dd0c2603088cf0ee62e943bc8b99022e0c2c1828b8901ea1eec3bf878500d2019c02987490e8e0c2409b8145093a38346198b9b066a174c2e085ab1c662eac3f587ef0ffd0cd65d9806f0c32185c04a8705103226d43728b451a662ec2184c061119e1dcc5d287791732045c185830517121eec3bf878500de0cd430c8617012a1c1440c87651b1e0c240d38bb3062726d43728b451e3a2ec400685c30f290c262f48ba5171203d476083090322061c2718313176626d4372896312d23c745da879905fd1d9603088cf0ee62e943bc8b99022e0c2c5c487bb1736065c61985170ec91eee08583310f4b3e5c5d747659736188c08b877917321dcc5d2878500de0c3419a86190c2e02542e78705101e25cc5b589b4866b01a403087470ba617042d587951c662ec4137c26f17550c365d98e7919610c2e5c487390e5606a45d98b9b066a39e43c08e4f1c190c165c18b7f1bca2e2408b8773174a1dfc3bc806f060a0c3400685d10b860c2c7708619102e3632186c06f022e2e241828b8316fe37943bc8b990ee62e943c2877d00c21e9461a87530c66185c5cd85ab089a26b4619810b1d6d0c163b98ba50f0a1df44678b8316fe3cc47ad8781186a2ec45d9861b08a602546a58704822f1e143be806f175a045c5d982ab0e5e1eec5d788a301a603446a5873903262e241828f5b11e22ec2182c06f0efa1e1408b8bb30f762eb43b9872f11460aac5d780d301a22e0c39c819316fe37944538bab174a1dfc3bc830b186a0c14226861686172e645c480f500c201bc2e886cd0c2e2ec42f08be91d2e2e6a182c06f0efa1e1408b8bb30f762eb43b9872f11460aac5d780d301a22e0c39c81931712352c5bf8de50ef22e645d2806900c2132c3d28c350ea6185c5cd87c1135a30cc1348e5483272e0c5bf86c90b520c1208bcbad0ef22e643b98ba50efe1e143be88cf00ce014c030806f17062dfc3d5874703260d4c30087bb0eca1b2418585a9105e20cc4148735175e2e9c30f80d3186a1e7431188a3146e173c40d8bb51b161b843ab8981097e0dac5c88685081e046407a81a70ada145c28d813f0a9204a408b430b83261eec3b28773175a18041a98ba50f0a018403787ab0e8e03440d58baf1122209c415881b174e26044f5885f17520c2c46b800f17621004715850486172e9c5d4821f01a22ebc06786c90f0a01a4030805b00de306c1bb8bb50616344c5cd8d8b1722111c7298efd08023bba185cba700d2018402d830b061a094c77e84011e19217e5d7878517062dfc3f98e5f11ad1eee41a8bac83272eb43bc8b990ee62e943bf88cf00d2019c029806100de20942fa87810f762e243b28e0d01ea064c155872f076e05141a288ab114e04dc5d5845f07562ec41b5836f06d2427c5da47bb919e1dcc3be8b83104a1e042fa8bad0ef22e645d2877f0f0a1db40378b7f0f561d1c36487350b521eec07a81a703260d1406980d10f3a185c61a862b11461f744108981030e147c28241938ee62e940d38779173203d43bf8baf1afa358c6958bb1030e2eac0c98be88f772e0c2d487350d922eb43c288cf00de20044018b7f1dbe1a143dd8baf1afa002c1558d2d0fee24123ddc77d170616a439a86c9175a1e140378b7f0e921eac3a380d301a21e7430b8c350c561b8405d88a30b9e208440689e510bd1e067988f6717623f4c229840d17121cd42d48ede8ecb2e245d687470e8a1d9477e840d174e20cc3e147658ee62e945c481a70ef2))) ((.seq (ReplayFast.packedGroup 6 0x38340d385170a0902565d3802300d2019c03786c91e2a002c5ed879f1d4a2ed45098bb311ce2ebc27184890a5e1ca2011c06f0efa1dcc3bc87850efe2e945cc8117004603440678337175e03c45d8809506161b24113845f047a0a0c39a879d05460a245d38bb5145e34cc5d9852f19710a8e08b8227045a1dcc5d28023066e03c404a87790efe2ec41858b9908be08f436488cf00ce34cc623849d0f7a1efc6548ede85132ebc5c18b7f080a3912141c6c9176201a4033805300c2016c03785cd0f621fcc3fb88cb1efe3b5c5d3829b0582129410f822d0e6a0ac4247879d05063a3a11ec7790efe1dcc5d2802301e22ec418586c901a22ebc4678511054608f42e987351dbd08f60788bb1004602540688baf0452211c5d94229880217545d342278ef21dfc3b98ba5004603c45d8809501a22ebc08b8091066e1e14034806700de2eac47a87b1112e05dc49a885f18362ed41ce8fbd091a2ea45cc806900ce014c02d8b8500062df45c08747094e12742568287051204dc09c8229044e087c0808103084e2e9c11e8d65105613b2185c0d1175e2e640338053171203d41518cf1028a2fa409b846311e90a8e288840708063f8c5d9409581e22ec401180d1175e1de45cc8773174a1dfc033806f1a562eac22f809517123d6c15e4095812a03c401180d1175e045c19b80cf0f0a1df4030805b00de2e0c5bf87490f561b2439b8d2f145e1e743f98ba71752087c151839d06ee0c26722875f13763dec712409581e22ec43bc8b99004603445d7806f1a562eac22f8b7f0002014c64881170ee62e943bf87850eda1df40338b8317663da473c81ab057a1b2404a85ad0fee368c2eb42bd97322e2473b8cf081e3008c0688baf019e1de400087850eda1df4029806f17062dfc366800f01e235bc6968da3192218442eb40f1804603445d78f010d9a045c3bc8b99119e18540528613108e210c3968bb3174e39e404a840d1b4d02565d9833700d2018471985230a09008e08b8773174a1e143be88cf00d20184037809506720cd418486cd004616a439a8f150c3e202418682bd01e2365c1898e33045a148c185831d04323752189cf0506250c765d98e790a0903c608b88cf0f0a025418480230efa1dcc19a85a900de1cd430f82bd176639e418688091e2a1b3419c877917322e943bf80f5034e03c448488f30a0a0ce45d2806900c2147c291818704aa38cc18e83139e022152078cbb3034e39e4078832d0a2e141215ec8090e6a1b34037884711de2ebc15e8908861b202478a87350d9a01bc47b8da7081a24245d98847175e0af6069879d04df18ac06ac6e10b9d008e18486cd012a045c3b98ba50efe1e143bc806700a62e2418980d50ba611340118453081a348c4aa8bb3175624b465482bd0841008e04a80d50c1e16ac2e085d306261dcc5d2877917322e2407a83090d9a045c19c877f0f0a1df4034806100de2e0c5bf830d108e2ebc069879d0eca30cc5cd8e7f04de008c7194765973201a4033805300c21d243a3814504d204dc719892d1eb90c362e98b99171203d4033805300c22ecc7e88e0d1c3e255206acb890612045c04a83390ef22e643b98ba500c2035439c872b0e762ecc5cd84111c1a145c186441188a61d9206ac3130ee62e943bc8b99171203d4184877d022e025419a877f00ce014c037861f01aa04dc15e841108a6348c2108bb30ecb1034236cba70ff241a2210cbab108e21245d78f031ce510463bc80530efe1dcc5d28b99171203d403380d5026e051404a880906121b3408b83390f0a1df4030806f17062dfc2b48e0d0f3a30d45d98a37109a11b45da40d5812a20241898773174a1de45cc8b8901ea0c24366811706721dfc3c2876d0efa019c029806100de2e0c5bf892d07a62ebc069879d186a18ac51b85cf176a1d44777845308222134236813f01aa108463383cd18da352463c8c7288db01a4030826d093a38cc5d588a51e7d10465c48bb31cf2315a1e9c8011006211c4218a0f082223fa06ac80917322e2407a86cd00ce014c5c18b8116fe2df40088bdf170a20044018b870c5628dc2e7875117223bbc06a845318be33ec6268c451c362ebc423884311fd0f3642b8801100600246a683cd07a6238a189c773174a1de45cc8b8901ea0c24366877d022e025419a83390efe1e14033805300c201bc5c18b7f0e921d1c189846d0c3e1d9409b8be9125a2eac78087ed175e22940698c348ecb20245c4840b0d9a0ce4030806f07760514706856917661e744238a37175e2ed4781836b074d11b65c4840b00c21dcc5d287791732045c04a8339062603d418486cd0efe1e143be806900ce014c0378b8316fe174c2e085ab0f2a04dc0a2826d0ad230cc719879d173609bc73f4309822e025419c877917321dcc5d2877f00ce014c0308bb106260c242e985c10b5211343ca8b89080e03d409b849d1a65104e1aa8bb486271ce439587350e762ecc5cd8b891cf2131420185070a2e30ca184c00b17621df43b98117012a0cd43bc8b99174a1dfc3c288cf00d2019c029806f0c3e20241898b8901ea102c1848bb5146e375400685c30b961b141aa8795172210f46eb813686132ec4205859f061210ec21b8fbd0872176c0068b910ea23c72205c4070806102c4248bb286132e6407a8bb1067201a403380530e921d1c18443358002) ((.seq (ReplayFast.packedGroup 6 0x138c2738bad1fbe181c40d419d812a2ec450886cd004601bc0788baf01a61bcc040873501c62e245cd8bb301fe06bc0308e9917122ebc5d880ff0d9a145c2968f6f1d822e445cc8d851b023bfc5da838906d60e9a078c09517622ecc07f8081035e01a4033805300c22e140018b7d17021d24780800f01e2224444b889f175a138c07e85170a46149c29587351c662e24012872b108623ac5cd8e73045a362412e8327056609ec10f82d5083d03fe08583531fa503c60408bb3035e03c407e8d6309c620bc5d640fd8a0a2eca078c0951762003c7808081176606bc508802300d2018440180090a2e148c0788bad0e6a38cc2718ec1173224ac38e884311d6261c7568b6113f503c60408bb3035e03f4291851700c20b3404a8bb1001e1b34508802300c201bc41580f1060a418446e837d0de61e845c48ec10c662e6c5cc88eb1ede24ac5aa8b61169e2e447428ef7110103f628b80951762003c0408bb3035e1b34508802300c201bc5d480fd10560c1483086f317123b045cd8b991ede24ac5c8891112ad03f628b8095176202045d981af0d9a018440088030e6a23fc7608f2317310256040873501fa06747808a13012a2e9c0858081004601a40338061171206a407f851704d212647188e3307de2eb41558891176614142498e6709ba11f44fd40ff81022e240d480fd033a003c3668a13012a008c033806100de20044018b8316fe3b048228111173203fc49586bd0d8216f42da872b1736038c06b8b910d1636045da84cd05061e8434a875912be189c47f8995111a269c3a18b7b1d590a0e07e819d1e0202545d3810b010201a4030830b060a1ce45d68bb30546140a0cec08100ce01840ce86550d922e645c4840701ea06a4725419d801603f450980231c52020407e8a130016008c03786f3173606743d08095174e042c5d984c502522e4419681df0e6a05f65c8806100b62e247b78133177d04a65d9875b0eba2ed41ce834f0a9215b428140fd812a2e9c085808100d2019c0308b851002000c5be880317021ce439587350e762ecc47f8b9b171213142818e570a2e148c296852f01ea03ec07e8f6f1b123b8c71882551732004c5c88ba90252122c20c83e1126e15e415484768253284449587f51222257a04ac08100460184037809514221b340948baf01a61bcc3d08b9b0e721cd439d8bb3171213141a285030ada145c7b78b910eb61d745da88e71c9104a604a8081004601bc094813b8d9a284438e872b0b56210c7e98b0316ae2d743d08fe71d5a18cc2e7861d1afa3632094c84314221b34011806f019e1bcc5cd87a101a21fe40338b8316fe418475688d3171222744468c9d0c662ed431384cd03c61d3466980d7172103c63fb8d7a812b0254085800b010201a4033806100de1ce439587350e762ecc5cd8b89098a140c72b85170a5e03d47b78ee309122e645c888e708c22ed204ac08100d2200440187390e6a113439d8bb312063bb44ec9069110e21444198baf0f5e2ea45d683691c762eac296825e8103008c037808102162e9c04a8bb105062144005880110063b6c0788eec8103008c034805300c201bc5c18b7f01022ec450886cd1c721ea40698217175e3c040078095174e0c2c1828d6f1d5a3f9c5d6889d113e223464e8e331cfe2ed42ae82c117360dec73984cd125a15247748956812b008c0378e39019e034c5d788430b563f4c1828ead0c322bc46c64081804601a4033805300c201bc04a830d1c72020418e8b9109da15ac24c849d094a100c00685d10b8619543648b99171233c407a87951c1a3b040778113026e04ec5d98b9b02fa04a4506884d06721e8c30b8619043e1d4c3a586e504ba1f744da822d12e63634770440397b61e7c6ea8bb5141a284c47381e7176638fc5d7431d8102008c037830d1c7201a403386c5080a2f6c2978bb511ce1222040c02300de0c3471c809500d2019c18e8baf080613b45c886c5080a2f6c2968bb506d612241d38faf01023ef2276c02300de38e4034840717b632ec5da4407801a170c32a8b990f2a34ca201c31d175e0c3404a802300c201bc3a487450ad614bc2528e311752100c2028b91087211045da8bdb001a3b32202c6c517b61e7c6ea8bb5141a1d445d98b9b097e2fd2201c4050d8a2f6c3cf8dd5176a28343ae8402880b38e45c8833917b61e7c6ea8bb5141a079c201ce3f17650ce65d4885710021d243a2800d0b96210218ec02300de0c3471c806900ce20044018a130f3e1b1432a86c90c8e2e445cc890108be0cb418e848e865b10f41f7431d971201a40308499094a38347198bb31c462eb2186c095004601bc5c18b7f01a6033c0058b1315e62c0c5d78a110d9a3c043d4830b060a3f9c7568633113a22346c68e7f0b9e186a185c0d3175e01a40308847105e2ecc5d68e110547148c7194095974e0254069800b175e210c7e94095812a19541418b89174e008c034806700de2f6c71c879f176a28344738bb30912069c25f8ad0822f240c5dc40958506025408b8bac85072e9c011806900ce01bc3648f1500162f6c3cf8dd51d4a2ed45098bb311ce12fc5d7848906d615ac11ec549044f078c3ab8b8e822f2e9c011806f1002200c3a3874510663b6c3e18fd3060a03c66858902812b2e9c011809501e2283442690370ce6002c71440f197322e240308bb309c6) (ReplayFast.packedGroup 6 0x32ac65d848917362ed4220843d0eaa2ea43eb87a310fa0c164348de485072ebc1698bb3012a1b146ea87510eb62e6c5da8d5f20610a0604a8a13142228345038baf17622ecc5da82d31a4a14b42578cab194e32ec5cd8b890cb22e420a3c6150c9a3cc40118147050223445088785141a281c5d8800b17662ed41698dd5080234945d3856711ce100c7d68e3e85030a240a38f310c2a184c30580ab0c9a0a0c14087a90f3e29d40058a831a462eac16283051766078c5c48edf1da23c54537885506161fd41398ba90cc2087c1e2830d063a2994082892b12b63c3434c8f26863b2e944bf8710861b00245c18b870da2298436c86d686170c143268f310c2a0a24140879f14ea0a0c055800b0c262ecc0f18b891e2a29bc42a8ed114723b7c54187a90c1620042cf8b8712a6255434c892b0cc6041436c897f14ca1c42182c14705121934798861505021e7c0058a831a462eac16290430506008c0558849106a21345d68f03045a0b3478f892d12562e64025899b078e1a244ce814d00820ae2166c7f504e62ea410f84088513114c2888bb085031de45cc8773174a233c3bf8283028e193430a8f310046184c0558edf005a078c20580f502962ecc6a58bb1109221345d68d231e060b3c5d5822d009619ec69b87f504e60a045d44283828e3cc430a86130c9a211c5598a7d17661e7c0f188cf1dbd051e79886150c26183430580ab0c9a20042cf8b87175e284c6da8847174e2ecc77e81e308023b7c7688bb1141e3c8c4678e39001e04143d481c11472254c53281eb14fe1a6433186d90eaa1c445da8a8713d212fc46b850906f639aa011c0cf01a2008c3cf8a13175d03fe3278e8080df02540378ba701fe08644288eec80df000404a8f31004601bc5c18b7f028e283439c817d0f52034c00584d7175e34a461e8453108e18cc448889d111a39fc10886170c3616a42fa8b890bfa103450542118b3e208c5cd41478b3e0254798802300ce014c02d806f10022ecc77e8401081a2ec45c48a110e6a16a43cf87a91b4e3b440698217042212045d78a0f1e46003c4968b99128204dc34c814717222e2c32f8755209a04aa10cc0951e62008c034806f0b5603fc4ec8baf01a605f45d981e317121cd45ed8dd51c722ed45d8836b0baa239c7b487af1756097c2b382271c7d078e2058411176105f65068e2881ff23ec77e4095804601a4030806f0b3e2e0c5bf8081174a02545d981af02fa2ec450880ff03c62ebc780800f0506033c10c8289176a1c7425f87a90a06148c1558e330b56210c6cd8f970c2e235446985ef15fa28b44468e7f1b590aae5d6882f1fe10a8e5d8880110062e9c47f8e310c922ea2141c081174a05f48248bb082fb02045d2817d20920a0c0be8081174a078c5d78f01012a2ecc07f81af00d2019c030821704320a245da84bf0a0615b428b852f0a92124c58e837308be3b5c5cc85bd20ce28f2144c1af004628440378081174a1c743d481e3175e003c7808095176603fc034806117062dfc3aa8c9d05122e6c75685f91462210c151428381022e940be81e3175e28440d7802300de077c5da832d17221c7473e41e381a641220efcfbf1f7a252475e417d835e02540408ba5004601bc2cf800b02fa34ec0ef8bb503c610ec7de84371f02239c1a785db0ba62e9c5d7810b01a217fc38e88050c3e17cc42a41e380de02045d281af001605f40ef8bb5004634ec5cd806900ce12242b5871d0f3e375450981e31c922eba0efca07191505f600581af01022e94011806f172205f421c8bb50e3a2f6a0becb91001606bc04a8bb301022e94034806700de05f45038a13176a2ebc24484bf06d60d142b5852f0a06152439381e71ba905f65c881af01022e94011806f0f3e1c6c38b86f30e422e6c0ef817c835f025403480611002200c00685d10b86172c36686c50d922ec45c88903080e06a45dc84a7095e129419c810b043e38c412e87450e8e1f2c10f806900b627644198baf175a26741168287074e03c65a68ee0812b02045d2802300d2018402d806f00122e0c5c38a0d0e3e25d404a80f1175e034c71c8e290e361e8c67b8bb1001a17442e586c50ce619d44ce8b9102161c4c27686d1094e12940d48339043e38c4747884d15de185c36d86d6835310f421c841281e302045d289750e3e2834011806900a601840378b8316fe1d1c3a282ab108e1eec7cb80f117621b3471c8f01001e1ea40698217045a3d646948c3d1a5638cc31987fb113a227c64e855d058239fc3138bb5055e2e6c39e84cd06f615344968575140103c604a884701022e944ba871f141a008c02d806f01e2034c714871b0f4633dc2e886c5171219d430b8b910e261b6c276832d1736126c0cec1df177d03c64238ba512ea1c7c506802300de20040048b8316fe03c40058b1309ae2cf43668fe71d5a26d43d487fb113a327459c80fd9cfe25aa078c847174a25d438f8a0d1c521c6c3d18cf7001a174433a8d290c2e1c4c319880d0db6173a04ac081174a1c7c011806900c201bc06880cf175e38e480382ab17621b143398647066e2e4411684ed065a129419c821f04b902060408739012a2ec43668a110102008c030806f176606bc07f80f1175e034c37987a117361c7439a84b1171206740d480fd0a2e3dbc7608b91173224ac35e86c10d2a1ac20d4c7ab0e8e))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x75c5da81479216070a06cca8914ea027c53b80ab10aa2e9c0488037176e13740f981a114ca1854309800110062e1c14481e308023e7476f8bb10ce2061c7448eff0b162a047c7409f801200dc5db880314ca2a2465184dd03e6068406786150c26182c0558b8500062e043d58747175a20bc419881b175e2e9c53d82cf074637242cb852d077e3cc414481e307ee0ff42bf857b0a123e7420e84b9098a062c1ee8a610396058a01bc6150c1602ac3268147012a0bdc0058a830d9a410c50882f5006e07c449581f7175a20bc4198ba7013e38c45d480d90fea14b44ab841312162ed20fbc2f70016193430a81f107ae1de4495803714ca0bd45d98a110d9a2a0c5478a750156215c401800914ee138c4c389fb14021cf45458007138a3c444e4889d12ae1fe442a41f185ee00dc53282f5176607040059043028e02545cc81f103ee2e2476080f5032209845d6809109c6061a130c1c120862e647608269076e07c40a680ab105e20cc7828baf174e0b0c6a082bc83ef0bdc5cc814d006e299408282f517660704005904314ea051c04a86150c1602ac3268a3f1e2a365c18982c30096025c4178a77175e027c7188ba90fea036429682610cc201044ce40d997522ecc0e0800b14221b345c18b7f0f561d1c5188c7d1cce2e6c5da881b0eaa427c43e88a31bcd027e17b82f5176620bc5d78a770382051c04a860b01561eac3a385230786399c1ab8a7b1035025e1618bb3175a08b4719809109c60994291832f064236a41758506806f2e9404f80d92042185417b800b0d9a28443268ba50ee61ea40558147012a410c17a809f1e2a29bc53a8313058607bc5da875517361d6c5c881eb0096053403d82c31766070465585210a26148c130821b014e3a9c719803703ee025a0f7cbb3038231f4291852d1c660aac6928bae81b30bdc04f8a3f0c2a002c3668a110c9a2e943b987a90c26182c38a830d0d09027e17b861500161b34508864d174a1dcc3d481eb05ea2ecc0e0904314ea051c04a860b01562e14001800116fa200c5c0800917062e1c5c48157063a2e6407c87150e1a1b445308a8712fe1b5c5d687510eaa2e445da84bf18fa395c290856d0a52145c29580c101ee086c82281ef03ee036405e82d506ca32942a6809f06b60c8a18ec61505ee002c3668a110c9a2e943b987a91506182c42b8b7f170e24ac52c831d0e2a1af436086d10d62294434a8690863b0bdc17a8bb300161b34541892b07a62ebc5c481570c2a284432687730f5207ac0e09043028e02ac51d8d3f1cae087425f84c51c6e2ed46f68b9a85eb0bdc0058a1120861b340a380950c2a182c055864d00122e0c5c38847106a21345448baf175a2e9c16782f5174a25d43b987110e1a1ea43688a610dae1b744db88ef0cea351477f42f58156051c04a82f70016410c4268ba7106a2eb41668847175e3c0c50886cd15062a3c53282f5173224ac3bc8eff12aa3a0c5398993096222dc2da86bc85eb02ac0a3809505ee002c423884d106a2eb417a81a114ca410c30a861314b23b040828a3f1b3d0bd60d08ba7175e0b3c821811d076e09a46d483a105ea094a17bc147012a1854309860b01561934140841f17320bdc4238835109a2ebc5d68ba7059e00bc18e8091068204141c286c91baa11dc5da836b080a12bc2164405975e0254140841f17322e9c0178091070a1b246ea8477176a0dac3cf82cf17062dfc7a283a9078638cc7188bab1e7e2ea445287ad1bca18bc20244778d2e2e6c03d8199014e04742034405870a1b246ea8ba7005e0a0420f8b99012a10142308bb50d2e101c0cc8b9a88c32ebc4ce8ba7059e02545c18b7f0e921d147a283a9078638cc7188f3f1752132c3ed4405975e26745d382cf076e09a41d48e311e8a20b21c2cba7005e2ebc1678281083e2e6404a87490e8e2e240d28d7f023a0edc13484991b52391c71982531c622e6c5d582f517521eb41d48f45070a2ed42e1869686831934140841f1732412438d900717622e2400680710b86172c36281a51afe1e545c884990352123a18ec41f174a25d43b9871b21410bde3268615028e0a0420f8b990c26183430580ab1002200c18e8db5105e2e9c5d6802f080a2ec448282d1029e0bdc5d287730f3e00342e186c50c8e1e545c88e33065a129424742f7974e00bc5d98281083e2e6404a81ab09c6024417b8ec10e360d0220fc6550ef21e7a1a0cbb30356107c76042f789c606ac017811d0a2e09a41a0850705ee094a20fcbb303560a0436485050f3e147c3bf88cf1f991016306860b0c26185418e8db5174e00bc4178bad1766051c055864d1c723c048248e79058638cc5d285230356141218ecbb30c9a051c14080950c2a184c30580ab175e0c7471c86cd2086357482488cf1baa2e645d281ab080a10242098bb50eaa1d8c2038b9b023a145c0bd84c51d7e32ca209cbb30356410c5d78cb91a4a145c16282cf1eda2e9a204cbb3035614b41db840718fa2ed2203cec11002167c3ad875517222e6c5c581490d561a12202cbb3080614b46558cb917361d545da4403975e0b4c8388d2506de0da41bed09f17690c765d78bb3012a1eac3a38bb105a60a0c5c8815506160e8c8388d2506de0da45da8c2f17521f5c6db83891e122eb440d852f12fe399c0d58ba486172ec40aa8bb305022e0c5bf852d095e) (ReplayFast.packedGroup 6 0x3b3a172cbb1076e12bc6138b990cd219bc5c4815919f90b8e5d88baf175a1eac3a387750ede1bfc5cc86751036309c22d814f0cda22ac24e8055026d02de5d98bb108022ebc16780d1175a2e943d587471dbe0714282898310361c34455876f06ae2e6404fc4af184d01e65d68833174e00bc41a8bb3105e2ebc0688013174a1854309860d0c1602ac3268b8316fe1eac3a386cd013e02dc5da8a1d00f22a142628b9b0eaa1ea437686f50df2206c53d835707860aac71882e19752427c434887d1c290aae14481e31dbd01e65d686cd013e02dc5da8a1d150620d45d981c1105e2ebc4198ba7059e00dc5db80d11052004c5d286150c26182c0558b8500062df45c087ab0e8e140c284828903c60fdc1fe8a8709a6292c7688edf17123de440d8ba914762e6453d8369043e05340fc847306ae37c41dd807900f625c47838b9a816f20d45d981c1105e2ebc4198ba7059e00dc5db80d100262e9430a86130c1602ac25f8d2518fa14241e0828903c62a1c7688b891ef21ff4836409f975a20bc5d78833174e0b3c0178835176600dc5db80d11052004c5d2860b01562e140018b810f561d1c04f8bb5097e0dac692856707920f0c05b8c7d1c62094c12a850d01462ea4111898307e6134c17f87f51036037c48981e78aa214d42998d68816f2eb44178baf10662e9c16780d1106a2ecc01b8bb7013e2ed469283b90ace00244148801097e25bc366802f00262e9430a86130c1a182c055864d0512078c20083f707fa2e247688edf0cd22e6405b8b9b203e197c5c8814903ba1d2c0f38753138e38fc66e869b04c32e645d78bb506d62edc42b88030e921eac3a3874517521fd448989590fae1f6406f89311276220c02085bd1c3221620eed0650f4d072e2b78571026d037e5d48baf176a0dac3a487450fae1f643fd85b1110502de5d782cf01a22ecc5da8d250792159c1b584bf175a2e140018b810f561d1c03d81bb177a0bfc25d8509043e260c5d4881b016e2e440ee84c119ba10c46b440b78fea00045bf80df140601345a4409f8d9a20d45d98833174e1854309864d1002167c6ac8db10eaa2e6c5c58cab081e01de0f18b88802700dc5db86150c1602ac326809f00262ecc0d584dd00ee2eb44178833175e2e9c16780b70a5a14142848401097e13140e58bb0816f2ecc5db8baf01a22eb440180090f561d1c1ac8d25074222ac5da836f06d2206c57b87d7213e2ea4651891906721c1c5ed4077806e2edc0098bb309ba06ac30a86130c1a182c05580b7175e36d45d3802f00ee0b4420085050a4614bc7bf8e311c660fbc1028bc1092108167928eff1e1e124a03bc60d0c16184c30a80b7175e36d45d3802f105e024401b8bb700262ecc26e81ab013e02ac3268bb10d9a3ae451382071c4e01dc1024147828e2ea2102cbaf1762003c5138ba717662edc5c18b7f0a0a148c1028e3107260e5c5d48bab11ae3b8443188730b72189a03bcbb10d9a0a240f18e891dbe1ad403b42059762003c3668ba7176e1d243a3859b0a4614ac2bd831f126208b47448bab08a61fb43f48e31117607de2de8ed6816f00dc5db8013176613740d5809f0c2a184c055864d01a20e0c05b8bb1022e0b3c0fb8359075a23340ffc36906d60df20fbd043176606ac1d9852d1b52142403d84bf03972e6c7ec8bb4822f2ecc5d38f1510862e240f185051b9214b483f836f074d02de01b8bb70706004c5d980d1012213740d586150c2602ac16980b7174e045c4198843067a3a846e48b890a5a0f141e582890a120c8c44384c505ca0b845d48c29173902de16980d1012206ac30a86130c1a182c055802f080214146e485130a4614ac6da882f1b52094c17383228027027c01b8bb70c2a184c055864d108e20d44268baf175a2e9c1678383012213cc0178013034a06645c48b9b0d921a5c5da836b1c86165c1e283cb095e3ce45d580b717623b9c6718b990b7603643d68def17822e440b3c155091903665c48ba7175e0b3c5d48653043e0a246148b9c816f2e247078d9f1dfe01de3808104802721345d3802f006e2edc41a8bad09e602444238baf07060b3c068809f0c2a184c055864d170a000c5be8b811e9a0e8c1198235045a165c1d983bf07860f2c6d4832300f201dc03d82e705aa0b5c0098b9b04a63cc434b8bb502ce15fc2bd80d9083a14dc5348d65017a0fec05b83b5008e11e20b3cb8500062df45c081ff040a02f206cc289176e000c5be857f0af606240c3841d1f3a0ffc03a409f806e2edc0558b8500062df45c080cf14ca06840f9809f1766211c41a884d175e2eb45d382cf07060244279802f1e9a0e8c11a859707660efc2bf8da90312072c25b807900f629840b38162813f00dc5db81f30342299406786150c2602ac54484dd013e29dc04880d9108629bc5d78383022e07dc14481e320d23e740398187077e105a0fbc0910342033c2828dc90a2614ac29680651b520c8c17183a6822f200440186cd0d923cc408b40d9813e024401b8bb709ba06845328ba7005e036432a86c91e622e640f8ccd7171103665d3802f151229d404f8a77015621540488037176e13740f981a114ca033c30a86130c1a036428285210a26145c28f85231b52354c0c48e3100f628ec5308b9b0316055c51f810f043628e40f586f083172ea440088031dbe14ec4828b911b2a))) ((.seq (ReplayFast.packedGroup 6 0x2ac0ee833d8ff20b320eec2cf011a2ecc01b8bb700f20e0c06882f509b62f346158bd1020e184c05b9043179e1b340098ba50c2a183430580ab0c9a2e1440080030002167c5be8b810e920c845da84bf06d60eb42cb83c90a5a0ee46c88c870a122e2476f8ed109020c341fb83fd038206ec05080a31e5e2e2c5cc8bd51722197c0a4814117c214cc298853517de0f645fc8c0103ba09e419e82250482359402183ae867b0dac3a48745172630144028c0d17e230420eec21f0d362e4c40381dc86430b3c3668a1d1496254c5d4890f121a0da410f8b91075a0c7601f83c5050d0c4e1798252856b1b3434b8b9b1ab22e445d38a2320862e0c5bf847320ae114c47784cb1712427c75b8ce6811b02ac05b9043109a2e9c03c8847175e034416682cf006e2edc1c181070d9a2e140018b7d17020e8c2b383c3011a24c478f8f1308a6194c6a283e904a609545d48eff044a088c119890b12262e645da846706d633ac6b2408d909a2e9c4238baf059e00dc5db80790706034405583a307960f0c1e385970ace02dc82182cd144620fc41a81070d9a004c5d286150c2619345c2800316fa2e040468b991dfe1dbc67b8d45045a1ea45448a730512096475182b51336254c186822507c6011406183f91aca26dc21184f50b0502364268ba7108e2ebc1678037176e01e41c180d101560e8c1e18597016e410c1668a23020e1b340098ba50c2a182c5c2800300022df44018b8117062dfc5c3813d0afa15ec4be84e9011a13bc3298d4507d2094c5d48eff044a088c6b28533176a0d5484f8a4b0b6221a44778e15171203e4386408d80262e9401b8bb7109a2e9c4238baf059e01e41c180d101560e8c2cb80b7027a15ec4be8c970ace410c1668a23107e041c36686150512254c04689b7029a030c5a2413d83f20824707408d820e02dc03c884d174e00dc5db8847175e0e0c16780d101560e8c1e38e7b0d9a288c1448b9f20860b344a983bb0b2e159c41f8013174a1854309864d09fa0fb44be89b701862d143d4820b0afa04f41ff808c8187200400489cf176a0dac77484cf0a921d5c4b5408d909a2e9c4238baf059e00dc5db80790706034405583a3078202dc8218013174a18543058b85000600045be8803170200245c18b87147e06f407c821b0e1a1c3c3b8876914c21b5c4b18bb503b23a2c0468d5b008e030a09ec6cd0c9a20042cf8b891dbe3b442408137009a175c34e8b8b12c61b8c4b48bb5168a0dac77487fd0a91041e05b90430d9a01e40098ba5006e2edc30a8613015620042cf800915063edc55381071732053c09e8847109a2b0c5118b451c1e2ebc04f877507060b4c2cb83c3095e15f40e68d0912fa13a417b8289081626dc7688ac10dc6420c4b542f7974e2e140018b7d1702124c1f48253083637da09ecaa71f6e2ab482180ab1766136c20a813d175e2154068838305a6372454b81c51e2a2e2209ec6150c26183430580ab1b6a0bac5d385230a5e0b4471883ef0925041e05b8aa700f22ab454186cd00262e9430a8613015619343a387450ede33dc75c8e0f129a254442a8a970f8902de03c8013174a00dc5db86150c2602ac3268b8500062df45c08bb1016e2ecc423884d175e027c5d3838305a6165c1db83c3095e00bc09e84f51322264c0e682f71732195467b815b061a102c51f81bd07d2094c12a9067022208941198106861b2e243348ede85ef2ec45db8c2708b63cc42bd81f90f3d07365db87750ede1f2209ec0b7176621345d3802f015600dc5db80791762211c04f84af07760f1c2cb8baf05a60e0c068883500262e9430a86130c1619345c288570006200c1868f3105120fec20583f505ee1dd43b787711732116c0a78df51cf624f4195857b1dce106c2748545027a120476f413d9732053c5db845b0e921d1c5f4813d0fda073445a80bb000e150a186c4af07862ec45d782d307062e9c5d287490e8e351472a8c2717562ea45cc85bb0f5a19547bc85d70fd22e24020845d02b201541d842f78026182c5d286150e2202ac01b8bb700f22ec405b8bb3108e027c25783c7175e0b4c1c1884d174e184c3268f310512102c5c48ed11ef2408c5cc814f1bea39ec7738bb514322f6c18687a8816f2ec403c8013174a00dc5db86150c26182c055864d05ea02dc79881e3080208a41558b8909022e9c03987f70f5e3de404f8bab17320eec2578be908b2053c0fc820911d20b965ed8bb4816f00dc03c82f517622edc0098ba50c2a182c05580b705d62ebc04f82d3095e309c5cc876f1ef21c345c4802d05c90bd65db84db100600244cc881313150bae30a86130c1a182c6da8847174e0cfc64381c120662ed205bcbb1006e2edc03c84db00262e9430a86130c1a182c05588030012148c296852f013e36d44178847174e262c01782d11c62309c1f78b9909123de40ac8b88813f2ebc06882d31d4101e601b8bb701562eb441a882f10662ecc5d78ba701a20b3c03c852d0a5e34941d08e69176a0dbc1b48bab0fae2bdc5d4909f0f5a24645c88bb1045205542444079975a20bc5d78833174e0b3c41a8bb3006e2edc06880130c2a184c30580ab0c9a200440180791762100448280b7001a172c32a899d1732027c1d040b797662ec42008baf059e00bc0688bad174a1eac3a380b705c60b941ac8d2511562ed440d8bdb09be) ((.seq (ReplayFast.packedGroup 6 0xc5be8803170200242bd857d09d223846b28be50a6614fc6a48bb518ee0306434909e816f343c6e640378e3a004c3268351006e25e45358a89011a02dc7e990431446383c54c8cf70eea2e6408b80d1059e0b34060411797062dfc6b88bae820f004c7e98a991446410c0468a8906a219345c18b7f020e03041678d2d175d041e007827307b62eba060ca23011a2a24009864d17062dfc0608abb1a5903060098fd31532288c561808d15122b1c1a8864d175e034420b85670b2e325c49882b512ae2ed455f8e3e816f0234544801312f20d4438e864d17623dc47b380ab184e2e643b78cf71a2e2f6c4d18baf013e2ed4424836b0ace0f0c25f802f153220ea055c0131ece3dc40468a8906a219345c18b7f095e129404f8f97157628940178f7f1a5902361a88013001a01c42e586550d9a1b147988edb17322ec45c8802f1532116c7b881a9091601e619c8077894a38c201bc35100263ffc01b86550d9a1b247988b9917622e247b881c51a3d00de1a880131ffe1c743268b8316fe00dc3cb8767176a12fc113807700f23f4c8218a27175e0344167836b1a4a159c2968cdd1c7e153428481190a1a3ba429c81bb17123d9c1448781173616a433487530e961d447688b9917221b840a483710c422ea43eb82610bde219a03ccbb5097e2ec45148f69069e0e74735850c80ef004c326904905023d9c5d840378e3a193401b8a8f1b4100de1a880131ffe1c7432688010b3e00dc5d685f300ee2ed43b1875b0eaa2e445c58b9b098a06ec046851d00f2330c5d880d71ed23dc45c48d1f0b522c1c5cc408d9ffe142203cd0431fa62e6c262807b06a2167c28e85231986035c5c485a9081e188405685d91c62427a03bc037175a004c3d587470be620747eb83511ffe1c7432684bf00ee01e428685090f020704802407980263f4c11385f30e3a19345c18b7f0ada166c2968079011a2ebc7f3800f19120dec26589d70c6608442a4862114fe3f444a9408d81a20b3c4558dd080f31c743268a83155e07343cf40779ffe1c743268bb11ed23dc4642852f184e2e6467b815b1fe900de0098fff006e2ec47b48f7100ee2ebc03c8bb5073a12fc643834f0ada08f203ccbb10eb61d545c88b9b02aa0cb426281bb19e901de5d8835101a20e0c1a08bb50eb61d545c88b9b02aa13140dd8cf5065a372201bc0131ffe1c743268fd3006e2ebc068838306ae165c2968077051210343c08b890cd22e64239857b03f208243cf4077867e321c1ad8bb4806f004c7ff871d0c9a2e0c5bf800f00ee00dc5328a671a5901de00780131fa60d44326835b028e1d5410f8b9b00f6131403b8d791b56344417c407780263f4c0a3821f001e0d440688383156a2a94190836908a6381a01bc0131fa60d4438e864d176a00dc0688383059e29f41b5834119ee1e7c1d6828917321dd42cb8dc4806f2ed425f800f00263f4c1a88fff0e3a19345c2880116fa200c5c0800917062dfc3a48745170e3f9c69688d51fd60dec3198a75150629dc53781c103d61fec4c58509110215b45388cdd0a9a15242998913079a254c4ab87d91a92114c49885b31b9e23fc5c881f903f603045cc86c70c723de2009c64d17062dfc3058615006e2edc0098ba500f202dc3668107011a2ecc17a8117175e289c00782eb00ee0e4c1cb8bab1dc2235c2dc80ab0c66048c4318e150c4e1b443884123976a003c82186150c26215c4008ba903ba0a240f189531da23ba434c891e815700dc5db80b70e8e01e403b839707261d245d587ed1262045c5d7800f1dc2013477f8b99072a0e440468bb305d62ed425f8a2709b61b340098ba50c2a02ac3268b8516fa2e043d4879d0eea033c0e0814d0a1214842cd851b0436032c195813903ae0764092853314a2048a03bc009022e2ebc41c880105d602345d98bb5097e25bc01b8bb7016e289c306860b0c2618546da807909b61b340098ba50156193440180770f521e743ba876f019e07045cc8509029a14842cd821b0af6076c239845311fd01de01b8bb7011a2ecc1758bb5097e045c5d7807905ea136c05b90430d9a004c5d286150c26182c055864d00122e0c5c383d31d721c3438880cf038207ac3688a610a121b5c29085170ea22e440a9821b03f22e647bc807720cd0f4e01b8bb7011a2ecc1758bb5097e183430586130c2a045c5d78db5174e02dc0078a27107201e426d8013174a02ac32687750ede1dc45cc83d311760dec3199057201215ec43185950b362ea4284821f01460be21e9cbb5175e2e0c5bf88d720fa1b3c73f87590c5e1d845cd8b911dae01ec223821f06e6158a175c615022e2ebc05b800f144e01e401b8bb70d9a004c5d2864d05d60df65d78393072e2eac46b8ee110ca21dc2dc900920ed0bae05b8117175e051c3268615011a2ecc1ad860d0c16184c6da8ba7001e289c03c8037176e136c08390430d9a004c5d280ab1002167c0ee828903c60aac42d8d551da224c45c587551b9637b43d48a630af61bd42cd86ed098e14220eec60d0c16184c30a8db5174e02ac71582ea822f01e401b8bb7011a2ecc26d80b720861854055864d01a20e0c0ee8453022e0b3c3de8341176a0d6c19f8dc90a46233472a909e86b707040dd8fda86830e0c1b58dff190d045e0688bb30c2602ac78a901d022d077605b861308da034405b904300f2) (ReplayFast.packedGroup 6 0x6f410d90451472075c3548b9087c7215c5bf8b8714a21a3a1e9cbb3038231f20b3c0b5176a004c5d78f97059200dc38e864d069e0d6c0b3839107a61e9c3d180710d9228940e18b89176614bc65343d3869e0dcc0098f97043e0b241a68a6f14e2056c74981c287233cc47b48a250f510d6e5d780130c9a1b345138a83022d059e3b78b9908b6053c3ba8bb5069e0dcc0098f97043e0b241a6802f006e1c7442b88011d3a129c24e84a502ce0cdc7188a91124a30a41438b910082013c36286a314a604e219bcf310ca23da20b3c4a709562ed41b9821f05920d3442b880114ea29bc538878b1a263a4c4928c29050e2e6c2058b9100823d3c5c440b580262ebc7cb82c9069a00dc38e864d02ce29bc15a8337151a02d219bcbb1175e023c50f821f05921ea473e800d0b9619547988b911b5606a45cc8e93184d02d632680130e3a00dc0b382b51762056c5478baf143e3e5c1a687ab0e8e1dd43b787710ed22e640e3845b11b2234c53d85cd0f620cdc05a86230c7622c430185e114ee20745cd8979150e06cc5d98f691b9d0cde3b78b991756012c3b88baf0ed2071c5d88a1f17062dfc70a8ddb1996276c5d683df1ce612a424642b5975e287c38e864d17062dfc3668fe70c9633b43d44167975e287c3ce87a3001a1dc43b481c711a5023e3f98cc6806f059c0098037176625e43268baf144a3fac7cb808f17623dc438e88571002200c5c18b7f0e921d1415a8ba907de1fcc4698cc710ea2ed4113833717220ce4491815504e634b43ec856b0936002c53780410b8e152409584cf147226bc686851112023b4c51f872517310cde5da8227175e2ec45c18b7f0d8a1d446968b9b02b613347c681c2856b004c5d78f9717623dc419b821f056a2e443a8875b0eba2e6c5da839d00f60d3c26685490ac6157c2b58a9d0386017474742b580262ebc7cb821f005e2ecc5128bb11ee20cdc400859f17062dfc0aa843d056a1d8c3a7875f0eb61d545cd8b8b06b6349c2468bab19923b621adc03f087a2ebc253849b094a1e4c5df8d290ba600347bf82891da10ad65d8843d02aa004c7cb821f005e2ecc5128f71176a0e7411381c30ad6129c25285491852133c54889af0a2238c20e1cbb10e921d1c693848d1d3a3dda0b3c013011e2ec47b88037176625e419b80d10706070c5da822706d60eb42b384af056a10dc7248e9d1f4e2e6c5cc8b890ea219543b78b912046059a15ac08f176203440098f71006e2ecc4bc83370706070c5da836b075a12bc1e183c70ace089c38e87490e8a2ea47cd802f04e62e4436287510b662e6c4ea8e490fb2239c77385d3175608b47198ccd0512102c1868b9884e72ec43a4874702aa10e46938e9d091a2eac5cc845d0b76405a0e1c08f1762004c01b8bb312f20e0c0688f71066e1c7450c875b0eaa2e445cd807b04e614441758ba91f36004c01b8bb312f20cdc0478bb11ee203441c1875b17221c7450c8755173601ec139851105d62ea40aa864d056a26d468689750386246478483390b3212bc0e6809f14fa1e7a0e1cba917621d6c5c8815501a21d243a381c30fae0d5c43484af1e22309c758848b17322eac22e901885d7055421e83691fda122215acbb102aa25844e889cf12ca1f5c10f843d06d20be4255848884e72ecc42489af10f627444e789650fae087c1b482f907920eb20ffd099135d07168218337001e17ec19e408f806e2ecc51186cd00263f4c4bc83370e3a19345c2880100062df45c0800917062dfc0e28baf1fce3fac7568117001e29e431987fb14ea2a3c5418a7703d607fc1448d0f1d1226bc4a98931150a274453f896b176a15243a587511cfe1b942aa85610aca16746648b910c7218842c18bab0b5214c42998e73011e2e2402783f9196d07fe0098fd30c9a1c7401b8bb314461b340e2811714de07ac5418a751fce18cc53c8baf001e3ab48218979066e20040048b8316fe07fc4d78953150a274453f896b176a15243a5855d19920ad20ffc0131fa6193438e80371766288c36681c5022e29bc0f58a8f019e3f9c5d78ead0ff618cc4bc8feb20860cdc4778b8902ae06f40ff813d043608741388273056b2eac1618e3284e72e245c18b7f1132332473f874d1736339c5c841ff91de2e240de815700263f4c537878912f229dc53290430d9a0cdc38e885700122e0c5bf8b8717323bfc11682c314e6350c4588a3b0c4a18e431f87150d86298452886d70ea21a420e2d04300263f4c01b8bb312f20cdc068833d038a07ac06880131fa60b3c01b8bb312f20cdc1c181f7075a159c1e090430e3a1d1c3a28f59038a29d45418a7d03ba114c4778d4517123bfc0ab81bd173204f410d41dd9766288c36689af0186254a0e2c7450e8e004c7ac80d11fa60b3c4bc8337070607dc1d685971446410c38e864d2092383c67b87750ee22e640e281dd051202da0fbc36f03fd07763668e2707060b3c5c280010b3e2df45c08b8316fe1d243a38b870b2e0f0c71883e91c66094c12a8bab044a088c1198a05166a31946358c71024624c482b87e9099607da0e2c6cd1446389c1c182cf01a2410c19b8b850002167c5be8b8117062dfc3a487470e8a2e1c1ab8597078602dc22986531a8a0fa4129825517522eac11282230466281459a8c6518d631c409181259262415c3f484cb2121048e5d48b851002))))))))))) ((.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x3ad2130c779040e358205ac01300f23da47b38289006e2e941ad8ab51dfe2a0c7db8ac5144603440fb83871742383c4d8859714da374a03cc01305123bb41a68037174a2ec477f8079144e28745118baf176a2ecc06881f7174212fc26e81ab1fc101e601b8ba5051201e45c485a90caa1a0433580af00263bb45d88eff05860d34017864d170a000c5be8b81016a03440fb838704c20ea42b38597078a0ef41e1830d09ba0fdc1fe81ab06ae25544ae87f50ff22ea410f844904b23c341478231007e00e413a8b91173a359432d865d00f613140ae817286af3bfc1c381f70caa2e940008b87125624c431a8d6103e61e7a130cbb10c9a00045c38a7d1d1218d475c40b597621954326800116fe2e1c5d78fe71d12003c31a86b912a61ea42eb80410fa2168203ccbb100260a247768655006e2e944018009081a0fe41ff8bb3144626c44d784f700f202d42b3859707860c345d782611e462612186c037174a2ec45d98a23002626c427b8eed1dfe0b0c1a6802f01a207dc1c3830d151e07cc537857b126211c44ae87f514fe2ea410f8c2504b10c365d88eff070e00dc5d28bb31446004c4d884f7135e1954326879d083e383c103812312ba24c42bd412383ee273c5da8ee9099e08f205ac0131dda2ec477f82c3069a195432680b5006e2e9427b8eff100600240678a8f130a09841c3812284c31954009864d0b3e2e0c5bf8baf1d5a3f9c44488150c42021c31685d91d7632243d44079806e2e9427b8bb11446004c7768eff05860d3432a864d170a000c5be8803170200243d587470ba618144a984711e3e278c4c280790b3a165c05a80cf03e62a1453f8a77103e29ec0dd8baf1fce224c53c89cd176a15242a881d91d16022c02484948377033c091ca7d06ad02d608b80d103ee0e1c1d6407994463bfc32a8037174a004c32680791c1e045c10383870af501e601b8ba500261eac3a381f314ee207c53d89f6806f004c38e807902463cc41448eed006e2e640508f5b081a2ec45118bb281432e242d4830c806f02d401b871d0c9a028452c8452816b048c05a8079068e0344009840517620d645128f68814302d4009812305123bb41678079078e12bc0508bb1029e116c6fa8f6912f228641c18e7b1dce2ed2050c3bb077214b41e48567016a004c09182891dda0b3c0178f3100f20d1c06880370e3a19345c2800316fa2e045c18b7f144e28740fb8a2314222ed45d98f69097e3ffc1fb83fd081a1e042848b890cda07040dd80a1014616a420787a71736197c32d87750ee21da437e8b91138e18840a485e70bc22e4c70a8225043e02ec1308ceb0aa2337c4b88e8b0ae6011c1da4123816a01e41a380370e3a004c3268123086e14b42578453173212ec50e8a23176a2ecc25f8fff0a1912ee5d88f710825114e32a8bc4886f02d403c834701a2004c2028bb11ee20d645128a1f11922ecc5da83411fad10167e98a270809048e05a834701a2004c53e812306b22ec47e9840583ee0b3c1d043599ee21012091c0790f361e3c009852d076e12bc0918bb102b635b45d58f710826122c1ac8b9908ba408c77685bb171200bc2db86bc86b32ec46b68bab1002200c3a4874708262e64245845d204624042dd87af0fd1048e50e8a2307a62ed203cc0b5068e034401b871d0026193403c84371732048c039800d0f3a2a3c0fc835907060e8c2cb84af08da0a2420981c51fa5104e6138bb086b302d432680370e3a048c006879d0f5201cc03c834700261eac3a38bad12f23f5c2f98bb3115620747ff835903821bfc2968452824701e405a834701a200dc38e80130c9a1eac3a388eb059e104c36681f70f3a1ea41d0852d02462eb44bc85f3176620747ff81c10dfe114e3c08504824702d4068801311d60b3c03c8347082607dc32680370e3a1b343ce83a10786165c2b387a90ed21dc421b8b9903f22a0c5378a8f005e2e1400180010b3e2df45c08b8316fe2e1c1c1846d08a60fa4329825304aa2ea411282230466281459a8c6518d631c4091893108ce255c6b2890b14fe11de6758bb488db0e0c23980b7192e2eca209c0b5002623ac167864d0e3a00dc21b8b9900f22ec42028597095e104c1c1814f1bea309c7de8f3105123da45da87a91a1e2c840e644378caa1dbc3d44413802602d403c84050b2e0d1c06880370e3a19345d689791fe23f5c5d98f6911563ffc0e68dc903821e8a202c34701a2027c82383a287db2ec403885cb1e6212244ce8dc680f302d41a380370e3a004c3268f9714fa3d4401782cf0f3a00342e586cd0d921b147988bb117122e440d480791f4d02d601b871d002619345d78f97069a02d45d487f3011e2ed40de8bb1069e0fb451281670d8a0ce21f6cbb11ee22ecc7b48fff190a0f8e2978bc10921059e5d787f317062dfc0b341bd975e1fcc5c18b7f0d9a289c0b3c8d30f5221cc64a40b580262ebc7cb80370e3a19345c288570006200c3a482c9043e02d45da837302ce2ec43668ead144e003c08b8a7b11a61ea45478a710ff61dd43b79009173218c40de82891d12254c239893b0fc611246778a7301622eb42d48b89081a0fe41ff8bb3135e02dc267859d0b2215446758035051d06f638e86cd006e19343d4876f0ed20f8c5cc814d0eea29bc54780cf00260d340178e3104e2163c291826907a625e405b88ef1712) (ReplayFast.packedGroup 6 0x270a10ac0d1068e057400984ed05960ea4257808b0caa193410a8bb505d62e443ad879d061a0f445d8430d868e004c7e9904314de194a175c0d1068e057400984ed007e0b2c1a380d1061a0bac5d8430d81a20d1c16583a9078a3f4c821821f0ca62a44143421581a20d1c0ae801309da0b2c1d484af07860f142b383c10116195410a830d1722036401f853f17622a7c8528fd2861b19342a1875b151a1e7210ac0d1068e057400984ed05960ea4257852d0116195432682270f3a0f4c5448215061a2a0c244430d81a20d1c0ae801309da0b2c1d483c30b2e159c5d8830d1fa6410c29c45438596034401b8ba50026193471f85491c922ecc2678b9b135e1d443ce81a103e63a5410d8bb100c63f4c4768e548a7f03441a3815d002613b416583a9095e0f0c2cb85670116195432680d903ae2ec471f8fd320862ecc186853991da194a28ec01301a20d1c0ae84ed011619543268b8500062df45c08ba9135a1f5c7cd8efb005e0ea42b38597078612bc2778bb50a222ec477f8fc31dd22e4467581d71c7e15242a58bb3061a132429988ed04a609547538225045e35920ebc22703ae1e72289cbb1005e0d1c5c2800316fa2e04234846508e2130447682531d4e37da288c4ef176a1f5c5d487490e8a3e0406c8b910b6624443ed84910f5a3bc2277c7d715ee427c1ef8b911762055424444ed86de0da41b581f7175226b43eb8bb517623bec48b83df17220e8c0aa8e0082bb022c32a8037174a004c3268aa514fa1e743cf877702ba0dbc1b4836b175226b45da87f31e2228dc46e88891b1a18820aec037174a193432a808b14fa1e7c10387770f3a389c0098f97059e00bc7a88abd068e2e0c5bf80ed02ba22fc1c684ed1c6210ec76b8bab0c5e3322276c2cf068e03441e183ac88772e0c5bf8e311c663b5c5d6862f1b0505767cb802f1ea22af41a380d101e6057455c84f31fbd05761c382cf170a000c5be8b81075a165c1e1857b1c62094c753846908ca2ea411282231aca1fcc50b8de1176903ce5d587b10b763b82076c34701a22e9440180091766328c56a852d075a0e6c1c18fde81170d1c0688037174a004c401800901da022c7cb8abd144a287c46482cf1766328c5da83411fbd03b61a3836f06d20dac0fb8ba9135a1f5c5da8bb11df6245c1ef8a1917222ecc0aa8e5b15a9022e1a380d10caa00dc5d28013011613044838ec714322ec48388bb50ace165c1d983bd078612bc0768ba711ce23e47d38b8881db3b1c4838bb114322ed465d8b91141a0d1c5c2880100062df44018b81005e13b42198fbd08763b9c21588e7018a17345d5825304aa24040ac8ea7044a08bc7a780f31aca2e6c0e880ed02ba12f403d819902e513b65d88fa709222e2422c8bc111f22eac71884d78f5a2ea2260c34701a22ecc7e88ad51df6060e296907081170d1c0688037174a004c77682cf20e214b40458bb5143205fe56a8bb2811703441a380131dda0b3c83885670b2e14b41e184c1095e022c5c48159018a12247db8492818b3ef477389511b31022e068834700263bb416790710ace165c29683c3098212bc32a85a901163b440ac8a471fe63e9a045c5a900263bb416780d1068e41c425785670b2e14b41e184c101b22e441de83b3078200bc32a8037174a19345c288010006167c5be8b810f561d1c32d865d173601ec0cc84cd1dca05cc6d480a702de0a040bf8bad0116060c2fb822703c2188440f87a70bb222ac7c082610afe11547458223018913061a38037174a2ec41868a2315a9036665d81551f6e35ca03ccb99006e2e9400982891dda00bc1a680791ee23da41fd840b07ea2e242d480af016a03645128a19141a2ebc5da80d106d641c42b3859707660f141de84af03a2196c5c8843784e62ea410f8c2883a32ed41b580d1170a000c5be8b81173601ec0cc80e9099a05cc053816f18c605fc0ae808b030607840e88e8b06fe15fa06ccb99016a0a2403c840b171216a405786550d02004c7b48f67006e2e9432688010b3e26c427b80d9175e10dc1ce808f1b561ccc43c8ba90b9a1ec45c588d91756346c3ad8e7d14f627c422c81f302b62954356857b0d46166421f8d26886f03645d78037174a0a240098b9900f23da47b389b109ee26bc05a840b171216a432a86810cd602bc7b8864d086e2ed41a784cf09821ba437186e7173a1e743108155034207cc04d81c30942061a260cbb5173601ec0cc80e91f163e9221bcbaf006e2e94144801300f23da47b389b109ee26bc2058b890b5202bc776834d0c9a20042cf88030012023c399887b12ca2ea45cd8b8b043e01ec68d8e7d05f22a3c0f987770ed616544c281c719de23645d58a7b1bf503660098b9900f23d9c7b48289135e102c5c485a9015e195432688010b3e002420280d9154a29f455b879d0dc62e2c68d896a880b20042cf836f06d20dac5d487d7176a245c3998b8a81b32e6403c80d1006e2e9414480131ed23d9c4d884f7135e102c5c485a90caa1a047b88eed069a00bc326880300122e0c5bf87490e8e41c41e083c9078a0d5c5d585bb06b21de435a8777130a1f943f488a1102a1eb43d786211752021c61a821f14f62e242d48b990caa09847d580d90bc6134417c435981a21ea43cf81eb034207cc0ad821a86af034432a864d08b20e1c13087a90f3e07ac54781a103e6))) ((.seq (ReplayFast.packedGroup 6 0x3b7c0828a5f14b21adc3cf8bdb144a2ed45d780d106d60e842b3859707660ef425781d11bea295c21c8b9c811b0d1c1a687a480f3004c5d88f71005a01e47cb8f9b175e2ea40688369074212bc2094079805a004c03c84a5097501e6017807917661ce40ea802d1762116c0a780131ee200dc5d2820310ae200c3a487470826126424e808d19e203d45278ca9148237ac49e8bab1c62013426b87e8811b004c5d88f71005a104c2578037005e01e45d9873903aa04145d2864d10ae20045c18b7f171216a436486851dbe23e447e8e3104a62ea41128223011a06840cc80a3014a2e6c29d869717222ed421c89230fae0dec8388a250ca221ac43185a31a321882046c49d0932166401b8105176600b45d280130206010c04d8317013e0c32021c45b029e080c671857d09d613cc278808d0202010c0e5408d970a000c5be8b810e8e0232081cb890d922ecc39c85a90d0a00b401b8ba500261934400800915522a3c1408ea51baa27cc20389b5176a02ae2678c4e8137026c1cb809f871a142c5d7409b895e1664016845b029e00dc5d2820300261eac3a3809f175a208404d89730b01027e0098f710706027c7bf815c813712742508ba5170a000c5be8b810f561d1c18d881f0136061c0c48101020612dc046c23f1aca08ec212804b027101e60168bb108b6004c7b88037174a080c3d5874709ba06ac2098d1f0b32126439c808d14ba02ac563857b1d8204145d68ab10b5229346828ede805b00dc5d280131002200c3a48747173201e40d686110e721cac39a8bb317362e241a884dd098a00b40f185070a4614bc0bf8bb112063dc40ac8eed091635b422e8bab0b761fa4130c7ad0f5e38c45d4417f80f21cd45c4802d006e2e940d6872b17361ce45d9861103c60d4426e84c50a0e145c7b78b910a5a148c2948b9900263f4c77f82c302fe2ebc0688d5082ff004c7e984c506a2289c0078215043e38c454a8a9318b23f9a03ccb990caa00dc5d280130c9a2e140018b7d170201e40458baf1f2e00bc1a6817f17521fcc0478bb503aa3bfc51381171d5a3f9c1618399019e2a3c0d081f314de1fec53c88731d761ea40f5821517223654138855b0b1a094c12a8ea71bc20894111822f1aca10c4299854a842b2ea43a48745122223920eac01301162ebc0bf8ba90fe63e5c1a68655006e2e943268b8316fe2ec47b883ef02ba07544698d2d0ff621cc06781a103e6056c75d84890f52128c0f58e9483ab22f410a852f0a2105fe130801301162ebc7cb821f05920d340178655006e2e9432682cb1762289c00781171fce07cc5378a7106ee1fec71882710a4609a40ea805d02ae394c5c48449144205fa0eacba50342033c0098f97005e1954326821b03d61ea43bb876b1d76071c3168bb503aa2e6c17586f114721ff482242eb80122e0c5c38d4685970984009808b175e3e5c164834d005e195401b8ba50c9a1d243a3835b059629bc0ad8e31094a122c6b6845d1ee90b2e164834d005e2ebc5c18b7f05962e441968155091214bc25282151cb238c2165c2c9069a2ebc6e18bb5069e0b2c10a88c507c50b2e5d78dc3176a2e0c5bf879d1a5a089c3a887f70cfa3a42130c01301162ebc7cb821f05920d340178655006e2e943268ead01e62ec40ae87f70fe638c4291829b094a085446d83771d6201740ad8e8f0f390856512817e82bb004c5d78ead17623b647cb834d006e2e9432688d5187a287c5d98bb515aa0d3c759408b806e2e94009864d01a20d1c045815d042a0c34175836905960f441d483c107860d64475802f043e395412e8357175616ec1304357802623ac54d8037174a0c341a3880300121eac3a3874506ae08b45d88bad10423d64651435981a20bac1b4834702ba0b2c10a83d107520f0c1e08013006e2e94186808b0c9a1714130835717623f4c82187f91ca909861a380d10caa1d243a38bab1dfe1f945d8893904c20d621e8c2cb06d21d243a3838720e22eac77f83c3095e16ec3f68bb11dc224e424587af00c639545d342eb842a2ea41758387175616ec79e42eb97521474068834702ba004c7cd82cf09da0ea41e185970ace00dc5d28215061a022c32a864d07a23b645d88eff0fea24c4175851312ae1e744e9891308ed0f4606886550c9a09843cf8a8f1ebd0c363d5874709e613dc7ee42eb81a20d1c167801309da0ea41e183bf0b2e00bc01b8ba50f561d1c54781a103e629bc6a28bad1042207c27b809b0afe35840c484b70a2508560ae808b068e034432a8037174a004c3268b8316fe1eac3a3838d09da085426587fb14ea2a3c0f983a70b2e0bac5d48f9b005e0b3c537830d17623bfc3fa8a731a8a22cc45c85dd0be2220c40e87e109ee27dc4ab430d8026057410a8b8316fe022c326865509960bac5d48f9b059e0e341a380d109da0e9c25783c1151e1fec01b8ba50e921d141ac8a8302b61ddc75d8489116616c453f87ad0fb10bae1c683470026034427683a7095e0f0c5478a750ff61d243a382cb14e20c344428bb10bba056c459848b1ada16ec49c87e90f5e2e9c0178e54842b004c068834702ba0e34276808b006e2e9428e82cb07520f0410a82eb1762410c7e980d1068e13b43a387450ca61fe48008f5909810bae2248655006e2e94326885700120d647c0843d0ef21dac5da8b910eb61e744ed8a8b000e) ((.seq (ReplayFast.packedGroup 6 0x384c5c4408b805a2edc32680370f3e1dcc5d281ab00f2025420f8b99005e004c0468bb5097e027c052808b059e2e24760814b01ea0edc72b8abb1a49027e5da84bf005a2edc32680370f3e1dcc5d281ab0f3a01e4009808d17623dc404f8ce1172204a4141409f976a2ec40098f71097e193401b879d044e00b45db8079012a107c5cc808d17062dfc54c8e911752027c5d787f31a59027e5da8bb1029e0dac55d842d0ace12bc71f848b1dce3932045c5a9005a2edc32680370f3e233c0178013014a0b3c0458a4d1b3d022e5da864d002600dc05281f70f3a089c0168bb70f3e1dcc5d288cf00f2025420f8b99011a32e4204856d075a0e8471f8f03113e003c55a8ee91fbe27ac4ab4079806e00b45db80130c9a3cc43c088cf0f3d00de0168bb70026023432680cf00162a0c7e986cd20862844537803703ee0b3c53e8079011616a404f8bb30cc2159c29683c301460a24155840f119e1ea40f580b5176a38fc774895312b60cf47f88104816b20042cf8b2a81472ecc0058a1120861b345c18b7f07a628c47188bb517362ea460e909e813f022c51f85a900f200b45db800b1422004c7e98a830002200c5c38a8911de367c6a589b108fe2eb44ba8671038a24ac78f408b802602340168bb700162a0c7e986cd142229bc01b8a7d01162a2403c82cf03ee410c53a80cf0c9a10b42b3809f0512352c04b833d1759027e0168bb7019e004c046800b15063f4c3668a1114de00dc53e808b059e07dc21684af07860edc5c48079208619345c18b7f1c622ea43fa82151722339c5cd809f0eaa1d4c3a58bb50fba35145d58f3f114a22b473f409f9712284436687a907ae1dcc5cc8cf11749025e50886cd136207747108f1e81172e2416781f7208620044018bb30cc2103429683c311fe329c7188bb514962ea203cc03714fa004c0168bb700163f4c16781f720860234304872b0e6a1c744128b9b17122e9404881b6806f004c0168bb700163f4c5379043019e02343268baf1e0235f401b80a90c221ce439a871d17662e245d281e3012d00de0168bb70016004c3268baf1afa2eb47e98f0105863ab444e8a7b14223f9c3fd8d6f001e1b3454180cf00022e0c5bf803705123c8c7448b9908ea27d40a6804b1cf61ea42df82b9057e3c4473f863300822ed45cd8fb90bae01ec26681b3172216a47388b88806f00b45db800b175e3c040098fd30c9a35f45d6822d05863ab444e8a7b14223f9c3fd8a6f2086033c0468b8316fe38cc1328269065e00dc03c8ba5034202446d4831f00f613e45cd88ef1cfe3b041eb8b9880f32a240168bb7175e002c0098ead113a28447f387fb0d9a29d4326880100122e0c5bf89750ee626d43d48a851e2203f201bc013005a2edc0058fd3175e3c041618ead113a28447f387fb0c9a35f453790430d9a033c0468bb30382025c5d2877303de1ea47888bb4805b004c046864d1002167c01b8ba5005a01e47e986cd2086027c0518bb309ba06ac05a808b020a034408085a902063b7c6cb868515aa14842918e3117521fd410a8b8b01da2ebc05280cf031503b67e98ba503ee0b3c2608abd01d9029636680a4820700dc016809f174a028c5d984dd0356004c068808d1812147c56a410183e22e92068cba5100600243d58747012217d45d688251946207205ac037174a028c5d981ab013e01e4821802d0e561cd45cd8ec10a2e32aa045c02d14b2027c03c86cd0026193404580a5975e289c08b40a3813e01e4366802d0026193439c8a23014629640458116814701e45118739013e1b3401b8ba5005a080c009864d014a383c5a28e27014629ac56381071f921e0a052c037020a1ce403c86cd014a16a44778a3f1dbd029600980791fa629bc016814d006e2e940d080cf013e410c101808d1d8208741db82691c622ea43fa82151722029453d81bb175e023c7168bb4814b2e240a681a12086080c82b82bd19aa013477040a380f2288c39c809f0d9a004c7e98037174a00b4101808d0c9a045c7078e2701461e0c54d8abd13e627e44d88fdf11de0e12051c0791c1e027c01b8ba5005a080c320863d20ae028c4778b8902960af483740a3805a01e4707864120ae18f45118739013e00dc5d28203002626bc4d880a502022e242e9814b057a3b8204fc0790d9a00dc5d2802d0406004c326885710060024144809f02062ecc39c8a2301a202d423989b1001e3a2427b89e3127626146778a7d1556383c71380a28207004c03c8fd3006e10343c08b89020a1cd405a40d1813e0a2403c86cd006e2e9401682030026193442b880300121ce451180b508e604143c089af136213dc0528b8901a2383c713810113e61e0c2e985c1130a19041e78f1f1dc22a8449d40d1806e2e940d284f7002601e47e98baf059e07dc068802d0406023440180090f561d1c54789850742358453b83bf071a30242fb881e820300dc5d284f700f2288c39c86cd005a080c009864d100600247078b451c4e27cc3c189850bba17c41e7862115461b942e740a5806e2e9427b810500f2288c39c86cd005a080c009864d100600242d48edf149e28fc4c28e0f1c4e2914051c3cf0f05027e03c802d006e004c52d8f691eb6041439c809ba0a22e2203cc02d006e2e94009808d0c9a2ec47b8814f00f23cc41448f691eb63bb439c8b89005e0fec1fa85a90cfe) (ReplayFast.packedGroup 6 0x10642448429006e01947b790451722038448e807b01022edc1428ed9071a0f8203dcbb31d3214b45d7802f1a4a0da42274065975e0b4c0308031126604d45d3403797622e243a48747173230c46bf846308be2edc0308bab17761fb2016c73917661cd45c480230c1e078c1a9872b1736131438e8ba50e7600b45cc814b01ea00dc5d68833174e00c472b4037975e07dc5c48bb309c63c0c28385170a5a35fc0308065075100b65d781f70e722ecc39a8b890046183c0f183530e562e6c262871d174a1cec0098eff058a00b45db806f005f2ecc0c18e98805b13741c385070a5a0e9a011c7350e3a12c45d28b890e722ecc39d8781004600c41a58037005e145c2968d7f17323bfc161802d175e07dc83883a701023f02016c7390e6a1c742588bb30f02008c01b873b171200c45d2802f0a2e35fc5cc8eff05861cac5cd8f6f1722148c294802d0d9a0d2c26280130c9a200c0048a27001e358c15182150b56087c12e822d175a01ec0fb8b0116aa0be4519807d0c3a17c40438fdf13121de449586c10f421a544ab408797062dfc45f88891d1a189c3a68cda80f700dc39d873517121ce438e84b117661e040118031174a00bc28b8d7f17323bfc291834b05861cac5cd8f6f1722003c10a821f04ba08b45d68231045e358c513864d01c600b4292859b0ada13145c2880100062df45c08b8316fe3f9c7568d7d0ff60ddc4498895176e1e4403d8bb5010e3ba448a82210aa233ac78d8c4a810f1b344ab86a113ee1abc0f987a080f72e440e3890d0d161a82017c73917661cd438e84b10f02008c1a5872b1736131439d8502805b1ce45d987350e3a12c43c0802306961cac5cd84c50e76140c39d87390e6a1c745d28bb30e562e6c26284b10f022e240118031069600bc5cc81591ee200dc071864d0a2e148c2978f6f00f61cd45c487390e3a12c45d98781004600c439d872b1736145c7b78b910a5a148c01b834b174a004c326806f005a100c09d800f1c62085203dc6cd174a200c0048bb719463edc249807b018a077a03dcb911dfe1b345d9834b17361314400800917062dfc3d58747176a28743ad8d811c1616bc5d4821f1c6209745818b57045a1e8466d896d175a208403ccddb00e71fec4ee40378e722ecc39a871d09621e04011834b171200c43958b9b098a2e9439d8b8500062df45c087490e8e2ec47b88159005e2e6401b8bb709ba141c72b85170a4614bc07d8f1b208a3dbc245841909121b2c21480e11722117448e8bab0b763b9c3f4844f0f5e38c201bc73b0e721cd438e8ba517661cac5cd84c509621e045c4802300620d2c5d8802f173219547b880130c9a01bc005802d006e35ac3d08bb51426324c6af8bae806f2e245d98037175e3a6428b852d1ede34945c8875b176900de5d88bb3098a2e246b181290a0e33645c8402f971205645d980f51cad00b639a8b8902b21ce45d9871d09621e04011834b00621cac5cd84c5174a1cec3bc8b9901ea395a011c80110063bb47e989028027200440180130046184439c8735005e2ecc5c48eed1fa6078c48140238c9a004c0168bb7006e01e40468023083e2e9c7768f971fa623ac7cd8edb173208641448baf176201cc3d78ba90f3e0da40a78bab0ee61dfc22f8ba5057a23e41418b91061641c203cc281142228347b48bb0805f00bc0168bb70026023405486090e721cac39a871d104a2ecc5cd8b89174a138c048807b081a32cc04a8f6a804700bc01b802d176e004c046864d00022e0c03c8bb3011616a43648ea50e36008c3ce8e27119e1df45d280870d0a02d45da8227013e1f7404880a70dc21b8c31089b5103217f2053cb9b00f603a40cc84cd02f2029a04fc8010b3e1d4c3ac8b8a810f2ecc0168bb70d92193401b8ea5119e1c6c5d2809f11de2ec43be877f1c4e1e74011841f002620040048a43010e2eb43ee89730ebe1d4c4da8a4912d5021e5cc8ba501ea069452185a917660234000859f1706291404885fd0c42021c31580a70bd6050c3728be91eca26d204fc6c90b521a040c78908811701e45d98037005a2edc009864d1712022c798828908161e7c8038e2313622ec45d28bad1e86071478f408b971201e45d9864d006e00b45db841f173200bc009808d012a022c362879d1c4e401c3a88759174a2e6c3ee81a51d8201ec048811d014d022e0168bb7012a193401b841f17322e240a58079176600bc009808d17062dfc3a487470e8a2e44045879d0f3e401c3bf877d174a069476080f5076e09a404f80a5059e028c025811b008200fc5d487f50fb63d642658e330e5d028e0fb8f051e022eb478183a8813f09a40a28b99005e00b45db8013011a2ec47b88be9175609845d884991722025404f8ba9014610e42208bb50fae21a478840a397522ec442b88010e921d1424787950b0a16f4418409f9762126421e803f091e046c026879481172e440168bb7012a052c00987490e8e00342e185cb0d9a2ec47b8879503520ce4247806d00963d0203cc64d006e00b45db841f173200bc009808d1002200c03c808b001a01c42e185cb0d9a1b243628bb117223dc43ca81a90672123c10f84a504a6400454c8902811701e43268037005a2edc20f8b99005e1e743cf8773119e2e940d5808b0eaa1d6c05a876317362e4403d84c50292027c2d484070d0a05ec69e409f9736))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x4c30f8bad17622ebc1698bb705c62e947e38105040e137404386b301a2373c6e0819b02aa2e72068c64d08b23eac5d585e10bca3aa45cd8ba9098a0da410f8e06819f2ec45d782d3012a01ec5db864d004601545c486c906a6136c07d8383019e2ed40688835134a267c3ce87a902b63b4c1058dc117323b643bb88b50ff6001c4ee40d180f62edc5d7838306a619340118bb100aa2e2407d84db05a60254364850501a21e9c0ad8e11041e370407ed0231749034603d8bb700462ec402a8b890b520d4c07d8ca1098a2ebc1c184db05a603445d381030b3212bc0e68417074e2e940338369040e370407e8ba882072ec45d782d3176e2e24364835308262e643bd810300ce05547508b9d0b2e1edc5e08c9682072ec42458d6d164e2f02068c07b176e2ec41a980fb19422ebc1c184db05a603442cc84af094a073420b833b174a0184033836905e6081c6e08ba904a603f63f88bc081a301ec5db864d00462ec402a8b890b520d4c07d8ca1098a2e6c5d782d30d92004c2098b990ede1ddc19a861f0bda178406887b90f7a2f0460f8b9c81a32ec45d782d317121b244008803120a21545ce8fab183d033e5db8baf0706136c1698353097e1ca4721850f134a165c3ce87a9039a26f204ac07b176e19340118055171216a43648353002620044018095175a033c06a80ed01f6210c41c890501a103b626d8c8519422ed4262903481ab2e2436485a90046004c326883f1352034634080af0b4e027c06a40cf80f62edc02a8095175a136c5d88b890d920d4c06887550ea21d5c5da8b91097e10e4067850d108e03b45d785671c7d034603d8bb700aa02545d684db00462ec45c485a90d920d4c400859f10062e6c26280d10a5a03b407d8843120a02bc05a8b8b0eba033a07dc52f0a5a2ec45d782d307060f841b483a681db008c3268847134a26a44248baf0f3e0b44069841681a3143c28681b5134a38a2067cbb5176215b429680c5175e0b4c72140c5976a2ec41ce834f0a9102ce2f6862b0b9d02565c485a90046004c32688290c02036c30f826f015d01ee3268023176201545c485a90d920d4c009806f001637540328bb5097e089c03d879f1d4a284c5d782d306d602442b3852d095e1524281850d19763e04473818d172220143198ba50cb221541088e0480f7008c326800b00aa2e243648dd50b52004c4008803119e1df43b98edf0d0a036c4d4809f175a241419a883d01aa187a032cb890d92375405a8bdb119e1a1202ac06500a900b65d88ba705a200c40ac802d037e06e45cd8dcb176a0e7425f834f091215ac297854919421d5c6ea8bb680ab0d4c5d88baf05a601ec04a8bb7014e14bc25784a5015201546d28835109a2eb45d3803106260cea02acbb1175e01ec04a8bb706a6029c29780a9098a12fc25782d3004619343d5874709b6137c26e8bad174a180402a881b01a60e341d140a986a6140c287883509b62eb2053cbb1175e0b4c0ac87490e8e122c2098d6d1db211745cc8bab071a16ec3f487ad0f5e2ea45d380310ca5025603d8bb1175e0b4c0ac83530046004c326806f0016022c6ea80910a5a12bc244808d17221d6c3a88bb5173612fc649850f106a26947148e79175902466ea8baf17062dfc3a487ab1a4a0e841d18bb506de0da45ed875f185e1df46f189bb07123892046cdd517062dfc21c8441087a2ed45d487d70ebe21a46f1408b97622ebc169800d0b961b141f681a91721020607a8bb102b21d8c3ad875517222e6c06b8e1d022a117c0998d010b0901ee1a980230c9a06fc0d381b9174a2e6c0408bb500aa281c03d405597362ed43aa845317322ec45d782d302b22e1442b800316fa200c5c08bb708b6104c49e8599095e127424d8087074e01541d1836f06d20d841b6805b01921f5c57b83df17220ce41008bdb01661dd40e681e91a3a04e426c84d3024232da043c7490e8e0e1c1c68f84810306e45cd81a7174a06fc5d88baf05a60d4c01180130c9a1eac3a384bf06d602043aa84531732021c4d28a07176e104c29784af0232321c1d384df175a0e342f9881a810f2e643aa8baf06d62ec4169885710061d1c68a8ce50e2e2e443b9800d0b8632ec5db8795095e24f41d387e7070e2eaa040cbaf06d612fc5d882d306a6020468a8b91197610e42b584af0a9234941d381d7035e00342e18bb7070e41d2040cbaf06d62ec41698353134a28a43c2806f1a760e845c8807d895e32ea032cbb102b20d4c011864d108620bc4238ba7175a00c41688065037e069c0dc8ba5173601f45da839d097e0d3c244856b0a5e152408c8ca10eae39e45db8a130f4501f65d88ba705a2287c6e58cf7001a170c2e58b990f2a0d5403b848a80f71dcc672406597622e9c0188159005900de07a8ba4805b2ec45d382d1005a122467a852f094a12fc2628505067e38cc5da8b9b1cf22edc3238ddc805b2e9c196834f07de2e445da8e311cfa148c21a40238c9a1d243a2873b0e721cac39a871d17662e6c5c48ba5098a008c1a9860f03c600b4421882f174e2eb401884e30a0e145c291852f1afe3dbc7188b9917222ea432a85b30fe6175c10a87d90b762ec448e8bab058e3c82016c73917661cd45c480230c1e078c1a9871d174a1cac5cd873b170a000c5be8b81175e00b45d882d302b23a6428b85230a5a14bc78d80250916) (ReplayFast.packedGroup 6 0x87c5d487f5042a2e4409a81310862153466e85311ad104d65da8b8500062e043d58ceb03cd02565d78055176602845c48f15059e008c36682890b523b7c33f81f70692004c3268f03012a01bc5088d230752233c2b383c71c721ea40f580b5176a38fc7748ebd12b60476496811c814310342268410812b0a2402a86cd004619345c485a90cfe02540508bb50253287409040a180aa1b340118289171216a433f8baf1e060d240fb8bb3176e0e9c1e5852d0b2e136c17a80130c9a12fc28480a10252180430f807d0f4e06d40d18b9b21162e92094c0551e2a16a45d78f03069207dc5d983a707960f2426d80230026193442a824f04920be418f805f0bea187a050cbb3097e01545c48f1507fa0fdc16780230d9a0a242d48edf176e136c17a8f0303ee0d24009864d170a000c5c087490e8a201c4048829100a237c30f870b18fe17d45d28bcb1e720c8c18f80a10df62fac5d582e905ae0bb41238b990f662f3c0a08c0f179214cc29b803518162f641ee816118062f9c5fe8bf717e6019c5f68bdc812b2e2401180550d9a0a242d48edf08fe2ebc78a82cf0cfe3c0c1a481f717662edc1d383c50b2e136c009864d0b4e17b402f8083192e15fc20e8931012a12fc2628bb51736287432d8a4b17222ea410f803f1e1902564988bb307fa0fdc5d78f03069207dc1d383c9170a000c0008b7d17020be417f8225049a090412782d710aa204418a905707aa359423c8045075d020e104877b1731017e04185e9173501565d8805500be210c423809480bf2ec402a80b3175a008c2058f3105122e242d48edf002619345d7834905a6017c037800b1baa01944678bb502fa0dac1138bb320e2100425f8567174e239c2a440b3906a20cc04acbb308022e9a02fcbb7175e0d245d8805508162e242d482891e62008c326805f107e212405984af012a03ea059c05517620a24326802308162e242d4805f1092100441f8835175e2edc1c183491e623b7c33f811b012a02cc2cb814f090a2e643b7877b174a13cc2bd411b851221245d8840b1e62008c5c485a90cfe193408d8a19024302d43d4411b8c9a008c5d88bb71e6203ec1e383c50ace0f045d7838305a6102c1448b890b5219fc5da836b01022e4432d8b9b099a046c3d38ee51d0e2e942418ee70142047673d8b9882372ed45db838317623cc442b8803044e1a4c72484831f7a3b9c2e2893f1cf61afc5cc40b390922ebc5db838317620b4c5c485a90046004c32688010b3e02542d383c9078a02cc5da8a19023226dc74d89651716173c2ee86230c5a22d408d8af71db210fc246411b9736020c2cf85db03fa394208ccbb71006002437f810789ea2612059cbaf17622edc169836b01022e4432d85cf0bba188c31688b51f023b642464081886e2ec203ec6e10165017e5d78bb707062ec4169834917120a24798885710062ecc200822909b62e9c44384970b8a1ebc5d48bab127e0da412f85970a5a12bc02f8155029e2e645948b9d174a13146b3405f97622edc22c8bb311d2349c5da843d07be2e443218b9b098a14240cd81b5174a07345ed40559762008c009864d00aa2ecc4238835109a214c5d6805f176e01bc1cf807d174e2e24018800b141a107c5cc8bb1175e0b4c0458d451baa401c5d58ba501022ed41b58ee70f8d01f602a8bb300be2edc506800b002601bc5d88847175e0b4c41a8bad107e008c32685a90d921c6c6ea817d0efa0cd430f8a3701662ed43a8836b172201f4216405f976201545d98847175e0b4c4268ba7106a2eb442981071712029c02f84af001a172c4ce833a820f01545d98847175e2ec41698835175a214c00986c900be041c037800b02fa0e7c4fc8ea11db236e202fc0551766211c5d78835175a0e0c5d882d3109a2e9c42980230c9a029c01884af0936194c02f833b1d42390c1b780d3176a1f5c57b869714320f7c5c88b9b033a1e72083c6c90b5201545d98847175e2ec4169884d174e20d45d68853107e008c32680cf01f6159c25780db00c6019c0ad81551a8a1e7c5ed87a717222eac4d08bb50eba2e747738e4881f72ebc1698ea11c86034c17240db8d922ec46b6848902062eac7738b91176a1d6c50c87a8819f1b242d48baf17620b4c5d38bad0c9a0254257841300f62e64031806702aa2e5c6a28b9117522eac2d987ad1979025636485a9175e0b4c01180130c9a20042cf833b1d42390c1b7836901a62ed457b869714322e2c3ce8685146e169a03dcbaf175a0e0c5d882d30826122c6b6848902062e6476c8bab1dce2e443bb88b5176a24743fd80070eb628644ed40559762008c009864d1002200c1a98055171216a4364807b176e02540678843105e211c5d38905175a0b4434080af09b6036c083852f190a2ed450f87a901f6169a083cbb1091612440ad834f1b5e2ed207dcbb709b61b24011885710022e0c5bf85990a5e32146508bb5098e13146d78a1f1736082c708865b0bc20cac5d2891b137e385206dcbc111823b62067c09500f62edc3268023176201545c485a90d920d4c5d782d3019e2eb441a88291066180406d8ba70d0203ec3d3815b01a6041c1d1852d095e28c40818b9c820f2eb45db8bb110ae200c00487ab0e8e0e340438ed9103624f426f86691311040e5d8848b1ada12245e08bab087a135a07dcb890b521b2401186810c9a))) ((.seq (ReplayFast.packedGroup 6 0x187c066805f01962ed425f80c30a1a15dc104856d0a9a089c3d340cb946e36c2061cb99176e2ecc5c2800316fa2e0425f850d1c0e166c28d82250196347405e407f976601540fb83490046004c3268b8500062e043a487450ace14b41e18e99012a2eb441488330c022e9c16780311c62094c5d4822504461fd410a8b9101862e341aa87d9176a01fc22584bf1c7e33ac2a8850d03ca14cc26c81ec81872ea4167864d00462ecc29680951d322e6c25786cd00be178403f8a1d0eaa13bc78e87a910d206fc8048505014313745d2409597663a645cd84db190e14145da81bf1fb100ee5d98baf176e01540fb83490d9a008c009864d100600243d58747171216a478a82cf00760cec1d38661175a0e3404386011036187c26f8989012a1bfc3d3879f00fa25147684095971216a402a86cd004619343408685128a01f43ce403b975e01545c48f15059e16a45d98bb7003207dc1a486cd0046004c3268b8316fe165c1e4852d095e00ec4798095175a20a4300861f00be01fc50e8a370f521e740418a311736178405080ab098e01e428280730346021c5d28943126238544ef89bf0b0101e65d68b8316fe1eac3a384dd09be2e9440d80791c2901ce5db8083143a2ecc5c18b7f0a0a15fc2bd81a3174a1dbc70a8b99137e01cc82b40ab975a2ecc5c18b7f0f561d1c28682f909ba137c10f8ba5103613bc3fd8e1481430b3c5d98b8316fe12fc5c9850d043e13745d484ef174a21a470a409597662ebc5db805503ee0d2436680230026193478184db1942321c26384c5176a2e6c50e87551e3a1ea40698e11041635845d2876f0dee2e642f690571022215201dc3c3078a2ebc02a8b891e2a0b3c2d48bb7003207dc1a486cd0046004c326867f1dbe11fc01d8bad105220cc300861f00be01f403f8a1d149636c45d480d3043e395412d8059051a3c343d48bb710ae200c09a83210f662eac14f86b5127501fe29683c9176607dc5da84bf1726143411184d9026100ee1e2852d0b2e3c541678bb3176e07dc3668f0309b63284643833f098a2ed45cd8a1d1496423432d8ba901062e4410f803f20ba15ea00cc055175e07dc1a480130512025441a8849175a0b3c781801900de348c1d48bab078e0f2c116803b008a00c419e8f1f12560472022c01300de01545d78835175a3c0c42482cf144620fc1a486cd004619344008009171216a433f8edf119e1ea403e80b50c3e2ed42fa8f4d12ee02ac4db403b906a2eb4144884900aa288c1a486cd0046004c32684fd01423ce45c485f50b5219fc30f8edf00fa2bd200cc055175e025441a8bad0512212416781f7176e035420683f907fe00ec03f85d306760eec1e385970ace2edc02a8f1f12621b345118953010621240188835175a3c0c167883f03ee0d24011864d170a000c5be8b81065615ec0a084b309e626dc5d281230ede2d145cc815701a634741908bb5099e04ec29981070a9235940ec80191d16011c1d8403b8512025442480d500620ffc1fc840d176e01545d78835175a3c0c1678a23107e07dc1a486cd004619345c2800316fa2e0470787a901a607ac1d0833d0ace165c1e383b91e3e0c844a98931176a3ba40618e4919d6152c4db8b9b0a6613d43a8857b172204f40fd8b991d1624bc77f803b0842011465b407f8512025442480d5081a0ffc1fc8bb700aa2ebc41a8bad059e07dc19d83c30792165c5db8083109200c402a8835175a3c0c1678a23109a20fc0fb83490d9a008c5c2800316fa2e040a089b70286292c4b1896517522e6c10f82f90606096403f82d7046a0c446b2857b083a15fa0a1c3c307760f242cb8bb7010600c402a8f03059e07dc1a48023002619345c2800316fa2e045da84cf020e017c30f8637066a1dbc5cc814b08e63474195857b0a6614c46b2822506060c4412c4141976e020c5d68803001213d44c2857b0ede11cc5cc4107976a0f242b386cd05f2087c5d487f50c92254c5c8891303ae152206acbb7175e0a2404a8849059e20d45d68055144607dc1a486cd0046004c326880300122e242d4867f1dbe035408c8e0f0f52034c0f583a1016a01f42b383c7176a187c09d8549099e26dc3848106827720d45d68849109a3ba475e895312621ecc1668051084104665d78849059e20d45d68055144620fc0fb83490046004c32688010b3e169c08c807d00be26dc5a286e701a60e845cd8b8b0bb20f242688e511f85035602a86cd00460a245c485a90cfe2ebc04a8835175a3c0c42482cf144607dc1a480130c9a13f41d585670b2e0f241e580d51c1e1ea40f580b500fa2ed430f8e3f0bea3ba479c8edc81ab13f427f802300aa1b341448b890b523b7c5db8835175a3c0c4248a23107e07dc1a480130c9a03542d38083168a017c2bd80d305f224c41268139867a255204ac289175e0d2402a86cd0046004c3268bb301422e242d4867f1e2a3b7c23f8095175a20a4300861f00fa017c09c8a1115e904e61fe83f7175e0b3c0fb86cd176e04e43d487a7143a04c43304139975e2edc1fe83f7059e0a240fb86cd170a000c5c087ab010604d41d58597079204c450e8db11496034c5d48321043e1ecc17c8301175613ec25c857b0afe11941ae8d6882632ed425f8130826b2eb400087ab0e8e2e1c1c6808710361bfc31a4131976a2e140018b810f56159c1e482f905fe) ((.seq (ReplayFast.packedGroup 6 0x12fc26d8ba7001e289c3668b850002167c5be8b8117062dfc5c38e270f3a089c2a4854d1dd2106c4ab83cd126235242bd903f18f20e5c1c9863318e63b84636863d18ce189c00d8863140a2ea40158e3081bf035400c884717662ed425f8bb7105e2eb426d8843174e01540078a2710961b34011864d170a2004001859f16fa2e04144840d07ee0ff47448953171224c477485a9081e1a0401d847f01623ae43d4869917161d2c32f81490a92153c1bc80df1d162eac1ca804903f608b4161859282932e440a98bb3097e2edc26d8b8500062df45c085550ada167466f8509041e15ec19583951d1502c602a8bb51dd22edc4988847176612fc4178bad09b6210c5d3800f144e20e442586cd0046004c32688570002200c5c380830d6a18d42d38b9912761da402f807d0f3a053406f85490ac6155c2ce821f026e40fc5d4804d0fa202c206fcb8316fe0dcc1bd8ba91dae235c2d88cc881ab2edc00c884717662ed44178bad09b6210c5d38055001e289c42586cd0046193446682cf01aa321c1a0859b0a4601840698e331c621e7c0928083207d035678182cf03ee2edc5da84db001e289c36680230c9a0a242068e8912a62e244988ee90b52103c01d8e3f0ace16741d6903f01a6020c3cf403b844e1ff43ce4019975e00ec4268ba7059e0d2402a81f7106a2eb4781801301aa01bc1d483c3144600643a4874701be05744d481490062194c6a2833d17560d54494909482bb2e9c3668d23149603e65d58ba9045a087c12d40df975e00ec4268ba7059e0d2402a81f7106a2eb4781801301aa01bc1d484af0ace288c41f80190d9a008c3268b8316fe2ed407c81430f52089c0a480310ca6351419e8bab1e7e22b445280df1cfe3ba47248b9a8293035401d884d174e20d45d68055171223bc69188c30089050e5d78ba7059e07dc78183a9095e0edc51186cd0e921d1c3bc88cf0ee62e645d2813b1a8a0cf45d58d2312521fa447785bd171215a4230413b806600c46cf8b8881f32ed45d7803b109a2e9c167834900aa07dc41a8bad1e06004c06a806f07520f2c1e18a23107e0064011864d135212fc69181071756017c6a2822d0066096c30f82e70bea0c9206acbaf007621345d382cf00aa20d45d68f0303ee0d2406a83aa818303045d440d581aa0f0c1db8bb7175e00ec4268ba7059e015441a8bad1e06288c00c81f706921b34011864d0002200c5c18b7f170e04ec090803107b638cc3298eff1752427c1aa8b99149621a42de88ef13263b8407c84cb116a15a432086390e1a2e92090c05514461b34011864d171204642d488ef024202ba09dc03b106a2eb45d7884d174e0b3c1a4801907860fa42cb8567176e015478181f70d9a2e140018b7d17022ed409d803107b638cc12a82531dfe08cc1128223173204f409a413b976a008c02a803b14461b3432681430f52089c5d78e0f01a603541e38567176e20d45d681f70692004c0048b890b5223bc0578d9f027601f42a4861f099e26dc27a885c82872ed406a803b106a2eb45d7884d174e0b3c1a4801907860fa42cb8567176e015478181f70d9a2e140018b7d1702020c08c803107b638cc12a82531dfe08cc1128223173204d609a893108ce3c4c6b28ee919d504d65db8b8500062df45c0857b065613a462541259dfe2e645d48bab0d9a2e0c5bf87490e8e1d14092411980aa008c5c485a911de02bc08c8d9e81ab0f0c5d7803b109a2e9c1678055106a2eb47818a2300320d2436689a901aa292c5d4821f1caa096c030822d0a2a0c8206acbb7175e00ec4d485970ace20d45d6805514461b345da80d51c1e2d140418227192e416c71f40d580322ebc2968bb5097e02a401d89a9078e159c02a8a2306921b340698213027638fa01dc019175e0d2402a8013007601bc01780c3975e07dc1d390711e060b147828bac805f0f0c296805514222ecc5d783490d9a008c3268b8316fe00bc5d68829106618047828ba71d4e035474c8031173638c45d487f501861d541aa909f0f5216c418240c397521fd410a8b910ace2844009806f17662ebc36680230c9a1d243a28bb50186075c02f8e3f171a418a06acbad0a5a2844009806f17661b34011864d17062dfc3d58747171216a430f805f0186019451b8a310f522c845cd8ba50bc2068c6f28e671146206a061cbaf175a3c14162852d0792159c5d981f7170a000c5be8b810f561d1c5da84bf172a143417f8225043e12d44c082db1752206c16c87f501be0d74840402f8a5a2ecc5d7834900aa1b34011864d005e3c545c48e99026900be296801300de2ecc02a8baf03ee0d2436680230c9a0b3c06180d5005e04d65cd811d097e2ed43aa8dd5164201aa08ecbb30a1a0ca473c81bf1c7103562968bb3175e0d2402a86cd004619345c485a901aa01945188e1117362e943aa8b2081ab14b42b38a1117662ebc0fb83490d9a2ed425f850d065239e42728e390f5228c41098b9b1c7e153477a87531dd22e448438ba90fae1fd4402888301be27044ff40c38a5a01545088bb306921b34011864d00fe321c19f8b89176a42342d480650ee601ae7088ba480772ecc00c8055175e07dc1a486cd0046004c32687ab0e8e2edc01d807f074e01ac781837f070e0e2c1c68087175a2eac77f8931105220cc30087b317322e9c40d8ee1059e137c2e083a10cc2) (ReplayFast.packedGroup 6 0xdac1bd836502ee1f5c46b8ee9113e153c09682b3084a09e200dcbb500062df43a4854d0a923ba420d8957125224b415782b1071e09e2002cb7f0002167c5c18b8116fa28145d98bb5097e2e1442b88010006200c0048b870a1a28c426a84e509c22e6c4708d650ea61d2c5f28d4918f231cc6368c670036001444e89ff0a7a2712086cbb3176a12fc11682c300062df43a4839319422c342b6852719ba39cc15b846504f104265da802300aa006451386cd0c9a037c3d482271d7220bc5d68843174e005c780822d0586211c5d9800f0026215c40080010b3e2e0c5bf8289081a02c404e8e891a46254c7918b8900fa1a6404f8677020a24b47748b9917222e2c30f891f009605343a5865f0bde16fc31385d7111a218c02088d702560aec4cd40df80460154366801910862e9c4238bb3002e233c04e882f175a1df43b98335174a39e43bf84bf1e0208b4161801300de289c425864d0a1a14842918e331f0e018c018861f17121a1401d807d1baa068c10d409d881a3e6415540178032211c5d9882f175a210c5d38055144e212c36680230c9a2edc26d809d028e0b2410f80171d7242343d48e7d0ec602d43aa8b911736054c26285090a42148c0588e6304b6086c116904e81630a242069092806b389c5c18b7f1756222c77088d70c7a03aa00bc0550032212c4218ba7105e2eb44238bb3013a02c45db8083028e087c164800f144e20e436680230c9a2e1442b800316fa2e040048b8316fe005c0358bab01be0da443c837506c6235c657889b1132222c78880350b1e166c1f4825304b63284708802b0466131c26184b9174a27746b287690a8100d677f8b99174e087c1648bb3176e136c5c280030e9215ec2bf893108ce11ac4ab83cd07be24344858d49172231dc01f8c7118d63194084810d0a460a6c650828b098612e401a410d974e087c16480010b3e2df45c08b8316fe0fa45e1825282132e145c38c5d19f631346228b350bbe30ea035cbb701062ecc26d8ba7045a0e4c12d858f0a4615ec650846f098a2e645cd876f00d6372a06fc0550032212c4218ba7105e2eb44238bb3013a02c45db8083028e087c16486cd004619345c2800316fa2e0477f8b9901be16242c7859b07d2094c12d8ca1012a0144031802b0466131426184b9021a35945cd84671b9604dc70884810211037e02a8eff17322eac00c884b10862e9c4178bad108e2ecc04e80b1176e020c0a3821f0592136c0078a271072008c009864d17062dfc06f8fd102921e240b08523194228c470884c717362e943b887690dee03ac2f0903f1992415a0b0c055003220e44178bad108e2ecc04e864d0046212c4218ba7028e0b2410f8bb7010602c477f8b9901be3f440a484db001e289c366801317060fa4129825b00b200ac119816112ae24c464b903f0af622ec1be830f06323b845d285a51c22187c294805f0601058677f8b991756051c5d98bb709b6003c5c2800316fa2e043a4874712860f7c48587ed050e22ec292903f1942119c26184b91ac9052677f8b9917562edc04184db001e289c3668023002619345c18b7f1c4e032c445861f20ae18dc67940df828e2ecc5db84db001e289c3668a4b12a6355423983df1722325c81f857b007e274c1be82871b622e942928e10802f2e9c10f82c9175a2ecc5db84db170a000c5be8b810e9212fc1b98c871c0e166c29485230a4a14ac00b830307d2094c12d817b04f60b5418780591dfe15ec2bf8b9908ce151c13b829081632edc0078a270d9a008c009864d10ae2004000859f10062e0c5bf8b870512216c2068d5512622e242d4840f0d0202d45c5847f0b4e1ad431a8db10bc224ec3b887691c2a03ac6578f0301a60c8204ecbb70032211c5d9882f175a210c5d38055001e289c41c884b0d9a008c3268bb5097e037c643856d0b3614a4291852b01623ae43d48227013a0b0c1648eff173207e40a48178813b2ed425f8bb7175a136c0078a270d9a004c32680991dfe2e640fc81490a923ba44a9816112ad02665d68ba707d22edc5c2800316fa2e041168e33072605ec18f802b03e607ec2fa809d013105865db8eff0cca0582058c019108e2edc4178bad176a2ecc06f8c870b3615b425f8843174e01540078a270d9a008c326808301620b0c1648149042a2e440eb81798a923ba43eb80d5117641ea058cbb701060064423882f175a2ed45d980df190e14ac291859b0ada12fc26d8843174e01540078a2710961b34011864d170a000c5be8b8107d205ec0a480b1006238c412a8253042a08cc11282231722075c2a4854d083632320a4cbab176e136c00787490e8e0dcc1bd8ed7207e16f449887e8816302c45c480191096210c4178bad108e2ecc5db84db176a037c643859b0a4614ac041817b174e0fa42b68055144e1b34011864d02f205220bdcbad174e0fa45db8b8500062df45c0822d1c660e4c12d8ea3005615ec111846508d235920bcc847176e20bc5d68bb51766321c29185290b3615b40048801107212fc4b784db10862e9c007884b0e921d1c5d581610fda255c3f488bb1dd216f42a48ed703b6087c02f8e0682c32edc5d38931128615ec1cb8ee10b7a035410f825b061e0c0a06ac7490e8a4102058cb890b5203545da80550032003c51386cd004619347448953015e1a0401d847f016105265db8083176a))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x2e9c780822d05862ecc3bc87731cf22e645d2814f08be2ecc20a8ba70d9a00d45da81470212087c291825a806b2ecc1a78f29190900be02a80191422004c03780170d9a008c3268baf06920b4c03b83c3095e00d471c87a902b601e40178835109a2cf45d68ba700fe1d3c3af80a9092611f4055822d1c6600c45c488ef008902ae3a48747175601f43f640a98046015400c8a110d9a193400b801300de01dc01a87a900fe1d6c5c88e39162628dc03c802f109a2e9c41a8bad16860f2c5d783490e921d142289029087a272c5d480c10fea1f6478885bd171a17d431c8ee113fe25dc79c407f8032015400b801300de01dc03c802f109a2e9c41a8bad0c9a008c01a8e39167a284436687a903d62d0c0ad8baf095e0f0c2b381f705a60d245da81df092639242a5847d17362cfc3a9874b140227f44c9807d175608b47198031008901f65c18b7f114a22b4313407980aa19340118019002e004c0378077006a38e450886cd0f5207ac5d7856703ee0a2420a840b090e02cc00d8bb3171201145d688490b5219fc11680b51dfe2ed42a48105099e409203bcbaf03ee0b4c1a4840301462ecc344884e806b015400c8035176a01ac01186cd002e233c00d8baf06920f0c017884d174e04ec718406b97062dfc5d4909f018226aa01ac02300aa1b3400b8019119e006c3bc8b99029e1dcc3be8baf03ee0b4c1a48a11002601bc3268b8316fe1d243a3874503be41c4257802f092620d4426847d08be2eb45d38bab1e7e3c0c19a813b0f661fa445286530b8216f46f28ba90c3e18b43ed401b8512102c7cc8ede8033005c02a86cd004619345db8fb70032212c421882f108e289c5d38bad17660b4420a801b1d721ea40ad80ed0a5e124c196834f172239f45da401b976e005c00c88471766015420a882f175a136c4218ba705a2003c513884b1f6e1b34011864d0106006c5da8147043e01ac77f8b99029e00d403b8879207e16642cd849300f20cb45c84077802e015400c884b108620bc4238bb70106006c5da81470c9a008c3668fb7144e003c5d68bb3082a2e9c168821f00d600d4584878909b620e403b8451065a2e4403c859b0a52148c195857b04b62cfc18789df098e0c0a03cc7891766136c36680230c9a02545188ca102122e245cd84c7174a16a432d901f211e1bba03bcba7043e0b447498204806b2edc0418bb31b5e00d4076859b192d006e5db8bb3082a2eb426d8ba705a20d3c642859b0a4614ac297817b0409006600b8055176e3edc3668023002619343a48745175e0d2416981f70032006c03b8a1d17b61ea4589815b01a61d8c3ad8a370eaa41c45c88b9b078212bc2498451087a2ea406087f50fb23c445c685ef174a06546ca4077802e2ebc169834900aa3edc36680230c9a2ed403b8bb3106a288c7078bad03be056c0a980fa80ef2ed400b8baf00aa07dc1a48fb70d9a008c3268161097e251c4a880871f7a0e9c0a4852d0a9202a411382130f4d006e00c8bb7002e2ebc02a81f706921b3401180130c9a002414484150816121c0598bb3171204845d68a231c1e16a46cf80af176a03ec3d4807d0076159c30f8549099e26dc59d885c80332edc00b8baf00aa07dc16983491f6e020c00c801b00ee2ecc0908835109a05645d68ba71e060cec0188597078612bc1958d090af613a417b4077803600645db8083002e2ebc02a81f705a60d247db8119175a01dc330883500aa005c5db82d31f6e0d245d6807702b612bc24984510a5a0f242cb87890c9a008c0fb883302ee2e9c3008829143a020c009807f14622e245cd85a90c3e017c2f080ab098e01e44ef8b3f0b0101de4198ba70c0220a400b80550046004c3268d5901962e4430f8b8d02aa174c01981a906aa01dc2494177974e28743668b4103be1e746ac89d71722427c06c821f16ce3a4a08ccbaf03ee2edc7818c970b2e0e9a00dc019176e005c5d7805503ee0b4c1a48fb70d9a2ed400d8bb3106a288c08c8bad03be05640a98f9e80372ed400c8bb7002e2ebc1a480551f6e008c3268161134a006a0b0cbb5097e2ebc0fb82d30d9a077c0a48549044e1e740ad866102a712bc249414985a6159c2b58d570925018e7cf852d190d006e00c8bb70106005c5d7805503ee0b4c1a48fb7128e25440438fbd074e165c257807f192e124c06c8b89175a018c5c88f151066194c10a4019802e015420a840b02322eca00bc0550d9a008c32680191096210c4178847144e2e9c5d68bb3002e3c04161822d0036051c10f80df04b6148c0a48eb90f521d545188b9a829300644218ba700aa005c78082c30036051c10f884b105e2eb411686cd144e211c5d980df04b6148c01187731cf204245d2411d98361df45c18b7f0e921eac1848dae82132ecc2868e11098a372c5cd40df80461934058809d016a2bd200dc019105e2eb44218ba700aa005c780822d0586211c5d9800f144e212c36680230c9a2e0c5bf8bb5097e037c75c87a9044e0424086855d0a460b04286811d146213542708b8917363bd45c8801b06d60dcc1bd86451dae172473f401b976a2e140018e350a9a1524774841b088a255c1ec892b204e006a086cbb5044e2ecc25f8ba71e0208b4161800f144e1b345c2800316fa2e043a48e331d4e096c02c805100c600ac111821f04f608545c8810d000a15b428c85270036) (ReplayFast.packedGroup 6 0x287400b8fd3175e0b3c0fb83430d9a008c009864d135e292c43d832112ca2ea42e9821f0c2e017c6f84149943a005c7e982cf0686008c009864d168a3c44060821f199e185c065896110f628544778fa31ca904261e183b7002e25e45d28bad079e2ec450e8bb701061b347e980230c9a1d1c3a28bab1dfe1ecc5cc8783020a3d64713813b1c622ea452588ef0ad22e22054c0af176200640228095143a005c7e98baf059e07dc1a18bb70046004c3268f030676165c1e180a9045a02e47c389b10c3220640a040a9802e2ec47e98bb7175e07dc167833b0786165c7818019008a025450e808306861b340118b8316fe1d1c3a28bab1dfe1ecc5cc8f59015211b449888ef0af62e242798031174a194c17040af976200640228095143a2edc04180171fa62ebc16781f706861b34011864d015e2eb44bc83cf0292198408483aa82932edc00b802f176228740418fd3059e07dc1a186cd0b2e0f141db83c3026a3bfc1c3857b126202a43fa87f91752087c72a825b00b20a7c1464135974a2edc04186cd002e3f4c011864d17321e0c0828e270276068c76085a915be367a057cbb11fa62ebc16781f706862edc19d8119078624c405780a997623f4c16787470e8a249c7ac8f1311de242c5c48ba90062395204aca1d176e020c00b8fd3175e0b3c0fb83430d9a008c3268bb3005e02545d683cf013614b433083ab1c4e0e1c1c68eff1fae1e0a04dcbb3002e008c009864d0a1a14142628b9b0eaa36c40d181bf174a35dc5c44095976e005c5d9802f0c9a008c7e98baf068607dc167806300263c0c19d85970a5a02542868b89098e13142d48b9b0c2e1d542f0873100e6032a022c019176e020c00b8bb11fa62ebc16781f706861b34011864d176a018c51180a9008a2eb44bc83cf013604861d083ab01a604261c38e27017f3bfc3c1409b974a2ec45118bb7176a020c00b8fd3059e0d0c0118b8500062df45c085970786026c1c38de101da24c42348465017e03e65d88a23176a07dc00b8fd30686008c009864d135e3c7c267807681db2edc1c38de1059e0d0c5c2800316fa2e042bd857d09ee13c429989b1017f23bc4768b891d4e00c46fb825281370f0c1e08ba514462edc04180171fa60d0c36680230c9a1d1c3a28bab1dfe1ecc3c181051eb2389c09d80d31c6208545c881d71b2a067c04d404581522ec400b8fd3175e0d0c0fb82cf00322ed40318a23176e020c011833b0ace165c1e180b7017201144d840b9859e0d0c47788ed1f262e2205bcbb11e06288c5db8bb5002e3f4c16781f706861b340118b8500062df45c087470e8a2eac77f87b317323d6405b83e911de2e24018825304aa08941118233026902a65d880171fa62ebc1a181f7059e00645da806314462edc04186cd0046193425f802f01522eb44bc83cf174a02cc5a28e27044e1e0c77f8387074e159c2cb852d1c7e15ec2878ee91262069c7dd895c816719840d1852d0a1d02a65db8017005e2ed425f8bb11fa62ebc1a181f7059e00640318083067604642b3852d078624c428780a9015f1fd43fc87b301f102a65da84bf1762288c36689551e2623bc7748b890a9206fc1138b4480c72edc5d7880300122ecc03184bf005e143429683ab01430e3403ccfd700ab26247ef402f9ffe028200cc019176e2ec40178bb3143a0a2400b8023135e259443d89b11fa61b345258ba9043e020c5d782cf03ee0d0c009864d00aa2eb44bc83cf12f601e41c383a70b2e0f242bd82f908e2017c03fc5d30c2d01e65d88a1d0d9a292c5d48bb701062ebc0fb8bab1dfe1ecc3c189531c4e0f7c48680d317220c748384055802e3f4c5d782cf03ee0d0c5db802300261934781833b0b2e0f240a082f91032017c30d402f802e3f4c5d782cf03ee0d0c36680230026193404e840d016212045c480b50cee36c430c86610bea1bf41df8ba50346354a00cc289176e020c5d88baf03ee005c7e983430046004c3268bb50032288c01789af1362133c0228bad12f20f3c4bd8055070e0e9c2cb857b08e201de2e9861700be203c0834055976a133c5d88a23176e2ebc04180171fa60b3c0fb83430d9a008c009864d16fa2e045d58eff0f662e643c1895308e602e47138ee901a63a1c8388d611736159c1bf838b071a259c2a48ee1020e07642e08f2d00be02fc04240459762288c5db8baf0106005c7e982cf03ee0d0c01180130c9a343c7818f9f0b2e15ec0a08931103237e478f402f81062ebc0fb80171fa60d0c36680230026193404e84fd0a0210340588481171219dc30c85f50dfa2e947e38187010e0efc1d34019976e2ebc04181f7002e3f4c1a186cd0046004c3268b8500062e045d9809d081a02c41fb83fd097e12045c486770c32185c2fa86fd174a04147e384dd1dfe021c1d385970a5a0efc2bd8de10afe14240c2846507ba14dc0cd81630dbe2e6a00bc0230c9a2e0c5bf80550d9a005c00c8a11005e212c421882f108e003c7808ba7175a2ecc161822d082a011475c87a9165a00140a38e7d193a087c5c888d704b60a6c683400583d62d0c0ad8b2d176610545d38f010586003c50886cd17062dfc5da834f097e01dc249847d08be2e64002854906e60dec5d486451dae16f42d885c918a500165d3822d058615742b6800480ef2e9c11682c30a5e1294002cea704b608941118004808b))) ((.seq (ReplayFast.packedGroup 6 0x185c01985a9199e2e2413481b91edd02fe5db8f03070e25e47e480be80e72ed425f8bb700aa2ec400c8b311c1e020c0778017005e3f4c1a5864d0046003c51386cd00e6143c2b6859b0a4614942bd80f7212d01ce5d88055176e00643268017005e2cc47078083168a2be45da807311de2e2425f800f144e1b347e98b8316fe069c0dc8ba517361dbc4bc87510e322e645c8907d11ba415c431857b175216741b84073801e289c3668e8912a62dd45b9857b0b3a38fa02acbb10032289c36680171fa62edc01180130c9a2ecc1a58055028e0b2410f8073014a3f9c7568df30c962194058810900f204863d48a371e22047e31c861a80f32edc00b8bb3005e008c009864d17062dfc0418ebb1c2a2e645d281a30a0a373c291846f199e2eac30c888f1b1901ce00b8bb11fa6006402a814705922ecc1a5864d176e008c51386cd03ee03bc03c80731d7202ec0698dfe80e7005c5d8801900f22ecc07781f71fa601540a3821f05922edc017834b0c9a008c0078a270d9a004c041811f1fa2186430b85f50c6e017c0908b0f1666381c26384c500e604a62f08b9a80f32edc5d9802f10060024781839b00f101ce3c480d303ee0eb42cb852d00e504865d9834b17062dfc6d78dcb186a18ac5cd8211098a2374286888b111214ac4228baa823f00645d980ef176207dc00b8fd300aa051c10f82c9176e00bc1a5800f144e1b347448a1b1aaa254c4988b9107be00fc14385910a4a325c04d8bac80ab2edc00b8bb3005e2ec47e9834b0c9a008c00c800f144e1b340098bb5097e01540528fe71d5a0dec3fd80b10a1a15b42cd8109023e24c42bd81f303f208345d28b990a9224bc77489531fa2186458c8cb4823f2ed41bd8bb3097e2ec40078a270d9a005c01180130c9a3a244ab8fd11dd2185c2a4862d101a075c4408911172104267f5850a81632ec451386cd002e3f4c01180130c9a2e0c144809d081a02c47448481171219dc30c8617015e017c40685a30f5101565d98bb5097e2edc00b802f17623f4c1a5864d0046006436681f7059e03bc286856d0b36148c292852d01ee01540418eb901a607e47178f4881ef0b3c0fb8bb5001e289c3668ee90a92089c0eb879d17222c0410a8911043e395402c828680ab2edc00b8bb3005e2ec400c800f144e1b3400988030012254c4ab8fd11262325c2bd8bad07362c6402a40ef9762289c36680171fa6008c009864d17060a2404e840d01623a242408b890cee186430b805f015e3ae43d48b0f0b4502be0008b870dfa18d200ccbb10d9a005c7e98bb70046004c3268baf068607dc1678019008a288c70787a901a641c429683b700ee02bc3ad875517222e6c05d80ed0b5223bc30b887b146d03b65c48031188502ee011864d0f521d545cd8017005e423461b40af802e2ec47e98baf059e2edc00c80451c1e0d0c0fb80d320e20f0401186cd0c9a288c3d481eb017625e45d281f3015e23bc5c48157033e36ea057c019176201147078bb7002e02ec4bc8ba503e602bc5da8baf00461b343268a230f523f4c167834303ee034c83880770786165c2b380f9135e24c409180ed1db902ee0578bb7175e2ec400c80451c1e008c366864d14461ea400b8fd3059e0d0c0fb80d320e201dc1e185970ace02ec05c8eff016e04f45cc40bb97623c0c1e385671446005c7e983430d9a008c07c89af1262048c4a987b3067a2eac0288e72815f2ed45db8baf176200640228e0f00461b343268a230f52005c7e982cf068607dc069907100ee0f2c1e1852d0b2e159c0178b05097e02cc2878ba5041e25e405b8b1b02f501de5d88a230d9a005c7e98023002619341448077016a02c4054c1ff10f6174c51b861680ef0a242b38bb1144607dc00b8fd306861b3401180130c9a2ed405489af099e048c03b895281530a245d88a230d9a005c7e980230026193458a809d09fe10340588107171219dc02f8616808b005c7e98baf059e07dc1a186cd176e008c3268bb3005e01140318bb5143a2f6c8468dbd0cc101165d986cd002e3f4c011864d016204a4009864d002e008c7e98bb3081a2e24366809d016219dc30b805f07fa0fdc5db802f175e07dc1a1880300121eac3a38bb5097e01145d68b19174a2624410838d074e14b40988f7d0a1101165d98bb5097e004c326801700463f4c2068b890d9a027405886770c2e017c30c85f507fa0fdc0178baf059e07dc1a18f030676159c29683bd0a1201143d380d3034606d45d28b9b1aee363c7a682411be101165da84bf170a2004001859f17022e0c370862b0b46089c5cd8b8b04223df471f854d01d21a643eb8ba5085e14dc29881710df634d200ac015029201147e4401597222e2406b8baf059e07dc1a18b8500062df45c083c304d209ac1d4805b00c2019c06680c91ede03bc0cb812f174a1dbc8048b990176030407b811f017a087c00a407f97622d1450e86cd002e008c009864d10f607fc065807e808b005c7e982cf0686008c009864d029219043bb87710c7a18dc08286190276174c8354019976200640228095143a2edc04180171fa62ebc16781f706861b34011864d01522eb44bc83cf02422ec400c8045012a005c0548979174a2eb41e780af1fa62ebc1a18bb7076e0f0c08483870292034c0a988ef11da2e240188e310ad22ea484f80c1173221f475d41539762) ((.seq (ReplayFast.packedGroup 6 0x1d1c0078f590d9a015c4988d751e263ba4042801f0ade031c718855d04d2152c2a881351f16084c267862d1736043c4da8acd0dd5031e5da837b001e289c3668ba9042a21cc5c8813503ae154c2a54085802e3ab40078fd30046004c32687490e8e0b0c1648bab1752223c3f481bd0b821f345d2401f97622ed402a86cd0032003c5db805712623c4c7748d75002e00dc7568641144e3f9c3fd864d02120dec01180a500e63f4c05b803101061d143a38f5900262e045c18b7d16fe00445ef8cbf170a2e1c00f858f04d215fc09a85330a6e14d42ef88730c5a0f345d4861b1a92087c2fa8c771ca631c4027805b18d6099c6328b46803f3ab43fd8bb506f602943c48031170a000c5be8b811c62094c12a8ba9044a088c1f881bd10e62e9475d8135033e2e642a981911812119c675801e80af193400b8023176200dc052801900aa02dc0ab8ead0c82289c7f387fb176e04243c48073176a3f4c01880330e8a1d1c0078f59017a04940238e3102622ea402b82c3037a3bfc5d280851731011e00b8fd300622edc0418023002619345c08b8316fa2dfc0088bdf197e2e145c3858f04d215f429985370a6a0f346a48c7718e231ac63281350bbe18b462d861b18aa17d46748c411906031c133804700923d2209ad0091d7620da098c0a502ae3ab43fd87890062020c0078b8500062df45c08e3104a609545d48215044a088c1f981bd10e62e445d28ebb09d62e6407a8569028a25c2092c8ef15ba26c205ec0a502ae3ab43fd8bb7144e04243c480310106003c366857b0b12163c7188ba9042a06f44398b91174a3aec0eb819f17323b5407a8e60816f2ec400786cd002e008c009864d171216a44778d750d02186424080ae806f01cc00b8bb100322edc0418055001e3f4c1a181f7059e048c4778b89006200dc069815700a60eb4781839b070e021c4bc8eff1dc224c45d28b99009a02160cf8cd480a72ec402a88ef1712055c00b8fd300620d0c5da87450e8e00640078f59144e1b34011864d0782159c2cb83c31c6208545c881d71b76067c5d28979017202da01bc01717623f4c02a864d0032289c0118bb7176a048c4778b8900620b3c0fb834300e6020c01987450e8e003c7ac86cd168a389c11380bf006e021445f864100a624c42b78f131dd2152c2ae8e3108760492042cbb5044e0b3c00b80230c9a200400488dd061a18cc5d28979201234344308863099e25ac5d487510109014e5da88bf00a61d4c33e80bc80a7389c167834317062dfc78b8cc9011222245d582c107862eb47398053075902f65da8227059e18bc3ac8ed7010b2e441b8855d1ca900de5da822700622ec40fb8a27176e020c00786cd10ae2004401800917062dfc04284cd099e2e6c4da87510ea600dc4988f131dd2247c05e8f1719122eb44c2907d200502f60078a2717062dfc46e905710c6195c5cc40378ea22e440a887531c4e00c41678343176e020c5c18b7f025e15ec02985890b1e38c45d4808911ba218c32b8719173200dc09b4089859e0d0c5c18b7f117e1904664843b175502161678bb103ee0d0c5da86cd176e2e140018b7d170202144988f131dd215242ae85670b3a38c412983ad0afe049411280cd019214dc29a8ea70179021616781f706862ed45db8b8500062df45c0812f0af60334064859d0b1e152466e854d1c62094c12a8f0b0a6e14c41128223046e02f2039c64d002e2ec400c8a2700462edc5da808300661d143a3800f00aa3d643668fd300260a2474489af1362254c49884cf1dd2048c0528fe71d5a0dec40581090ff601cc2ce8591010a1524121824b066609440eb8bad172233bc4bd821512222eac737859280e72edc0418072810b2ed41bd8ee90d9a2e140018b7d17021d243d5859d0b1e16442ca85490aa233ac7c581d703b214cc29a8b91042a2444164821f11020a3c14382f9060618b402c8039010a096416e827d01120b6411c827682472edc5d880190d9a3a244988055004600cc00b8a271362020c0078fd30f561d1c1a181f7059e048c0698b2f025e3c0c1cd8387175a25e440f8eff1dc22e9408285f5173217040268edf029a067c698412f99360eb2091cbb7176200643668e891262003c513895300aa008c0198017136226bc041864d168a389c09180bf0b3a01ce0a0897b0af500ce02a8bb10032289c36680170046004c3268033014a3f9c7568b150ff601cc0908019002e00cc5d880730c96051c5138fe71d5a1fec0588fd306961d143a3800f00aa3d640118b8316fe190470a8ebb020a04d409d8eb680e72ec400c8a27002e00cc7f38ead0ff602c43268023014a015458f8b15176e00bc7e9834b001e1b340098b8316fe1d243a28bb5097e01cc3d481eb0c6622045858215172204bc287856d0a2e15247748a210fb203b42e38b9b198a1862097c01317062dfc0df81a3036a2e245d28b9b0e4617bc73f4073976a12fc326801700462ec401980a500aa00647568b25144e3f9c0588b1f176e00bc7e9834b0e8a1d1c0078f590d9a020c039850f0ada166c291857b126235d47898b891dd200c42a48e3103ae08545c840738d9a008c00981bf03462e245d285a911de1a0437e87228067005c5d88fd30696015400c8a270d9a2edc01180130c9a0b3c0778b3116de383c7138083017e01cc0a38dcb1b86032c10f8b9b1722) (ReplayFast.packedGroup 6 0xa2447780ed171209a401882531caa0ccc67c8bac804b008c5d88019144e1b34326801f0f523ae40198055002e3f4c5db801317062dfc012803d1fce3ab431987fb008e014c01b89b500d2015c1998bad19122054108861a80d3055c0f580171fa62e0c5bf806905862eac77f889900ee2e6473f821d027a2e6c0d8821a80af2ec400c8a270066005c02a80230d9a193400f87a9007a3f9c7568037136a014c02387fb176e04243198eb9004a2ed47e9801317062dfc02b858f05360b04134826b00e601dc03f8b9b042203b430d8b910c72330203fcbab043e055c01887fb06f607ac5d8800f144e1b345db880300122e0c5bf8751191239fc5c88bad0c7e00fc22384f5045a0a1c0968985199a1f4c5768b9912ae1b0c4fb820f1a7d01de5c18b7f1132332473f874d173603b45c8407380ae0cbc13482c10b1e15745d88019144e0154019801700461b34326801f0f5200f47f38ead006e26bc4da80531d72011c0ab8fd300621fec5db81090c662ed41bd802503d6003c0098b8117062df45bf801117be2e1442b8801100600245c38215172203b45cd874b191239fc60c8cc9175a18fc31c8c61175613d430c8c69045a26142e38c6f1d460c9c66680d511c20b545cc8ee9128631d42a4854b0d7a13242998d3f18f6083c64084690af500de3fd880b006d015e00b8bb11fa6006451380550066008c366864d003e1ea401e8fe7008e00c43198ead176e3ae401287450e8e003c7ac8b8316fe015c108874b191233244f340579762006451380550066005c01186cd0c9a007c3d4803d1d5a3f9c3fd87450e8e003c7ac8fd3176e3ae40128047006238c45d480ff006e26bc4da810900261d2430b861b0b82171c31c881501aa2eb445889431c661fa201bcbb5002e008c009864d100200245c18b7f099e00da029c633002e008c009864d0b5223bc30b89af0dca0842023c6330d9a005c01180130c9a2e242d488ef0cfe185c4d786e3042100f65db801900aa00cc011864d17621b3400f8eb9144e1ea40128017001e3f4c009859f17061eac3a3834303ee0b3c58780d3007a0eb4781839b070e2eb44bc8fdf11ba3bfc770881f12f62e945cc81050b8217d409d861700be36b437289af11de2e240cf8100807b0064011864d17621b3400f8eb9161e005c7e982cf06862edc02a8033144e1ea401287450e8e003c7ac8567078607744778053171204f40f9803117322e9412a8eff045a25e2012cbb51762289c00b802300261934400800917062dfc14489af099e00947f38ead10161fec01bc96b1cfe1b9408f4025976a133c32680171762008c0078fd300262004004834303ee0b3c58780d300ee25ac1d686e507360e1c82c8616803f1d143a38bb1002e006400780551eb2289c7e98bb70c9a020c05b8031003e051c0128789006e0a24477803d1fce192c15a8865174a3aec09a8b9904d238c41998bad19de2eac2378084807b00dc14480250f12005c5d88fd30032007c0a382c900aa02dc0188bb701061d143a3800f1eb2289c1a181f701a62ccc72a83c3075a3c0c1cd8087017e3f7c4a18741131a277a01bc01f006601545d88019001e289c3668017004626bc4a989cd02463f9a012cbb10032007c0a380171fa6015405b803100661d143a3800f1eb2289c3668bb70046193442b880317062dfc08b8b4500fe389c6e58dc306861d8c14488ef17362e447188151007e035c134826b0256043c487819712ae2e94498876f0ee224ec0758e02803f005c5d88fd30032015405b8031176e020c01987450e8e003c7ac8a270d9a008c009864d170a000c5be8b81176a01cc01b80a51fce3ab41bd81090ff619040ab801f066608ac5d6897919de2e945d5819f0586011c498846f1aea3c4c5cc8ee91d7621cc3168ba90c3617d440a89b5099e015c12b855d053609a41b38549051e0a1c01281cf042e0a9c133803c80af2ea41618bb5170a000c5be8b81053e08c4156828f0abe15242a881cf042e14d414982950079011e00b8bb11fa6167c00080190c9a00dc513801f06662eb46778bab058601544bc8ba504563ab43208fe70ff62edc0848bb506f6008c052878900e602dc018808300661d143a3800f1eb21b345c28b8717022e0c5be8b7f00222f7c65f8c3f1892314442b88011006002402b812512f613ac2788047136a238412b84cf101625ac11880850bbe21cc31686310f062ea40638587052e15f429985370a6a0f346408cff1a92318463b8c6918e231bc6358c7518ca31ec59a84431d922812063cba509e213ac0cf8157176a00c45c2885700062df45c0800917062e1c088810f0302037436a86f102da03b46c480e11722359466886a904ea14cc2a4868d07d502160ab8ebb1cee04d202bc01717623f4c00c864d006e289c00f8333175a33bc5d582c30046029402a80b712f22e940cf822b02ae3ab43208fe70ff62edc0848bb506f61e240398031010600cc3a28747001e3d643668013170a20040018b7d170200245c18b7f0af616742c385890b16163c2c88ca904ae3aec437823110e618b43188ba90c2e186c2d485f5102a043c0c489b5099e25ac71a80dd02d62e443788cd102be0a3c143855106be0a8402d84950079007e326801700462ec401b80a50032015405b8157144e3f9c75687fb176a0dec3c48073176e3f4c01880330e8a))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x19342cf8b8316fe2e242d48f610c32185c02f804900b62f0446a8d291a5a0424406862d1b5a1fec0ad8dc120123aec0178ba5020a13dc0fa405b8f621fcc5d58ba908b2087c749849080930e745da834f176e215c401803b092212bc024865101a60eb402bc39b070e021c02ac0f3127901265da834f176e2e2401d84910ad6020c5128227018a38fc72484cf173626d43a886e10e062e443418ba502aa3f1c27b80871b8100ee5e088c71db1007e5da80170046004c326880100123cc41448f670816007a01bc033176a0064008834f176e005c7b880230c9a2ecc7b4802f097e32142b6852f018a070c248822700e2056c5e08ed9118a1e72019cbb5003200441a780171f2e2edc7b880230c9a200400486cd1f6e0094513803306860ccc1a580a51fce3ab45d98b1302b62c7459187fb12f2124c5d2856b0b3212640f9857b167626c44da88ef1296133c4b58037171215243d48031033e075c09a8e75172218c45658cac806700445138019004a2edc7db86cd176a0d3c00b8f971ee2008c009864d17062dfc0198eb90f522cb40ad8b0303d63f9c7568493163a18cc01b87fb0ad6166424c84a5095a152425f84cd1766014c4da8b9b00ee2cec6448099175500ce008800f144e00640128bb71f6e1b345da834f002e3e5c7b880230c9a1d1c3a28083006600ec7ac81590062124c2528e31042a2e440eb8049014a3f9c56c81310179012600c8025176e2ed400b8f7100220d3c7db803b02b2124c2cc856b0106289c36680230c9a2de41b58b2d0a92389c26780bf16ee26d201dc011001e289c00c80250d9a2ed41a78bb7002e3dc401180130c9a20042cf8b890b5218644778d9f0cfe120437e8105007602bc359895f0bae010434e8b911716055406c865f1c1100ce0088a27003200945db8fb70d9a2ed41a780171ee2008c3268bb3005e321401a859b0a5e056c2bd8205070e045a008cbb700322ed400b8f71004619343a28baf06d600cc02e801106860d141988ba7089a3e6c76d8bad11ce1ed46c98ba917563e9c1c3856b094e12bc1d2805b01a60a1c3d382ef0479004600b80191ee22ed4008805500662ebc1b58bb710ae200c03f80490062029c25784a507560e1c1c6808717563b6449e85bb00d1012600b8bb700322ed45d7836b006600447b8805500fe017401180130c9a2e242d486190c2e017c024815b01a60a9406d404997121b245da8baf06d6167c3cf87a7009223e44c78057095e03640318b910ea21762024cbb5044e2e2436488010b3e2e0c340867f0dc201242d18b8b0bb212fc5ac86991d221f5a02ec01700323dc45da801100aa00cc5d7836b176e2e140018b7d1702020c02e8343068a0cc45d3844d11d63e6c4bc88e71b261ebc5d48ba51f4e2eac2cc84a7095e11641c38ba10af615f402d80cd019213c471e828680bb005c00c8f71176a004402a8033175e0dac5db80230026193403f807317121b242d480670c32185c0ad80d300be41c402e84af11f2018c245862d1f4101fe5d78ba71dda23ac47c87af17122eac0538387095e0e9a033cbb70106005c00c8f71176a004402a8033175e0dac01180130c9a167c5c18b7f00e62e2403385a90f3a389c30c8617044e18ac4e3863700be30d402e88f900fe02042ec880d1f421d4437286e1019e2e444da868302aa25ec2408dc1015e021a040cbaf06d61d243d580631c4a12bc7e5407f91f22ed42cf84bf132e3a4402b8ba9095e09cc0318b911b161762039cbaf176e215c4018031014e12bc25283ab070e0e340438bab1db224f435d80699dc21ebc3d68e551751019e3c3801700323dc45da801100aa00cc5d7836b176e008c009864d0b3e2e242d486190c2e017c02e88f9131e015c25784bb01b22e645c880630bb2203432d853b10fe16cc57f4063975e3e042888b97091101765c48baf06d600042cf8b871dbe19fc24086fd0c6a021c1d383c5095e03645c88b9d0cb617647c085110912087c02e8067172e2ef45a5828680af2ebc1b587ab0e8e390c1d58fcf175901565d7836b17660d14031401180662ed45d7836b176e006400b8f710046004c3268f3105123da47b3840b00363bb45c4834307f60fd42d4867f0c32185c2fa805f002201243d380d320e20f041e284af023602044bc8ba51dca2e72024cbb51706089c04f86e10b4608445cd880f1f0203a426689b31f4a15643848165174900465c4867f175e0d0c2cf8481176a0dac5db8b85170e2e045c18b7d16fe00445ef8cbf187e312462888571002000c000880300121d243a38083015e1bf431b8087174a04142fe83a70ed61acc2b38597078a12bc6f0808111c22e445ce865b099a17646318f81190215242a88c7b0392078429a8cff1d16318406483b518d201246378bab0fca228463a4033976a2ebc1b58bb70032005c7b88fd30d9a3edc1a1802500c6288c0ef803d0066383a01ecbaf02b6034c152849280672edc0418bb500321b3400b8f71175e3f4c1a1836b004a018c51181df004619345a28e27044e02fc1d38567095e392406c90ae804b1b345da80170046004c326880100120a247b48f670816288c00fcb89135e16a433f84cf0c2e203c78c4019802e008c3268b8316fe1d1c3a28bb11fa61b3400c8a27001e01547ac8033003e3ae43d48025028e39f43a7875503fe0b2410f8b911736) (ReplayFast.packedGroup 6 0x2ebc0088f71005e01240ad80d3006e2eb403d84af082d00de019864d00462edc00c80171ee200445d78043002a16a400986190c2e00bc0248adf01a6020c58d8d77174a015401b84ed1f5602cc2f084c5173501565d28b25010e3f7c7e389971dbd012650c88010b3e1a5c68d879d17362e445c58a37098a05540818ae70a5e1a0c28786fd03362e9200ac04300322ebc00880171ee23f4c0fb8049171200c402a801501a62c0c83883b7078638c45d4909f018221f409a4015802e3f4c5db8083008600440198a19175e008c3268b450d2e356471387630ebe2e6c05f801480ab005c7e98049171200c45db80191f6e020c0218011006628645d780230c9a2cf45b18119168a389c7e48f11017e194c0604049975e07dc5db80191f6e020c00880331432005c01180130c9a16a4477861700921ccc4d8887b0b9e032c2ef80d3167602fc6b04049967a2dc40654043802200cc50c8bb700322ebc00b8f710046004c32688010002167c5c18f3105123d9c205801b1dda26bc4d8887b171212041a189630b5219fc5cd86190c2e02d42028b8b0f1a17d4384805f1b5a1ea43ce85dd0bfa2e9457b808302b6034c4bd821f02d100ce00c8baf0022005c400880317663da41a28033008a010c00685cb0d923b6c04583551206018480086528087005c5d78045176e2ecc017834500323da40088f71004619340218bdb01a6372427681bf0346083c6b080fd1711010e00b8baf008a00cc5db8bb3005e0d1400c8f691ee2008c009864d0e921d1c041803708b6116476c845d17322eac3b785bb174a1fa42e987af0c322e9c0218d8c808b2edc5d9802f100600241c180a08087004c32680170046185c5db8bb3005e0d1400c8f691f56178c06840378af637042cb900e8067006400b8f69002202540224011802e00647b88bb70c9a2ed40088f97069e00cc01b834306660d2c5d68bb3144a25e400f8cef174a2eac22c8491093a010c32a86c917322fec5c440438032005c0088f97006e0d2c5d98a25003e2ed41a78bb71ee200cc326834306662eb46778bab08b21244253856b0456008c400880317062dfc02180490f5207ac06284cd099e2e6c4d78c89187a015464c404980322edc5da8011006600dc00b8f9706962ecc512801f069e3dc4326834306662eb46778bab08b212442b584a70086056c24e849912f22e9411580231002200c0418049171200c4031810900ba340c2d584f7120226c2031c019002e00447cb803706962ecc512801f176a0d3c5db8f71006619341a18333175a33bc5d58459092212942538979174a08ac1ce8c3d061a1fcc3fb8d0317520a3c14e825680bb004c32680170046185c30c8f97171200c45d98a25176a20040048815111226d409a84cf101e17844b5404982b6193400b8bb3144a33bc5d58ba5176a008c0098801001216a430c861700aa20544448049136a32a456984cf12d6178475d40558026193400b80230b52185c02f8a25073a2ed41a78f7110ae20042cf8c3d11b217343f985d9175224946148f4f17210126009864d002e008c2d486170c322ecc5128bb51002002440a8889136a133c407896b0dce17843418ebb0209010e00b8f9706962ecc512822b06860e745da8f710046004c3268b8316fe34b432885d30fe6089c30b8ba9185203143158b9105e21d442e74037802200cc1ce8bb500320d3c00b8f97176e3dc401180130c9a215c4008b8316fe1d243a28037144a007c02d80430092174403885cb0d921b1419c861903862e245c88923043e00fc253849b094a00c46148c9f04a61f7c5cd8afb169e218c3d18cc511a901260218bb70032005c7b88bb500223e5c1a78033073a00dc512801f00b6008c009864d17062dfc3cf87a902b607ac0e1856b0b3212bc25284ad018a12fc26684cf173626d43a9874b009223546948cf9021233243fd8bad175622c427a80990c7216ac6cd4049976e215c40180d3075a00ec02b4043976e006400b8f71176a00447cb834f00660e7401b8a25003e016c01180130c9a020c02185d100e2195436486c50672185c0e18b9917122e4410f805f0956129c252845b0062094c6148b53169e2d2c46a82f90212133c6e08b511369010e5db8019002e3dc45da80111f2e0d3c019839d006e289400f805b0046004c3268b8316fe012402a804300623e9c46a8d291a5a126425287fb026a21cc3168ba90c2e16ac718405b8fee016a021c055002e00647b88033176a00441a78bb700923e9c252849d0b323e5c0188037144a007c1ce8023002619345c18b7f0b523d8430b805b04a638c412a88d51a5234b411282231752042431687fb0f12059c75d8ba500862e6202ac01700323dc40198bb500220d3c5db80491f4e12bc2cc856b006e0e7442b880300ba018c06983ad07360e1c0438ed900a9018e5db808300320044512801f00662ed41a780171f2e008c009864d1002200c0048b8316fe19447138227018a38fc72484cf173626bc4da8753120216ac6cd8b5f0c6e346438189850f0622247d58e5d01e5017600b80191ee200cc5da8011069e01247d384a51f2e00c401b8a25003e008c009864d17062dfc3a487ab0b522b5c7b086190c2e19447138e310c6e18ac4e38627175202244318e2480932edc0418019006e0044512801f00660e745da834f002e3e5c7b880230026))) ((.seq (ReplayFast.packedGroup 6 0xccc1a58bb312f22e9432683430022287c5d68cef1756332c5db8019005e008c5c18b7f0c963f9c0528ead03e6224c78880eb0f521dac082801b0276009c0428b88804f16a456c8d9e800f005c00a8f97002200647b88033005a023c5d4821f000e003403886cd0d8a36ac5c88c29065a129c2444007806e005c00a8f97002200b40478ba9043e00cc5db8019005e287c7b880230026193442b88010076056c245852f094a333c30c8617004e39f43d480bb12421d7c3aa8a371766084458b886d101e278431c80071e21009e01d8037176e006400a802f004e00aa017c7490e8e4042015c017002a3e5c5c48031176e020c00c815b002200b40478ba90066287c7b8848b007a12642528e310fee34a443288770269009e00a8019176e009c22c8fe91781009e3268013002e008c2d486190c6e00ec3c48bb7010600640ad8037002a3e5c008802d011e2ea410f8033143e3dc45c2800316fa2e045c18b7f0916129c252803d1ec2094c12d80590056009c16d802f187a23642e6837701d61e4c614873f07be1a8c5c8402f8032005c7b88033091612ac2cc80130c9a008c30b805f0c3200547cb8011005a023c5d4821f143e2edc0018b810f5604246e0857d005e12cc020896112ca0be417e836306220b62020cd0d136a20545d6403d8032005c7b8815b0066122c297802d0022005450f8bb70c9a2ecc0178dc10a0a3fac28581a31fae2e9201dc037002e004400a802d011e2ea40198a1f1f2e00647b88bb70046004c326885710022e0c5bf8bdb1a5a36bc6e58dc30ba61d7c5c889210c32185c19686370422173c02d8c3511b6203c1b98ef2806f00b40088015143e005c01180130c9a3f9c7568df310ca048400c864d002e008c01680a5002a3ab459180111f2e2c0c5db815b143e3f9c432864b1f6e023c5d4821f00663dc45c18b7f01061e2432090091d7601e40758b99020a2cf439f813b1c62163c14d84a50af6341c6908b3b172211444d889b50d4e23bc4b180e2805b00cc00b80151f2e004400c8f71176e0104016800d00e2172c36686c90d8a0d544ce848b17122e4410f84a7094a00c46148b4f04a500b65db8019002a01040198011143e005c7cb8f710046004c3268745006e00f40ad8b0100762e24018848b093212947188ba90fe61f544388b91135a2374076861707362e6c6f68043005901063a4874708b63baa016c03b1712005400b8f97006600dc01e8b010032056c5db80230c9a2ecc020802d08b23b645d6888f175500ee00a8033006e00f4587801902b6004450f80171ee22edc01180130c9a215c40185a90076185c51b87a90106010402b80439662056c5db848b095e034c5878a1f1b820eb4597836f06d226d476b89630c52173a020cbb71ee22ecc022802f1b8100f600c80150022005c7b880231b5e372c6e1876317362e440aa832d0912126c01e8b8901ae2efc680804117521fcc1aa403d8032005401180111b862e440aa8daf0ebe02d45db864d17b6020c00b8f971ee2004c40088030b5200ec30c8617146e2d5457286851da2120405786fd120a021c5d28dc11f220c3201bc033002e00547cb801100323dc401180130c9a2db459681f7028e370c065821f16ca2e4430b8c290536333a019c011002a287c00b80191ee22edc01180130c9a167c5c18f3105123da47b3840b003626bc4d8887b1712258c2d486190c2e19fc2fa870900be28dc6d68ba5066e0e4438284f703e63f1c40a88d91db210140698087025d005600b80191ee22edc42b8803175e010c00a800d0b9619543668edb133a2e641a18c2708b612bc49e8087074d00560218033176e00645d78011002e3dc4011864d002a0d0c183834506622e9c2268eed1fa623ac6c9897911f21ebc0ac8ba517560e1c6b684af09320e9403080d30d2e346c5cd8e41172100560218011006628645db8019002e008c326801517b61ea40ad81eb0eb61d545c88b9b006e00f45c480a701ae06c424c849b1a0239d47cd8ba8807b00443268023002a2f6c0198a190f5200dc05a8baf01a600640ad8043176e005c7b8801310ae200c3a385a901b6186430b84af146e03ec83883a31cd22b4c5d68369071a021c5d586830be22ea476c893d0d721f3c788403780221d545cd875b17222ebc0698043006628645db8019002e3dc47e98fb703ee2cf41d0803d076e40a402980ec802b010c5db8019175e005c7b88015006e2e2405384af0092034c02a8fa9074501265db8019175e010c00a80371712029c24d849902b200440198a19002e3dc4011864d0d2e346c3ce8b9b17221d8c06b8d0117523e6c01880731cea0dbc0cb89ad0fae2e944e78dfc806f00540218bb700322ebc00b8f710046004c3268001170616a430c85f50c6e00dc02480d300aa116c22c84551db22f045cc8bab071a1ebc3d6876f07462ea42fe83c3102e2e9c5d78b8500062df45c08747043e194c12d802b004e399202acbaf01a6056c5db88571006122c2579071074639a41b4838d010e2eac5d4893d0d763cf2024c0130c9a005c01185a90c2e017c30c86370b3e17d45db8083008600440198a1900323dc40008b830e921eac34b8d1b0f3a064c2ec8b910ebe28dc0aa810312c216644da8703174a17f427b8fab102a16044df8e24806f004c3268017004616a430b8619002a010c0198bb70032) ((.seq (ReplayFast.packedGroup 6 0xe841db83c301da16a4477867f159e057201ccbaf176619842968a30806f001c5d88a11002e3f4c01180130c9a0a2406f80a9176500be010801717623f4c009800700de008c32687790efe233c3be877300d62e645d2821f0022009c09d802d00572e24015856918661a5c5cd402b975e0b3c08581f7005500b600380170046004c3268001170616a447786191b3e24242fa85fd016a36fc56f8dd4804f005c7e9800700d6087c3b98ba50ef22e643bf8baf059e042c0fb801300de2ecc0138b8900623834015c3b7028a09a405183a9003a0aa412e40278b5219340098017004618642fa8b83000e1df43b980010bfa185c5d98ba51fa6042c0378b7f018614b404d8e7909ce06347ef8503114613140948de48023001c467801717623f4c0118011013a04ec5d94021975e005c5d88fd3059e001c0858a1103ee004c03780230c9a2e140018b7d17022ed4013892d005a38e43d4802b03d62e2406180310ace14b41db83c3006e00bc01080f911da38c412982551752089411183f10fea3c4c77485490a9612f42ba841d07aa3594753847a806f005c5d88fd30512103407c8bb2806702ac05c87dc805b001c009806f1762005c7e9810b176a1dcc5d28009171200c400880190ef22e643b68027125a2ebc011864d01860edc6198e0d0ad22e6c07c8dd50ea623b40a187dc804f2ed4003801717623f4c0858a11175e07dc009806f004619340138e390f5207ac06185670a5a0edc1e1802b171200c4016802f004200cc5d284b10ad22e644958eff0d8236cc07c86d30b8202e430b862b0fb900ce5d7801717623f4c0fb80070216193401180271c7228443d481eb002601bc5da80c30ace14b41db83c300562e240168021005e00c4167897512f226d470b833d1a8a133c5d5854912523ba47894021976a2e24017815700620b3c5c2800316fa2e0458284bf1c7e06fc795825304aa153420d81110a1e0f9411283f30042377a017cbb3097e37a2016c3bb000e2ec450880171fa6008c144840d176626c407c897512562e9479d801c80572ec4009800700de005c7e9810b175e2ed432680231c72030c1e583bd14221ea40fb85a90c32185c2fa805f005600bc4778d23175600b45da8bb1162a12fc083402f8026193400b80230b52185c02f800700de3f4c0858baf176a030c1e1852d0ace07ac16781f7170a000c5be8b811766006451884bf1c7e2e945cd850d0a06153420d8ff10ea21cc437084d509c206fc5c88b95015a111411283e91ac900ae009864d002e008c2d4861700be18642fa800717623f4c0858a110512348c5d5802b176600b64d88e2312ee2112015c1eb1706103c25f85a30dc22b245cd81b502dd009e5da8baf002e2ec47e982cf000e042c0fb801300de1de43bf8773174a00245c480310022006400e83bb01460ea434483890e5d00765cc80f502961d243a38ca9026e2eac02687b320bd00460038773174a233c00b8bb11fa6042c508801300de008c144809d00222ecc4d88bad1e8604e2004c0070ee62e943be88cf176a005c7e9810b1422004c03780230c9a20040008009170616a430c86170bea17f4008801911de367c4b98dbf0d0e2b9c4dc84bf1e3100665d984bf018614b42868015831a140a008c0071422005c7e98023051202747118bb2800f005c3268bb700323dc400880151f2e287c017800706860ccc1a5822b011e2eb45d98ba919de25e45d58ba5003a003403886550d921b146d58b9917122e446148203053232a200ec011002a287c00b8f97000e0d0c1998bad1996008c3268b8316fe00743d4874f1e2233e444985c5012500760138017002a3e5c003833306962ecc4bc8ba50c9a0d0c0088a1f175a33bc5d58ccb176e006401780230026200440180831f923c446d7802b003a2e24018808510ee234c46d85d30fee186448088151361007600c80171ee2009c5db8015005e008c0088a1f1f2e001c1a18333175a332c7e48f111b5e056c015848b093a129c42b88030c9a33bc49f8b37185a2f5c5e58c2301060d2c5d98979174a167c5d5808f175208ac0098b830b52186430b805f003a2364436837710ee36b46148ebb172204146548ada803b0d2c5d98f61094a127c24d84a9094e16645db8a1f06860ccc5d68ccb1f923c446d7815b01062e942cf800119de2eac0478ba9045600bc5c2880116fa200c5c0800917062dfc3d58745170e042440a857b0afa26c44da84eb09e225844b2896311c22e6c2e78dad032a177c31488d30f061714016803304ae08c400e82df06c6305c60a8c0717fe2fe401b803d17a600fc34f803b087e01045f28d4918ee31c46358c65166a281401c8c12808303841f3403f9736065433c80e902de05cc10b818117c62f7201ecbc7009e2c4201dc6a50d5a1a1201bcb9b1752000c5be832d007e074c145816f02ea108c07280e700e9007625384ab1752000c5c087ab18520bec00e835d05b100ce0288245055d007625284a717522e14001859f16fa2e0412b823105b600e4143801d07be197434f402d9736056c5d58ba900062df45c8832d007e30a40e98d01051609fc096817501ca039c213823100e900ae00b80151f2e001c1998fc906962ecc4bc8bad0686004450f80190046004c3268b8316fe0a24205801b13622e2408285a90ed618640758f82804f005c00a8f97000e) (ReplayFast.packedGroup 6 0x13002e001c03780031f2e000400680710b96195436686c90d8a3cc43238b9917622e245c882c308be012c0d48031091e01b419c4001800e005c0018f970216284c009806f004619345c18b7f00023dc400480050016375420f879f173204740a78bb5073a0d3c113800f002234ac6968bab0fe61fdc22f8ba9091e087c74940119d562ed41a7839d091215ac25780c51c7e0eb42678381136a27ac47a400f8ee62e945d980111ac62eac47a893500690016004801700023dc400380031f2e042c50980230c9a2e0c5bf87470e8a003c7808015000a3aac7ac80191c721ea45968b3d1fce3ab43198053008e227444686671f7239fc7198021172100663a28747002e000c007864d0046001c7cb80011ee2002400a80051eb23aac780810b0ef21dfc4678773173204ec5d2845f1c6609b400e8b890b52367200ac003001e00040038a13002e008c3268b8316fe005471c87a9165a006200ac001000e000c50980170046193408e8c1b165a3f9a002cf010216284c5da80111c721ea45968b031afa00145d6401197661de43b98b99174a053c22f8d630069002600080070006284c00b80230c9a20042cf82891ed23d9c205801b003e26bc5c488cf1cfa258c2d48c208003001c00180171f2e004c03780230c9a2ec400480011c72004400a8024804300845cd4025800e000c5d88f01002e3e5c0088eab045a008c509864d00021ea471c80090586042c0098b8316fe3f9c7568633113a22347dc8e7f17222e6c10886170b523e1c010c26901d900567558bb11e020b0c007810b03ee2c3c5988f03075a159c1e180b9012d004601180070006284c32680010f522ec471c8009002e3e5c78082c3001e2e0c5bf8011028e087c00a8019993a3ab200ac75517362ecc003801700063e5c0858023002619345878a371462185c2918cce80232ecc01180070006284c32680010f522ec471c8009002e3e5c78082c30216004c5c18b7f002235f47f38ead175a18cc44e888d045a39fc5cd82111462185c2918f8680232ecc5d8864d0046001c0008e39176a12fc0018a130f5207ac00480171f2e3c04161800f0216004c03787ab0e8e07dc00883ad1e060e6c5d68ff110422e9459781a30a1a14842b685230a4a03dc4ab892b1e762e640a68dba8023000c5d8864d0046001c71c80171f2e2c045d98bb5097e042c29683c30a0604340d18ff117490006004801700063e5c0038bb11e020b0c007810b002601bc011864d0e8e1d143bc877f119e1dcc5cc8ba50096000475580b71eb204ec0a580f51c6609a41368263195204fc4968d750ad230cc0898dd51736049c8564001800e1dcc5d28009002e000c7cb8bb11e020b0c007810b1426004c03780230c9a2ecc6b1800103ee004408e8c1b03462374282839b1bfd0006003800317623c043bc8b9900961df43b6800f1426005c326800117062dfc6958ead1b4632444fa85d71fa23a22008cbb3176a12fc3b98ba51ac62ec478082c3001e042c50987ab0e8e07dc286856d0a46149429680f7075a255c781839b13d63f72004c01700063e5c0038bb11e020b0c0078a130046193414480111d12348c7918e39125a2e640258009176626c475589e9045a3ab44cd8b0f0ac2025a004cbb1000e000c509801701de02c47f340038026001c0378017175e000c00685d100e2170c2e586550d9a1b243628f311db63bec4ce8b9917622e245c8810b00621e540d4848f0672129c25784a500da087c71883a9009603c46144003975e004c003806f002e008c3268b8500062df45c080211ee200240058dd5003205f45ed8bb31ed22ed41a284bf1a4a0dac11380150ace14b41e18ba51c7e15346428ff108563ef477388e708661384259802917562e9c7538d648033008c32680070012002c6ea801700423dc4009806f0ef21dfc467876d0efa1dcc5cc801b174a053c00c8bb50eb61d7c3aa876317222e6c046802517661f740138b8901ea035c08a8457026605142478d0117d21612013c007002e008c009864d00022e0c2d486190c2e01942fa85fd15c628da012c00b175e0d1470080908033053c5d7836b002a10b42578cbb09162e44231845f0eb202aa00acbaf17660d1425f8d250a5a0054642400980422ebc009800700de005c011864d1fa6284408580091c721ea40ad8b1303d6030c2b383b7078612bc00c80250eb61d5451b8b911736185c2d480ec804b00640038a1103ee005c7e98f7100462ed40ef8549092638fc72484cf08fa2ecc5cd89af0ea61d2c019401980460a242058025171202d47574009802e3f4c0108013000e01bc011864d0ef21dfc467877d0ee62e6400d8ba5003204ec004806b005a087c01540098046005c7e98007119e008400d801902761dcc5d2877917321db43bf810b1ee2004c037864d176a00245c480c301ea0edc1dd84af0ad230cc5f48dd517362eac79f875300f900660038773174a005c7e9810b002601bc0138019176900865d78013000e01bc00b80230c9a2ec47e981f71422042c1678021005e38e43d4874f016a1d6c3af875517222e6c01b80390fba))))))))))))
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
    (h : ∀ a ∈ xs, Replay.Sat f (Replay.readBits 16 a)) :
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
  rows.all fun t => decide (t.1.good root) && (prune t.1.val cut == Replay.readBits 16 t.2)
theorem checkAppend (cut : Nat) (a b : List Row) :
    checkRows cut (a++b) = (checkRows cut a && checkRows cut b) := by
  simp only [checkRows,List.all_append]
theorem checkJoin (cut : Nat) (a b : List Row) (ha : checkRows cut a = true) (hb : checkRows cut b = true) :
    checkRows cut (a ++ b) = true := by
  rw [checkAppend,ha,hb]; rfl
theorem rowsSound {p : Path} {w d : List Nat} (h : Sheet p 6 w d) (c : crossings p=6)
    (sub : root ⊆ d) (cut : Nat) (rows : List Row) (checked : checkRows cut rows = true)
    (hf : ∀ k, cut.testBit k = true → model p d w (k/2) ≠ (k%2 == 0)) :
    ∀ u ∈ rows.map Prod.snd, Replay.Sat (model p d w) (Replay.readBits 16 u) := by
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
def cut : Nat := 0xa000000000200000100000000002000000000000000000000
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
((.up 2 [1, 4, 10]), 0x2a02402803),
((.up 2 [1, 6, 10]), 0x2a03402803),
((.up 2 [1, 10, 34]), 0x8a05402803),
((.low 2 [4, 6, 10, 18, 34, 66]), 0x2082102202402803004005),
((.up 3 [1, 11, 35]), 0x8e05c03803),
((.up 3 [1, 19, 35]), 0x8e09c03803),
((.low 3 [4, 7, 11, 19, 35, 67]), 0x20c2182302602c03804007),
((.up 4 [3, 8, 20]), 0x5204404807),
((.up 4 [3, 8, 36]), 0x9204404807),
((.up 4 [2, 8, 20]), 0x5204404805),
((.up 4 [2, 8, 36]), 0x9204404805),
((.up 4 [8, 12, 20]), 0x5206408809),
((.up 4 [8, 12, 36]), 0x9206408809),
((.up 4 [8, 20, 36]), 0x920a408809),
((.cycle [4, 8, 68, 72]), 0x12222408809),
((.up 5 [1, 13, 37]), 0x9606c05803),
((.up 6 [8, 2, 22]), 0x5a04406805),
((.up 6 [8, 2, 38]), 0x9a04406805),
((.up 6 [8, 14, 22]), 0x5a0740880d),
((.up 6 [8, 14, 38]), 0x9a0740880d),
((.up 6 [8, 22, 38]), 0x9a0b40880d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.cycle [6, 8, 70, 72]), 0x1222340880d),
((.up 7 [8, 3, 23]), 0x5e04407807),
((.up 7 [8, 3, 39]), 0x9e04407807),
((.up 7 [8, 15, 23]), 0x5e07c0880f),
((.up 7 [8, 15, 39]), 0x9e07c0880f),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.cycle [7, 8, 71, 72]), 0x12223c0880f),
((.up 8 [7, 6, 72]), 0x1220440780d),
((.up 8 [7, 4, 72]), 0x12204407809),
((.up 8 [7, 16, 72]), 0x1220840880f),
((.up 8 [7, 24, 72]), 0x1220c40880f),
((.up 8 [7, 40, 72]), 0x1221440880f),
((.up 8 [6, 4, 72]), 0x12204406809),
((.up 8 [6, 16, 72]), 0x1220840880d),
((.up 8 [6, 24, 72]), 0x1220c40880d),
((.up 8 [6, 40, 72]), 0x1221440880d),
((.up 8 [4, 16, 72]), 0x12208408809),
((.up 8 [4, 24, 72]), 0x1220c408809),
((.up 8 [4, 40, 72]), 0x12214408809),
((.up 8 [16, 24, 72]), 0x1220c410811),
((.up 8 [16, 40, 72]), 0x12214410811),
((.up 8 [24, 40, 72]), 0x12214418811),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x2201401802002203806008),
((.cycle [8, 16, 72, 80]), 0x14224410811),
((.cycle [8, 24, 72, 88]), 0x16224418811),
((.cycle [8, 40, 72, 104]), 0x1a224428811),
((.up 9 [13, 1, 25]), 0x6606c09803),
((.up 10 [12, 14, 42]), 0x740c815),
((.up 10 [12, 2, 42]), 0x640a805),
((.up 10 [12, 26, 42]), 0xd40c815),
((.up 10 [14, 26, 42]), 0xd40e815),
((.up 10 [2, 26, 42]), 0xd40a805)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 10 [2, 42, 74]), 0x2540a805),
((.up 10 [26, 42, 74]), 0x2541a815),
((.low 10 [9, 12, 14, 2, 26, 74]), 0x2282501a01c03005409004),
((.cycle [10, 12, 74, 76]), 0x2540c815),
((.endpt 9 0), 0x8a903),
((.up 11 [12, 15, 27]), 0x6e07c0c817),
((.up 11 [12, 15, 43]), 0xae07c0c817),
((.up 11 [12, 3, 43]), 0xae0640b807),
((.up 11 [12, 27, 43]), 0xae0dc0c817),
((.up 11 [3, 27, 43]), 0xae0dc0b807),
((.up 11 [27, 43, 75]), 0x12e15c1b817),
((.low 11 [9, 15, 3, 27, 43, 75]), 0x22c2582b03603c05c09006),
((.low 11 [12, 9, 15, 3, 27, 75]), 0x22c2581b01e03005c09006),
((.cycle [11, 12, 75, 76]), 0x25c0c817),
((.endpt 10 0), 0x8b903),
((.up 12 [11, 10, 76]), 0x640b815),
((.up 12 [11, 28, 76]), 0xe40c817),
((.up 12 [10, 28, 76]), 0xe40c815),
((.up 12 [16, 28, 76]), 0xe410819),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x2301601c0200320580a008),
((.cycle [12, 28, 76, 92]), 0x2e41c819),
((.cycle [12, 44, 76, 108]), 0x3642c819),
((.up 13 [14, 15, 77]), 0x13607c0e81b),
((.up 13 [14, 29, 77]), 0x1360ec0e81b),
((.up 13 [15, 29, 77]), 0x1360ec0f81b),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x2341681d01e03806c0900a),
((.cycle [13, 14, 77, 78]), 0x13a26c0e81b),
((.cycle [13, 15, 77, 79]), 0x13e26c0f81b),
((.cycle [13, 29, 77, 93]), 0x17626c1d81b),
((.cycle [13, 45, 77, 109]), 0x1b626c2d81b),
((.endpt 12 0), 0x8d903),
((.endpt 12 9), 0x8d915)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.low 14 [16, 10, 6, 30, 46, 78]), 0x2382702e03c0400740a00c),
((.low 15 [16, 11, 7, 31, 47, 79]), 0x23c2782f03e04007c0b00e),
((.endpt 14 7), 0x8f911),
((.up 16 [15, 8, 32]), 0x820840f811),
((.up 16 [15, 8, 48]), 0xc20840f811),
((.up 16 [14, 12, 8]), 0x420740c811),
((.up 16 [14, 8, 48]), 0xc20840e811),
((.up 16 [12, 8, 32]), 0x820840c811),
((.up 16 [12, 8, 48]), 0xc20840c811),
((.up 16 [8, 32, 48]), 0xc210410811),
((.up 17 [25, 1, 49]), 0xc60cc11803),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 22, 2]), 0x5a0a412805),
((.up 18 [20, 22, 50]), 0xca0b414825),
((.up 18 [20, 22, 82]), 0x14a0b414825),
((.up 18 [20, 26, 2]), 0x6a0a412805),
((.up 18 [20, 26, 50]), 0xca0d414825),
((.up 18 [20, 26, 82]), 0x14a0d414825),
((.up 18 [22, 26, 2]), 0x6a0b412805),
((.up 18 [22, 26, 50]), 0xca0d416825),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.low 18 [17, 20, 26, 2, 50, 82]), 0x2482903203405009411004),
((.low 18 [17, 20, 22, 2, 50, 82]), 0x2482903202c05009411004),
((.cycle [18, 20, 26, 28]), 0x720d414825),
((.cycle [18, 20, 82, 84]), 0x15229414825),
((.endpt 17 0), 0x92903),
((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [20, 23, 3]), 0x5e0a413807),
((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 27, 3]), 0x6e0a413807),
((.up 19 [20, 27, 51]), 0xce0dc14827),
((.up 19 [20, 27, 83]), 0x14e0dc14827)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 19 [23, 27, 3]), 0x6e0bc13807),
((.up 19 [23, 27, 51]), 0xce0dc17827),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.low 19 [17, 23, 27, 3, 51, 83]), 0x24c2983303605c09c11006),
((.low 19 [20, 17, 27, 3, 51, 83]), 0x24c2983303605009c11006),
((.cycle [19, 20, 27, 28]), 0x720dc14827),
((.endpt 18 0), 0x93903),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.low 20 [19, 18, 24, 4, 52, 84]), 0x2502a03403005209812008),
((.low 20 [19, 18, 24, 28, 52, 84]), 0x2502a0340380600a413024),
((.low 20 [19, 18, 24, 28, 4, 52]), 0x2501a01c03005209812008),
((.cycle [20, 28, 52, 60]), 0xf21a41c829),
((.endpt 19 7), 0x94911),
((.endpt 19 11), 0x94919),
((.up 21 [22, 23, 29]), 0x760bc1682b),
((.up 21 [22, 23, 53]), 0xd60bc1682b),
((.low 21 [22, 17, 29, 5, 53, 85]), 0x2542a83503a0580ac1100a),
((.endpt 20 12), 0x9591b),
((.up 22 [21, 18, 6]), 0x5a0ac1280d),
((.up 22 [21, 18, 54]), 0xda0b415825),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.low 22 [21, 24, 18, 30, 6, 86]), 0x2582b01e03005a0a81200c),
((.cycle [22, 30, 54, 62]), 0xfa1b41e82d),
((.endpt 21 19), 0x96929),
((.up 23 [24, 21, 19]), 0x620bc15827),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 31, 7, 55, 87]), 0x25c2b83703e0600bc1500e),
((.low 23 [24, 21, 19, 7, 55, 87]), 0x25c2b83703005e0a81300e),
((.low 23 [24, 21, 19, 31, 55, 87]), 0x25c2b83703e0600bc15026),
((.low 23 [24, 21, 19, 31, 7, 87]), 0x25c2b81f03005e0a81300e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.cycle [23, 31, 55, 63]), 0xfe1bc1f82f),
((.endpt 22 11), 0x97919),
((.endpt 22 19), 0x97929),
((.endpt 22 21), 0x9792d),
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
((.up 25 [26, 27, 57]), 0xe60dc1a833),
((.up 25 [27, 29, 89]), 0x1660ec1b833),
((.low 25 [27, 29, 17, 9, 57, 89]), 0x2642c83903a06c0cc11012),
((.low 25 [26, 29, 17, 9, 57, 89]), 0x2642c83903a0680cc11012),
((.cycle [25, 26, 27, 28]), 0x720dc1a833),
((.endpt 24 0), 0x99903),
((.up 26 [25, 30, 58]), 0xea0f41a833),
((.up 26 [25, 18, 90]), 0x16a0d419825),
((.up 26 [30, 18, 90]), 0x16a0f41a825),
((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014),
((.low 26 [25, 30, 18, 10, 58, 90]), 0x2682d03a03c06a0c812014),
((.low 26 [25, 28, 18, 10, 58, 90]), 0x2682d03a03806a0c812014),
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014),
((.low 26 [25, 28, 30, 18, 58, 90]), 0x2682d03a03c0700d419024),
((.endpt 25 11), 0x9a919),
((.endpt 25 19), 0x9a929),
((.up 27 [28, 31, 91]), 0x16e0fc1c837),
((.up 27 [25, 31, 11]), 0x7e0dc19817)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.up 27 [25, 19, 59]), 0xee0dc19827),
((.up 27 [25, 11, 59]), 0xee0dc19817),
((.low 27 [25, 31, 19, 11, 59, 91]), 0x26c2d83b03e06e0c813016),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x26c2d83b03e0700dc13016),
((.low 27 [28, 25, 31, 11, 59, 91]), 0x26c2d83b03e0700dc19016),
((.low 27 [28, 25, 31, 19, 59, 91]), 0x26c2d83b03e0700dc19026),
((.cycle [27, 28, 59, 60]), 0xf21dc1c837),
((.endpt 26 11), 0x9b919),
((.endpt 26 19), 0x9b929),
((.endpt 26 22), 0x9b92f),
((.up 28 [27, 26, 32]), 0x820e41b835),
((.up 28 [27, 26, 20]), 0x720dc1a829),
((.up 28 [27, 26, 12]), 0x720dc1a819),
((.up 28 [27, 26, 60]), 0xf20e41b835),
((.up 28 [27, 26, 92]), 0x1720e41b835),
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
((.up 28 [26, 20, 60]), 0xf20e41a829),
((.up 28 [26, 12, 60]), 0xf20e41a819),
((.up 28 [32, 20, 12]), 0x820e414819),
((.up 28 [32, 20, 60]), 0xf21041c829)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.up 28 [32, 12, 60]), 0xf21041c819),
((.up 28 [32, 60, 92]), 0x1721e420839),
((.up 28 [20, 12, 60]), 0xf20e414819),
((.cycle [28, 32, 92, 96]), 0x2e420839),
((.up 29 [30, 13, 61]), 0xf60f41d81b),
((.up 29 [25, 13, 61]), 0xf60ec1981b),
((.up 29 [21, 13, 61]), 0xf60ec1581b),
((.up 30 [29, 32, 62]), 0xfa1041e83b),
((.up 30 [29, 26, 62]), 0xfa0f41d835),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 62]), 0xfa1041e835),
((.up 30 [32, 22, 62]), 0xfa1041e82d),
((.up 30 [32, 14, 62]), 0xfa1041e81d),
((.up 30 [32, 62, 94]), 0x17a1f42083d),
((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [26, 22, 94]), 0x17a0f41a82d),
((.up 30 [26, 14, 62]), 0xfa0f41a81d),
((.up 30 [26, 62, 94]), 0x17a1f41e835),
((.up 30 [22, 14, 62]), 0xfa0f41681d),
((.up 30 [22, 62, 94]), 0x17a1f41e82d),
((.low 30 [29, 32, 26, 14, 62, 94]), 0x2782f03e04007a0e81a01c),
((.cycle [30, 32, 94, 96]), 0x2f42083d),
((.endpt 29 12), 0x9e91b),
((.up 31 [32, 29, 23]), 0x820fc1d82f),
((.up 31 [32, 27, 23]), 0x820fc1b82f),
((.up 31 [32, 27, 63]), 0xfe1041f837),
((.up 31 [32, 27, 95]), 0x17e1041f837),
((.up 31 [32, 23, 15]), 0x820fc1781f),
((.up 31 [32, 23, 63]), 0xfe1041f82f),
((.up 31 [32, 15, 63]), 0xfe1041f81f),
((.up 31 [29, 27, 23]), 0x7e0ec1b82f),
((.up 31 [29, 27, 63]), 0xfe0fc1d837)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.up 31 [29, 23, 63]), 0xfe0fc1d82f),
((.up 31 [27, 23, 63]), 0xfe0fc1b82f),
((.up 31 [27, 15, 63]), 0xfe0fc1b81f),
((.up 31 [27, 63, 95]), 0x17e1fc1f837),
((.up 31 [23, 63, 95]), 0x17e1fc1f82f),
((.cycle [31, 32, 95, 96]), 0x2fc2083f),
((.up 32 [31, 30, 96]), 0x1041f83d),
((.up 32 [31, 28, 96]), 0x1041f839),
((.up 32 [31, 16, 96]), 0x1041f821),
((.up 32 [30, 28, 96]), 0x1041e839),
((.up 32 [30, 24, 96]), 0x1041e831),
((.up 32 [30, 16, 96]), 0x1041e821),
((.up 32 [28, 16, 96]), 0x1041c821),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x5002083e0780e018020),
((.endpt 31 19), 0xa0929),
((.up 34 [36, 38, 42]), 0x13424845),
((.up 34 [36, 38, 50]), 0xca13424845),
((.up 34 [36, 42, 50]), 0x19424845),
((.up 34 [36, 42, 2]), 0x12422805),
((.up 34 [38, 42, 50]), 0x19426845),
((.up 34 [38, 42, 2]), 0x13422805),
((.cycle [34, 36, 42, 44]), 0x16424845),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 51]), 0xce13c24847),
((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [36, 43, 51]), 0xce15c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.up 35 [36, 51, 3]), 0xce12423807),
((.up 35 [39, 43, 3]), 0xae13c23807),
((.low 35 [33, 39, 43, 51, 3, 99]), 0x28c3183305609c11c21006),
((.low 35 [36, 33, 39, 51, 3, 99]), 0x28c3183304e09011c21006),
((.endpt 34 0), 0xa3903)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 36 [35, 34, 52]), 0xd212423845),
((.up 36 [35, 44, 52]), 0xd216424847),
((.up 36 [35, 44, 4]), 0xb212423809),
((.up 36 [35, 52, 4]), 0xd212423809),
((.up 36 [35, 52, 100]), 0x1921a424847),
((.up 36 [34, 44, 52]), 0xd216424845),
((.up 36 [34, 52, 4]), 0xd212422809),
((.up 36 [34, 52, 100]), 0x1921a424845),
((.up 36 [40, 44, 52]), 0xd216428849),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x290320340580a012422008),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x290320340580a012423008),
((.low 36 [35, 34, 40, 52, 4, 100]), 0x2903203405009211822008),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x2903202c05009211822008),
((.low 36 [35, 34, 40, 44, 52, 100]), 0x290320340580a012423044),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x2901a02c05009211822008),
((.endpt 35 1), 0xa4905),
((.endpt 35 2), 0xa4907),
((.endpt 35 7), 0xa4911),
((.endpt 35 11), 0xa4919),
((.endpt 35 14), 0xa491f),
((.endpt 35 19), 0xa4929),
((.endpt 35 21), 0xa492d),
((.endpt 35 22), 0xa492f),
((.endpt 35 26), 0xa4937),
((.endpt 35 31), 0xa4941),
((.up 37 [38, 39, 45]), 0xb613c2684b),
((.up 37 [38, 39, 53]), 0xd613c2684b),
((.low 37 [39, 33, 45, 53, 5, 101]), 0x2943283505a09c12c2100a),
((.low 37 [38, 33, 45, 53, 5, 101]), 0x2943283505a09812c2100a),
((.endpt 36 0), 0xa5903),
((.endpt 36 9), 0xa5915),
((.up 38 [37, 34, 46]), 0xba13425845)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.up 38 [37, 34, 6]), 0x9a12c2280d),
((.up 38 [37, 46, 54]), 0xda1742684b),
((.up 38 [34, 46, 54]), 0xda17426845),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.low 38 [37, 40, 46, 54, 6, 102]), 0x2983303605c0a01342500c),
((.low 38 [37, 40, 34, 54, 6, 102]), 0x2983303605009a1282200c),
((.low 38 [37, 40, 34, 46, 6, 102]), 0x2983302e05009a1282200c),
((.low 38 [37, 40, 34, 46, 54, 102]), 0x2983303605c0a013425044),
((.low 38 [37, 40, 34, 46, 54, 6]), 0x2981b02e05009a1282200c),
((.endpt 37 7), 0xa6911),
((.endpt 37 14), 0xa691f),
((.endpt 37 19), 0xa6929),
((.endpt 37 22), 0xa692f),
((.endpt 37 35), 0xa6949),
((.up 39 [37, 35, 47]), 0xbe13c25847),
((.up 39 [37, 35, 55]), 0xde13c25847),
((.up 39 [37, 35, 7]), 0x9e12c2380f),
((.up 39 [37, 47, 55]), 0xde17c2784b),
((.up 39 [37, 47, 7]), 0xbe13c2580f),
((.up 39 [37, 55, 7]), 0xde13c2580f),
((.up 39 [35, 47, 55]), 0xde17c27847),
((.up 39 [35, 47, 7]), 0xbe13c2380f),
((.up 39 [35, 55, 7]), 0xde13c2380f),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 35, 55, 7, 103]), 0x29c3383705009e1282300e),
((.low 39 [40, 37, 35, 47, 7, 103]), 0x29c3382f05009e1282300e),
((.low 39 [40, 37, 35, 47, 55, 103]), 0x29c3383705e0a013c25046),
((.cycle [39, 47, 55, 63]), 0xfe1bc2f84f),
((.endpt 38 7), 0xa7911),
((.endpt 38 21), 0xa792d),
((.endpt 38 22), 0xa792f),
((.endpt 38 25), 0xa7935)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.endpt 38 35), 0xa7949),
((.up 40 [39, 36, 8]), 0xa213c24811),
((.up 40 [39, 48, 8]), 0xc214427811),
((.up 40 [39, 56, 8]), 0xe214427811),
((.up 40 [38, 36, 8]), 0xa213424811),
((.up 40 [38, 48, 8]), 0xc214426811),
((.up 40 [38, 56, 8]), 0xe214426811),
((.up 40 [36, 48, 8]), 0xc214424811),
((.up 40 [36, 56, 8]), 0xe214424811),
((.up 40 [48, 56, 8]), 0xe218428811),
((.up 41 [42, 43, 45]), 0x16c2b853),
((.up 41 [42, 43, 57]), 0x1cc2b853),
((.low 41 [43, 45, 33, 57, 9, 105]), 0x2a43483905a0ac14c21012),
((.endpt 40 0), 0xa9903),
((.endpt 40 9), 0xa9915),
((.up 42 [41, 44, 46]), 0x1742c853),
((.up 42 [41, 46, 58]), 0x1d42e853),
((.up 42 [41, 46, 10]), 0x17429815),
((.up 42 [41, 34, 58]), 0x1d429845),
((.up 42 [41, 34, 10]), 0x14c22815),
((.up 42 [41, 34, 106]), 0x35429845),
((.up 42 [41, 58, 10]), 0x1d429815),
((.up 42 [41, 10, 106]), 0x35429815),
((.up 42 [44, 34, 58]), 0x1d42c845),
((.up 42 [44, 58, 106]), 0x3543a859),
((.up 42 [46, 34, 58]), 0x1d42e845),
((.up 42 [46, 34, 10]), 0x17422815),
((.up 42 [34, 58, 10]), 0x1d422815),
((.low 42 [44, 46, 34, 58, 10, 106]), 0x5506a0740b816022014),
((.low 42 [41, 46, 34, 58, 10, 106]), 0x5506a0740b814822014),
((.low 42 [41, 44, 34, 58, 10, 106]), 0x5506a0740b014822014),
((.low 42 [41, 44, 46, 58, 10, 106]), 0x5506a0740b816029014)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.low 42 [41, 44, 46, 34, 10, 106]), 0x5506a05c0b014822014),
((.low 42 [41, 44, 46, 34, 58, 106]), 0x5506a0740b816029044),
((.low 42 [41, 44, 46, 34, 58, 10]), 0x5503a05c0b014822014),
((.cycle [42, 44, 46, 48]), 0x1842e859),
((.endpt 41 19), 0xaa929),
((.endpt 41 35), 0xaa949),
((.endpt 41 37), 0xaa94d),
((.up 43 [41, 47, 35]), 0xbe15c29847),
((.up 43 [41, 35, 59]), 0xee15c29847),
((.up 43 [41, 59, 107]), 0x1ae1dc2b853),
((.up 43 [41, 11, 107]), 0x1ae15c29817),
((.up 43 [47, 35, 59]), 0xee17c2b847),
((.up 43 [47, 35, 11]), 0xbe15c23817),
((.up 43 [47, 35, 107]), 0x1ae17c2b847),
((.up 43 [35, 11, 107]), 0x1ae15c23817),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 35, 59, 11, 107]), 0x2ac3583b0580ae14823016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.low 43 [44, 41, 47, 35, 11, 107]), 0x2ac3582f0580ae14823016),
((.low 43 [44, 41, 47, 35, 59, 107]), 0x2ac3583b05e0b015c29046),
((.cycle [43, 44, 59, 60]), 0xf21dc2c857),
((.cycle [43, 47, 59, 63]), 0xfe1dc2f857),
((.endpt 42 26), 0xab937),
((.endpt 42 35), 0xab949),
((.up 44 [43, 42, 48]), 0x1842c857),
((.up 44 [43, 42, 36]), 0x1642b849),
((.up 44 [43, 42, 60]), 0x1e42c857),
((.up 44 [43, 42, 12]), 0x1642b819),
((.up 44 [43, 42, 108]), 0x3642c857),
((.up 44 [43, 48, 36]), 0xc21642b849),
((.up 44 [43, 48, 60]), 0xf21842c857),
((.up 44 [43, 36, 60]), 0xf21642b849)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.up 44 [43, 60, 12]), 0xf21642b819),
((.up 44 [42, 48, 36]), 0x1842c849),
((.up 44 [42, 48, 60]), 0x1e430859),
((.up 44 [42, 48, 12]), 0x1842c819),
((.up 44 [42, 48, 108]), 0x36430859),
((.up 44 [42, 36, 60]), 0x1e42c849),
((.up 44 [42, 36, 12]), 0x16424819),
((.up 44 [42, 36, 108]), 0x3642c849),
((.up 44 [42, 60, 12]), 0x1e42c819),
((.up 44 [42, 60, 108]), 0x3643c859),
((.up 44 [48, 36, 60]), 0xf21842c849),
((.up 44 [48, 36, 12]), 0xc216424819),
((.up 44 [48, 60, 12]), 0xf21842c819),
((.up 45 [47, 61, 13]), 0xf617c2d81b),
((.up 45 [41, 61, 13]), 0xf616c2981b),
((.up 45 [37, 61, 13]), 0xf616c2581b),
((.up 46 [45, 48, 42]), 0x1842e85b),
((.up 46 [45, 42, 38]), 0x1742d84d),
((.up 46 [45, 42, 62]), 0x1f42e85b),
((.up 46 [45, 38, 62]), 0xfa1742d84d),
((.up 46 [48, 42, 38]), 0x1842e84d),
((.up 46 [48, 42, 62]), 0x1f43085d),
((.up 46 [48, 42, 14]), 0x1842e81d),
((.up 46 [48, 42, 110]), 0x3743085d),
((.up 46 [48, 38, 62]), 0xfa1842e84d),
((.up 46 [42, 38, 62]), 0x1f42e84d),
((.up 46 [42, 38, 14]), 0x1742681d),
((.up 46 [42, 38, 110]), 0x3742e84d),
((.up 46 [42, 62, 14]), 0x1f42e81d),
((.up 46 [42, 62, 110]), 0x3743e85d),
((.cycle [46, 48, 110, 112]), 0x1c23743085d),
((.up 47 [48, 45, 63]), 0xfe1842f85b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 63]), 0xfe1842f857),
((.up 47 [48, 43, 111]), 0x1be1842f857),
((.up 47 [48, 39, 63]), 0xfe1842f84f),
((.up 47 [48, 39, 111]), 0x1be1842f84f),
((.up 47 [48, 63, 15]), 0xfe1842f81f),
((.up 47 [48, 63, 111]), 0x1be1fc3085f),
((.up 47 [45, 43, 39]), 0xbe16c2b84f),
((.up 47 [45, 43, 63]), 0xfe17c2d857),
((.up 47 [43, 39, 63]), 0xfe17c2b84f),
((.up 47 [43, 63, 15]), 0xfe17c2b81f),
((.up 47 [43, 63, 111]), 0x1be1fc2f857),
((.up 47 [39, 63, 111]), 0x1be1fc2f84f),
((.cycle [47, 48, 111, 112]), 0x1c237c3085f),
((.up 48 [47, 46, 112]), 0x1c21842f85d),
((.up 48 [46, 16, 112]), 0x1c21842e821),
((.low 48 [46, 44, 40, 64, 16, 112]), 0x580700610b816028020),
((.low 48 [47, 44, 40, 64, 16, 112]), 0x580700610bc16028020),
((.low 48 [47, 46, 40, 64, 16, 112]), 0x580700610bc17028020),
((.low 48 [47, 46, 44, 64, 16, 112]), 0x580700610bc1702c020),
((.low 48 [47, 46, 44, 40, 16, 112]), 0x2c03803085e0b816028020),
((.low 48 [47, 46, 44, 40, 64, 112]), 0x580700610bc1702c050),
((.low 48 [47, 46, 44, 40, 64, 16]), 0x5803085e0b816028020),
((.endpt 47 2), 0xb0907),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919),
((.endpt 47 14), 0xb091f),
((.endpt 47 19), 0xb0929),
((.endpt 47 21), 0xb092d),
((.endpt 47 22), 0xb092f),
((.endpt 47 25), 0xb0935),
((.endpt 47 26), 0xb0937)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.endpt 47 31), 0xb0941),
((.endpt 47 35), 0xb0949),
((.endpt 47 37), 0xb094d),
((.endpt 47 38), 0xb094f),
((.endpt 47 41), 0xb0955),
((.endpt 47 42), 0xb0957),
((.up 49 [50, 51, 113]), 0x1c619c32863),
((.up 49 [50, 53, 113]), 0x1c61ac32863),
((.up 49 [50, 57, 113]), 0x1c61cc32863),
((.up 49 [51, 57, 113]), 0x1c61cc33863),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c8350660c818c21022),
((.endpt 48 0), 0xb1903),
((.endpt 48 9), 0xb1915),
((.endpt 48 12), 0xb191b),
((.endpt 48 24), 0xb1933),
((.endpt 48 36), 0xb194b),
((.endpt 48 40), 0xb1953),
((.up 50 [49, 52, 34]), 0xd219431845),
((.up 50 [49, 54, 18]), 0xda19431825),
((.low 50 [52, 54, 58, 34, 18, 114]), 0x2c83903a06c0d019422024),
((.endpt 49 19), 0xb2929),
((.endpt 49 47), 0xb2961),
((.up 51 [52, 49, 59]), 0xee1a433863),
((.up 51 [49, 55, 59]), 0xee1bc33863),
((.up 51 [49, 55, 35]), 0xde19c31847),
((.up 51 [49, 59, 35]), 0xee19c31847),
((.up 52 [51, 56, 36]), 0xe21a433849),
((.up 52 [51, 60, 36]), 0xf21a433849),
((.up 52 [51, 36, 20]), 0xd219c24829),
((.up 52 [50, 56, 36]), 0xe21a432849),
((.up 52 [50, 60, 36]), 0xf21a432849),
((.up 52 [50, 36, 20]), 0xd219424829)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.up 52 [56, 60, 36]), 0xf21c434849),
((.up 52 [56, 60, 20]), 0xf21c434829),
((.up 52 [56, 60, 116]), 0x1d21e438869),
((.up 52 [56, 36, 20]), 0xe21a424829),
((.up 52 [56, 36, 116]), 0x1d21c434849),
((.up 52 [56, 20, 116]), 0x1d21c434829),
((.up 52 [60, 36, 20]), 0xf21a424829),
((.up 52 [60, 36, 116]), 0x1d21e434849),
((.up 52 [60, 20, 116]), 0x1d21e434829),
((.up 52 [36, 20, 116]), 0x1d21a424829),
((.cycle [52, 56, 116, 120]), 0x1e23a438869),
((.cycle [52, 60, 116, 124]), 0x1f23a43c869),
((.up 53 [54, 55, 49]), 0xde1b435863),
((.up 53 [54, 49, 61]), 0xf61b435863),
((.up 53 [55, 49, 61]), 0xf61bc35863),
((.up 53 [55, 49, 37]), 0xde1ac3184b),
((.up 53 [55, 49, 21]), 0xde1ac3182b),
((.up 53 [49, 61, 37]), 0xf61ac3184b),
((.up 53 [49, 61, 21]), 0xf61ac3182b),
((.up 53 [49, 37, 21]), 0xd618c2582b),
((.low 53 [54, 55, 61, 37, 21, 117]), 0x2d43a83d06e0d81ac2502a),
((.up 54 [53, 56, 62]), 0xfa1c43686b),
((.up 54 [53, 56, 38]), 0xe21b43584d),
((.up 54 [53, 62, 38]), 0xfa1b43584d),
((.up 54 [53, 62, 22]), 0xfa1b43582d),
((.up 54 [56, 50, 62]), 0xfa1c436865),
((.up 54 [56, 50, 38]), 0xe21b43284d),
((.up 54 [56, 62, 38]), 0xfa1c43684d),
((.up 54 [56, 62, 22]), 0xfa1c43682d),
((.up 54 [56, 62, 118]), 0x1da1f43886d),
((.up 54 [56, 38, 22]), 0xe21b42682d),
((.up 54 [56, 38, 118]), 0x1da1c43684d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.up 54 [56, 22, 118]), 0x1da1c43682d),
((.up 54 [50, 62, 38]), 0xfa1b43284d),
((.up 54 [50, 62, 22]), 0xfa1b43282d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.up 54 [62, 22, 118]), 0x1da1f43682d),
((.up 54 [38, 22, 118]), 0x1da1b42682d),
((.low 54 [53, 50, 62, 38, 22, 118]), 0x2d83b03e06d0d41902602c),
((.cycle [54, 56, 118, 120]), 0x1e23b43886d),
((.endpt 53 0), 0xb6903),
((.up 55 [56, 51, 63]), 0xfe1c437867),
((.up 55 [56, 51, 39]), 0xe21bc3384f),
((.up 55 [56, 63, 39]), 0xfe1c43784f),
((.up 55 [56, 63, 23]), 0xfe1c43782f),
((.up 55 [56, 63, 119]), 0x1de1fc3886f),
((.up 55 [56, 39, 23]), 0xe21bc2782f),
((.up 55 [56, 39, 119]), 0x1de1c43784f),
((.up 55 [56, 23, 119]), 0x1de1c43782f),
((.up 55 [53, 63, 39]), 0xfe1bc3584f),
((.up 55 [53, 63, 23]), 0xfe1bc3582f),
((.up 55 [51, 63, 39]), 0xfe1bc3384f),
((.up 55 [51, 63, 23]), 0xfe1bc3382f),
((.up 55 [51, 39, 23]), 0xde19c2782f),
((.up 55 [63, 39, 23]), 0xfe1bc2782f),
((.up 55 [63, 39, 119]), 0x1de1fc3784f),
((.up 55 [63, 23, 119]), 0x1de1fc3782f),
((.up 55 [39, 23, 119]), 0x1de1bc2782f),
((.low 55 [53, 51, 63, 39, 23, 119]), 0x2dc3b83f06f0d41982702e),
((.low 55 [56, 53, 51, 39, 23, 119]), 0x2dc3b83806f0d41982702e),
((.low 55 [56, 53, 51, 63, 39, 119]), 0x2dc3b83f0700de1a83304e),
((.cycle [55, 56, 119, 120]), 0x1e23bc3886f),
((.endpt 54 0), 0xb7903)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.endpt 54 48), 0xb7963),
((.up 56 [55, 54, 52]), 0xe21bc36869),
((.up 56 [55, 52, 24]), 0xe21bc34831),
((.up 56 [54, 52, 120]), 0x1e21c436869),
((.low 56 [54, 52, 64, 40, 24, 120]), 0x5c0780710d81a028030),
((.low 56 [55, 52, 64, 40, 24, 120]), 0x5c0780710dc1a028030),
((.low 56 [55, 54, 64, 40, 24, 120]), 0x5c0780710dc1b028030),
((.low 56 [55, 54, 52, 40, 24, 120]), 0x2e03c03886e0d81a028030),
((.low 56 [55, 54, 52, 64, 40, 120]), 0x5c0780710dc1b034050),
((.low 56 [55, 54, 52, 64, 40, 24]), 0x5c03886e0d81a028030),
((.endpt 55 1), 0xb8905),
((.endpt 55 7), 0xb8911),
((.endpt 55 19), 0xb8929),
((.endpt 55 21), 0xb892d),
((.endpt 55 22), 0xb892f),
((.endpt 55 25), 0xb8935),
((.endpt 55 26), 0xb8937),
((.endpt 55 31), 0xb8941),
((.endpt 55 35), 0xb8949),
((.endpt 55 37), 0xb894d),
((.endpt 55 38), 0xb894f),
((.endpt 55 41), 0xb8955),
((.endpt 55 42), 0xb8957),
((.endpt 55 47), 0xb8961),
((.endpt 55 49), 0xb8965),
((.up 57 [59, 61, 49]), 0xf61dc39863),
((.up 57 [59, 49, 41]), 0xee1cc31853),
((.up 57 [61, 49, 25]), 0xf61cc31833),
((.up 58 [57, 60, 42]), 0x1e43a873),
((.up 58 [57, 60, 26]), 0xf21d439835),
((.up 58 [57, 62, 42]), 0x1f43a873),
((.up 58 [60, 62, 42]), 0x1f43c875)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 50, 42]), 0x1e43a865),
((.up 58 [60, 42, 26]), 0x1e43a835),
((.up 58 [60, 42, 122]), 0x3d43c875),
((.up 58 [62, 50, 42]), 0x1f43a865),
((.up 58 [62, 50, 26]), 0xfa1d432835),
((.up 58 [62, 42, 26]), 0x1f43a835),
((.up 58 [62, 42, 122]), 0x3d43e875),
((.up 58 [42, 26, 122]), 0x3d43a835),
((.up 59 [60, 57, 63]), 0xfe1e43b873),
((.up 59 [60, 57, 43]), 0xf21dc39857),
((.up 59 [60, 57, 27]), 0xf21dc39837),
((.up 59 [60, 63, 51]), 0xfe1e43b867),
((.up 59 [60, 63, 43]), 0xfe1e43b857),
((.up 59 [60, 63, 27]), 0xfe1e43b837),
((.up 59 [60, 63, 123]), 0x1ee1fc3c877),
((.up 59 [60, 51, 43]), 0xf21dc33857),
((.up 59 [60, 43, 27]), 0xf21dc2b837),
((.up 59 [60, 43, 123]), 0x1ee1e43b857),
((.up 59 [60, 27, 123]), 0x1ee1e43b837),
((.up 59 [57, 63, 43]), 0xfe1dc39857),
((.up 59 [57, 63, 27]), 0xfe1dc39837),
((.up 59 [57, 43, 27]), 0xee1cc2b837),
((.up 59 [63, 51, 43]), 0xfe1dc33857),
((.up 59 [63, 51, 27]), 0xfe1dc33837),
((.up 59 [63, 43, 27]), 0xfe1dc2b837),
((.up 59 [63, 43, 123]), 0x1ee1fc3b857),
((.up 59 [63, 27, 123]), 0x1ee1fc3b837),
((.up 59 [43, 27, 123]), 0x1ee1dc2b837),
((.up 60 [59, 58, 52]), 0xf21dc3a869),
((.up 60 [59, 52, 124]), 0x1f21e43b869),
((.up 60 [58, 52, 124]), 0x1f21e43a869)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.up 60 [52, 28, 124]), 0x1f21e434839),
((.low 60 [58, 64, 52, 44, 28, 124]), 0x5e07c0790e81a02c038),
((.low 60 [59, 64, 52, 44, 28, 124]), 0x5e07c0790ec1a02c038),
((.low 60 [59, 58, 52, 44, 28, 124]), 0x2f03e03c8760e81a02c038),
((.low 60 [59, 58, 64, 44, 28, 124]), 0x5e07c0790ec1d02c038),
((.low 60 [59, 58, 64, 52, 28, 124]), 0x5e07c0790ec1d034038),
((.low 60 [59, 58, 64, 52, 44, 124]), 0x5e07c0790ec1d034058),
((.low 60 [59, 58, 64, 52, 44, 28]), 0x5e03c8760e81a02c038),
((.endpt 59 7), 0xbc911),
((.endpt 59 11), 0xbc919),
((.endpt 59 13), 0xbc91d),
((.endpt 59 19), 0xbc929),
((.endpt 59 21), 0xbc92d),
((.endpt 59 22), 0xbc92f),
((.endpt 59 25), 0xbc935),
((.endpt 59 26), 0xbc937),
((.endpt 59 31), 0xbc941),
((.endpt 59 35), 0xbc949),
((.endpt 59 37), 0xbc94d),
((.endpt 59 38), 0xbc94f),
((.endpt 59 41), 0xbc955),
((.endpt 59 42), 0xbc957),
((.endpt 59 47), 0xbc961),
((.endpt 59 55), 0xbc971),
((.up 61 [62, 63, 57]), 0xfe1f43d873),
((.up 61 [62, 63, 53]), 0xfe1f43d86b),
((.up 61 [62, 63, 45]), 0xfe1f43d85b),
((.up 61 [62, 63, 29]), 0xfe1f43d83b),
((.up 61 [62, 63, 125]), 0x1f61fc3e87b),
((.up 61 [62, 57, 125]), 0x1f61f43d873),
((.up 61 [62, 53, 125]), 0x1f61f43d86b),
((.up 61 [63, 53, 45]), 0xfe1ec3585b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.up 61 [63, 53, 125]), 0x1f61fc3d86b),
((.low 61 [62, 57, 53, 45, 29, 125]), 0x2f43e83e07b0e41a82d03a),
((.endpt 60 48), 0xbd963),
((.up 62 [61, 54, 126]), 0x1fa1f43d86d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x5f07e07d0e81b02e03c),
((.low 62 [61, 64, 54, 46, 30, 126]), 0x5f07e07d0f41b02e03c),
((.low 62 [61, 64, 58, 46, 30, 126]), 0x5f07e07d0f41d02e03c),
((.low 62 [61, 64, 58, 54, 30, 126]), 0x5f07e07d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x5f07e07d0f41d03605c),
((.endpt 61 19), 0xbe929),
((.endpt 61 21), 0xbe92d),
((.endpt 61 22), 0xbe92f),
((.endpt 61 25), 0xbe935),
((.endpt 61 31), 0xbe941),
((.endpt 61 35), 0xbe949),
((.endpt 61 37), 0xbe94d),
((.endpt 61 38), 0xbe94f),
((.endpt 61 41), 0xbe955),
((.endpt 61 42), 0xbe957),
((.endpt 61 47), 0xbe961),
((.endpt 61 52), 0xbe96b),
((.endpt 61 55), 0xbe971),
((.endpt 61 59), 0xbe979),
((.up 63 [61, 59, 55]), 0xfe1ec3b86f),
((.up 63 [61, 59, 31]), 0xfe1ec3b83f),
((.up 63 [61, 55, 47]), 0xfe1ec3785f),
((.up 63 [61, 55, 127]), 0x1fe1fc3d86f),
((.up 63 [61, 47, 31]), 0xfe1ec2f83f),
((.up 63 [55, 47, 127]), 0x1fe1fc3785f),
((.low 63 [64, 59, 55, 47, 31, 127]), 0x5f87f07f0ec1b82f03e),
((.low 63 [64, 61, 55, 47, 31, 127]), 0x5f87f07f0f41b82f03e),
((.low 63 [64, 61, 59, 47, 31, 127]), 0x5f87f07f0f41d82f03e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.low 63 [64, 61, 59, 55, 31, 127]), 0x5f87f07f0f41d83703e),
((.low 63 [64, 61, 59, 55, 47, 127]), 0x5f87f07f0f41d83705e),
((.endpt 62 14), 0xbf91f),
((.endpt 62 19), 0xbf929),
((.endpt 62 22), 0xbf92f),
((.endpt 62 26), 0xbf937),
((.endpt 62 31), 0xbf941),
((.endpt 62 35), 0xbf949),
((.endpt 62 37), 0xbf94d),
((.endpt 62 38), 0xbf94f),
((.endpt 62 41), 0xbf955),
((.endpt 62 47), 0xbf961),
((.endpt 62 55), 0xbf971),
((.endpt 62 59), 0xbf979),
((.endpt 62 61), 0xbf97d),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803),
((.up 66 [65, 70, 82]), 0x14a23442883),
((.up 66 [65, 74, 82]), 0x14a25442883),
((.up 67 [65, 71, 75]), 0x12e23c43883),
((.up 67 [65, 75, 83]), 0x14e25c43883),
((.up 68 [72, 76, 84]), 0x2a448889),
((.up 68 [72, 76, 100]), 0x32448889),
((.up 68 [72, 84, 100]), 0x1922a448889),
((.up 70 [72, 78, 86]), 0x15a2744888d),
((.up 70 [72, 78, 102]), 0x19a2744888d),
((.up 70 [72, 86, 102]), 0x19a2b44888d),
((.low 70 [69, 66, 78, 86, 102, 6]), 0x3305609c11a2284200c),
((.up 71 [72, 79, 87]), 0x15e27c4888f),
((.up 71 [72, 79, 103]), 0x19e27c4888f),
((.up 71 [72, 87, 103]), 0x19e2bc4888f),
((.low 71 [69, 67, 79, 87, 103, 7]), 0x3385709e11e2284300e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.up 72 [71, 70, 8]), 0x12223c46811),
((.up 72 [71, 68, 8]), 0x12223c44811),
((.up 72 [71, 88, 8]), 0x16224447811),
((.up 72 [71, 104, 8]), 0x1a224447811),
((.up 72 [70, 68, 8]), 0x12223444811),
((.up 72 [70, 80, 8]), 0x14224446811),
((.up 72 [70, 88, 8]), 0x16224446811),
((.up 72 [70, 104, 8]), 0x1a224446811),
((.up 72 [68, 80, 8]), 0x14224444811),
((.up 72 [68, 88, 8]), 0x16224444811),
((.up 72 [68, 104, 8]), 0x1a224444811),
((.up 72 [80, 104, 8]), 0x1a228448811),
((.up 72 [88, 104, 8]), 0x1a22c448811),
((.low 72 [71, 70, 68, 80, 88, 104]), 0x340580a012223846088),
((.up 73 [74, 77, 65]), 0x13625449883),
((.up 73 [75, 77, 65]), 0x13625c49883),
((.up 74 [76, 78, 90]), 0x2d44e895),
((.up 74 [76, 78, 106]), 0x3544e895),
((.up 74 [76, 78, 10]), 0x2744a815),
((.up 74 [76, 90, 106]), 0x3545a895),
((.up 74 [76, 90, 10]), 0x2d44a815),
((.low 74 [73, 78, 66, 90, 106, 10]), 0x3505a09c12a24842014),
((.cycle [74, 76, 106, 108]), 0x3646a895),
((.up 75 [76, 79, 91]), 0x2dc4f897),
((.up 75 [76, 79, 107]), 0x35c4f897),
((.up 75 [76, 91, 107]), 0x35c5b897),
((.up 75 [76, 91, 11]), 0x2dc4b817),
((.up 75 [76, 107, 11]), 0x35c4b817),
((.up 75 [79, 91, 107]), 0x1ae2dc4f897),
((.up 75 [91, 107, 11]), 0x1ae2dc4b817),
((.low 75 [73, 79, 67, 91, 107, 11]), 0x3585b09e12e24843016),
((.cycle [75, 76, 91, 92]), 0x2e45b897)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.cycle [75, 76, 107, 108]), 0x3646b897),
((.up 76 [75, 74, 12]), 0x25c4a819),
((.up 76 [75, 68, 12]), 0x25c44819),
((.up 76 [75, 92, 108]), 0x3645c897),
((.up 76 [75, 92, 12]), 0x2e44b819),
((.up 76 [75, 108, 12]), 0x3644b819),
((.up 76 [74, 108, 12]), 0x3644a819),
((.up 76 [68, 92, 108]), 0x3645c889),
((.up 76 [68, 92, 12]), 0x2e444819),
((.up 76 [68, 108, 12]), 0x36444819),
((.up 76 [92, 108, 12]), 0x3645c819),
((.low 76 [74, 80, 68, 92, 108, 12]), 0x6c0b814025044018),
((.low 76 [75, 80, 68, 92, 108, 12]), 0x6c0b814025844018),
((.low 76 [75, 74, 80, 92, 108, 12]), 0x6c0b81402584a018),
((.low 76 [75, 74, 80, 68, 108, 12]), 0x6c0a012c25044018),
((.low 76 [75, 74, 80, 68, 92, 12]), 0x5c0a012c25044018),
((.low 76 [75, 74, 80, 68, 92, 108]), 0x6c0b81402584a088),
((.up 77 [78, 79, 13]), 0x13e2744d81b),
((.up 77 [78, 93, 13]), 0x1762744d81b),
((.up 77 [78, 109, 13]), 0x1b62744d81b),
((.up 77 [79, 93, 13]), 0x17627c4d81b),
((.up 77 [79, 109, 13]), 0x1b627c4d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x3685d09e13826c4908a),
((.up 78 [77, 74, 70]), 0x13a26c4a88d),
((.up 78 [77, 74, 94]), 0x17a2744d895),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 78 [77, 70, 94]), 0x17a2744d88d),
((.up 78 [77, 70, 110]), 0x1ba2744d88d),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.low 78 [80, 74, 70, 94, 110, 14]), 0x3705e0a013a2504601c),
((.up 79 [77, 75, 71]), 0x13e26c4b88f),
((.up 79 [77, 75, 95]), 0x17e27c4d897)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.up 79 [77, 75, 111]), 0x1be27c4d897),
((.up 79 [77, 71, 95]), 0x17e27c4d88f),
((.up 79 [77, 71, 111]), 0x1be27c4d88f),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b),
((.low 79 [80, 75, 71, 95, 111, 15]), 0x3785f0a013e2584701e),
((.up 80 [79, 72, 96]), 0x2844f891),
((.up 80 [79, 72, 112]), 0x1c22844f891),
((.up 80 [78, 72, 96]), 0x2844e891),
((.up 80 [78, 72, 112]), 0x1c22844e891),
((.up 80 [76, 72, 96]), 0x50891),
((.up 80 [76, 72, 112]), 0x38450891),
((.up 80 [72, 96, 112]), 0x38450891),
((.up 81 [82, 65, 113]), 0x1c629451883),
((.up 82 [84, 86, 90]), 0x16a2b4548a5),
((.up 82 [84, 86, 18]), 0x15a2a452825),
((.up 82 [84, 90, 18]), 0x16a2a452825),
((.up 82 [86, 90, 18]), 0x16a2b452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x3905a0ac14a28842024),
((.low 82 [81, 84, 90, 66, 114, 18]), 0x3905a0a814a28842024),
((.cycle [82, 86, 90, 94]), 0x17a2d4568a5),
((.up 83 [84, 87, 91]), 0x16e2bc548a7),
((.up 83 [84, 87, 19]), 0x15e2a453827),
((.up 83 [84, 91, 19]), 0x16e2a453827),
((.up 83 [87, 91, 19]), 0x16e2bc53827),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x3985b0ae14e28843026),
((.low 83 [84, 81, 91, 67, 115, 19]), 0x3985b0a814e28843026),
((.low 83 [84, 81, 87, 67, 115, 19]), 0x398570a814e28843026),
((.up 84 [83, 82, 68]), 0x15229c52889),
((.up 84 [83, 82, 116]), 0x1d22a4538a5),
((.up 84 [82, 116, 20]), 0x1d22a452829),
((.up 84 [68, 116, 20]), 0x1d22a444829),
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 88, 68, 116, 20]), 0x3a0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 20]), 0x2e0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 116]), 0x3a05c0b015229852088),
((.cycle [84, 92, 116, 124]), 0x1f23a45c8a9),
((.up 85 [86, 87, 93]), 0x1762bc568ab),
((.up 85 [86, 87, 21]), 0x15e2b45582b),
((.low 85 [87, 81, 93, 69, 117, 21]), 0x3a85d0ae1562884502a),
((.low 85 [86, 81, 93, 69, 117, 21]), 0x3a85d0ac1562884502a),
((.up 86 [85, 82, 94]), 0x17a2b4558a5),
((.up 86 [85, 94, 118]), 0x1da2f4568ab),
((.up 86 [82, 94, 70]), 0x17a2b45288d),
((.up 86 [82, 94, 118]), 0x1da2f4568a5),
((.up 86 [82, 94, 22]), 0x17a2b45282d),
((.up 86 [82, 70, 118]), 0x1da2b45288d),
((.low 86 [88, 82, 94, 70, 118, 22]), 0x3b05e0b015a2904602c),
((.low 86 [85, 82, 94, 70, 118, 22]), 0x3b05e0ad1542904602c),
((.low 86 [85, 88, 94, 70, 118, 22]), 0x3b05e0b015a2a84602c),
((.low 86 [85, 88, 82, 70, 118, 22]), 0x3b0580ad1542904602c),
((.low 86 [85, 88, 82, 94, 118, 22]), 0x3b05e0b015a2a85202c),
((.low 86 [85, 88, 82, 94, 70, 22]), 0x2f0580ad1542904602c),
((.cycle [86, 94, 118, 126]), 0x1fa3b45e8ad),
((.up 87 [85, 83, 95]), 0x17e2bc558a7),
((.up 87 [85, 95, 119]), 0x1de2fc578ab),
((.up 87 [85, 71, 119]), 0x1de2bc5588f),
((.up 87 [83, 95, 71]), 0x17e2bc5388f),
((.up 87 [83, 95, 119]), 0x1de2fc578a7),
((.up 87 [83, 95, 23]), 0x17e2bc5382f),
((.up 87 [83, 71, 119]), 0x1de2bc5388f),
((.up 87 [95, 71, 119]), 0x1de2fc5788f),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x3b85f0b015e2984702e),
((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.low 87 [88, 85, 83, 95, 119, 23]), 0x3b85f0b015e2a85302e),
((.low 87 [88, 85, 83, 95, 71, 23]), 0x2f8580af1542984702e),
((.up 88 [87, 96, 72]), 0x2c457891),
((.up 88 [87, 72, 120]), 0x1e22c457891),
((.up 88 [86, 84, 72]), 0x1622b454891),
((.up 88 [86, 96, 72]), 0x2c456891),
((.up 88 [86, 72, 120]), 0x1e22c456891),
((.up 88 [84, 96, 72]), 0x2c454891),
((.up 88 [84, 72, 120]), 0x1e22c454891),
((.up 88 [96, 72, 120]), 0x3c458891),
((.low 89 [91, 93, 81, 73, 121, 25]), 0x3c85d0b616628849032),
((.low 89 [90, 93, 81, 73, 121, 25]), 0x3c85d0b416628849032),
((.up 90 [89, 94, 82]), 0x17a2d4598a5),
((.up 90 [89, 94, 74]), 0x17a2d459895),
((.up 90 [89, 94, 122]), 0x1ea2f45a8b3),
((.up 90 [89, 82, 74]), 0x16a2cc52895),
((.up 90 [94, 82, 74]), 0x17a2d452895),
((.up 90 [94, 82, 122]), 0x1ea2f45a8a5),
((.up 90 [94, 74, 122]), 0x1ea2f45a895),
((.up 90 [82, 74, 122]), 0x1ea2d452895),
((.up 90 [82, 122, 26]), 0x1ea2d452835),
((.low 90 [92, 94, 82, 74, 122, 26]), 0x3d05e0b816a2904a034),
((.low 90 [89, 92, 94, 74, 122, 26]), 0x3d05e0b816a2c84a034),
((.low 90 [89, 92, 94, 82, 122, 26]), 0x3d05e0b816a2c852034),
((.low 90 [89, 92, 94, 82, 74, 26]), 0x2f05c0b51642904a034),
((.cycle [90, 92, 94, 96]), 0x2f45c8b5),
((.up 91 [89, 95, 83]), 0x17e2dc598a7),
((.up 91 [89, 95, 75]), 0x17e2dc59897),
((.up 91 [89, 95, 123]), 0x1ee2fc5b8b3),
((.up 91 [89, 83, 75]), 0x16e2cc53897),
((.up 91 [95, 83, 75]), 0x17e2dc53897),
((.up 91 [95, 83, 123]), 0x1ee2fc5b8a7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.up 91 [95, 83, 27]), 0x17e2dc53837),
((.up 91 [95, 75, 123]), 0x1ee2fc5b897),
((.up 91 [95, 75, 27]), 0x17e2dc4b837),
((.up 91 [95, 123, 27]), 0x1ee2fc5b837),
((.up 91 [83, 75, 123]), 0x1ee2dc53897),
((.up 91 [83, 75, 27]), 0x16e29c4b837),
((.low 91 [92, 95, 83, 75, 123, 27]), 0x3d85f0b816e2984b036),
((.low 91 [92, 89, 83, 75, 123, 27]), 0x3d85c0b71642984b036),
((.low 91 [92, 89, 95, 75, 123, 27]), 0x3d85f0b816e2c84b036),
((.low 91 [92, 89, 95, 83, 123, 27]), 0x3d85f0b816e2c853036),
((.low 91 [92, 89, 95, 83, 75, 27]), 0x2f85c0b71642984b036),
((.cycle [91, 92, 95, 96]), 0x2fc5c8b7),
((.up 92 [91, 90, 96]), 0x2e45b8b5),
((.up 92 [91, 96, 84]), 0x2e45b8a9),
((.up 92 [91, 96, 76]), 0x5c8b7),
((.up 92 [91, 96, 124]), 0x3e45c8b7),
((.up 92 [91, 96, 28]), 0x2e45b839),
((.up 92 [91, 84, 76]), 0x2e45b8a9),
((.up 92 [91, 84, 124]), 0x1f22e45b8a9),
((.up 92 [91, 76, 28]), 0x2e45b839),
((.up 92 [90, 96, 84]), 0x2e45a8a9),
((.up 92 [90, 96, 76]), 0x5c8b5),
((.up 92 [90, 96, 124]), 0x3e45c8b5),
((.up 92 [90, 96, 28]), 0x2e45a839),
((.up 92 [90, 84, 76]), 0x2e45a8a9),
((.up 92 [90, 84, 124]), 0x1f22e45a8a9),
((.up 92 [96, 84, 76]), 0x5c8a9),
((.up 92 [96, 84, 124]), 0x3e45c8a9),
((.up 92 [96, 76, 124]), 0x7c8b9),
((.up 92 [96, 76, 28]), 0x5c839),
((.up 93 [94, 95, 77]), 0x17e2f45d89b),
((.up 93 [94, 89, 77]), 0x17a2ec5989b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.up 93 [94, 85, 77]), 0x17a2ec5589b),
((.up 93 [94, 77, 125]), 0x1f62f45d89b),
((.up 93 [95, 85, 77]), 0x17e2ec5589b),
((.up 93 [95, 77, 125]), 0x1f62fc5d89b),
((.up 93 [85, 77, 125]), 0x1f62ec5589b),
((.up 94 [93, 96, 90]), 0x2f45d8b5),
((.up 94 [93, 96, 86]), 0x2f45d8ad),
((.up 94 [93, 96, 126]), 0x3f45e8bb),
((.up 94 [96, 90, 86]), 0x2f45a8ad),
((.up 94 [96, 90, 78]), 0x2f45a89d),
((.up 94 [96, 90, 126]), 0x3f45e8b5),
((.up 94 [96, 90, 30]), 0x2f45a83d),
((.up 94 [96, 86, 78]), 0x2f45689d),
((.up 94 [96, 86, 126]), 0x3f45e8ad),
((.up 94 [96, 86, 30]), 0x2f45683d),
((.up 94 [96, 78, 126]), 0x3f45e89d),
((.up 94 [96, 78, 30]), 0x2f44e83d),
((.up 94 [96, 126, 30]), 0x3f45e83d),
((.up 94 [90, 86, 126]), 0x1fa2f45a8ad),
((.cycle [94, 96, 126, 128]), 0x4047e8bd),
((.up 95 [96, 93, 91]), 0x2fc5d8b7),
((.up 95 [96, 93, 87]), 0x2fc5d8af),
((.up 95 [96, 93, 127]), 0x3fc5f8bb),
((.up 95 [96, 91, 87]), 0x2fc5b8af),
((.up 95 [96, 91, 79]), 0x2fc5b89f),
((.up 95 [96, 91, 127]), 0x3fc5f8b7),
((.up 95 [96, 91, 31]), 0x2fc5b83f),
((.up 95 [96, 87, 79]), 0x2fc5789f),
((.up 95 [96, 87, 127]), 0x3fc5f8af),
((.up 95 [96, 87, 31]), 0x2fc5783f),
((.up 95 [96, 79, 127]), 0x3fc5f89f),
((.up 95 [96, 127, 31]), 0x3fc5f83f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.up 95 [91, 87, 127]), 0x1fe2fc5b8af),
((.low 95 [93, 91, 87, 79, 127, 31]), 0x3f85f8ba16c2b84f03e),
((.cycle [95, 96, 127, 128]), 0x4047f8bf),
((.up 96 [95, 94, 128]), 0x4045f8bd),
((.up 96 [95, 94, 32]), 0x2fc5e841),
((.up 96 [95, 88, 32]), 0x2fc58841),
((.up 96 [95, 80, 32]), 0x2fc50841),
((.up 96 [95, 128, 32]), 0x4045f841),
((.up 96 [94, 92, 128]), 0x4045e8b9),
((.up 96 [94, 92, 32]), 0x2f45c841),
((.up 96 [94, 88, 32]), 0x2f458841),
((.up 96 [94, 128, 32]), 0x4045e841),
((.up 96 [92, 88, 32]), 0x2e458841),
((.up 96 [88, 128, 32]), 0x40458841),
((.low 96 [94, 92, 88, 80, 128, 32]), 0x800bc1702c050040),
((.low 96 [95, 92, 88, 80, 128, 32]), 0x800be1702c050040),
((.low 96 [95, 94, 88, 80, 128, 32]), 0x800be1782c050040),
((.low 96 [95, 94, 92, 80, 128, 32]), 0x800be1782e050040),
((.low 96 [95, 94, 92, 88, 128, 32]), 0x800be1782e058040),
((.low 96 [95, 94, 92, 88, 80, 32]), 0x5f0bc1702c050040),
((.low 96 [95, 94, 92, 88, 80, 128]), 0x800be1782e0580a0),
((.up 97 [98, 113, 65]), 0x38c62883),
((.up 97 [99, 113, 65]), 0x38c63883),
((.up 97 [101, 113, 65]), 0x38c65883),
((.up 97 [105, 113, 65]), 0x38c69883),
((.up 97 [113, 65, 33]), 0x38c41843),
((.up 99 [100, 103, 107]), 0x1ae33c648c7),
((.up 100 [104, 108, 116]), 0x1d2364688c9),
((.up 100 [104, 108, 36]), 0x1b234464849),
((.up 100 [104, 116, 36]), 0x1d234464849),
((.up 100 [108, 116, 36]), 0x1d236464849),
((.up 100 [108, 68, 36]), 0x1b232444849)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.up 100 [116, 68, 36]), 0x1d232444849),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a0680c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x360680c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x3a06c0d019231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x3a06c0d019231862088),
((.cycle [100, 108, 116, 124]), 0x1f23a46c8c9),
((.up 101 [102, 103, 109]), 0x1b633c668cb),
((.up 102 [110, 118, 70]), 0x1da3746688d),
((.up 102 [110, 118, 38]), 0x1da3746684d),
((.low 102 [104, 98, 110, 118, 70, 38]), 0x3b06e0d019a3104604c),
((.low 102 [101, 98, 110, 118, 70, 38]), 0x3b06e0cd1943104604c),
((.low 102 [101, 104, 98, 118, 70, 38]), 0x3b0680cd1943104604c),
((.low 102 [101, 104, 98, 110, 70, 38]), 0x370680cd1943104604c),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x3b06e0d019a3286204c),
((.low 102 [101, 104, 98, 110, 118, 70]), 0x3b06e0d019a3286208c),
((.cycle [102, 110, 118, 126]), 0x1fa3b46e8cd),
((.up 103 [111, 119, 71]), 0x1de37c6788f),
((.low 103 [101, 99, 111, 119, 71, 39]), 0x3b86f0cf1943184704e),
((.low 103 [104, 99, 111, 119, 71, 39]), 0x3b86f0d019e3184704e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x378680cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x3b86f0d019e3286304e),
((.cycle [103, 111, 119, 127]), 0x1fe3bc6f8cf),
((.up 104 [103, 102, 72]), 0x1a233c66891),
((.up 104 [103, 100, 72]), 0x1a233c64891),
((.up 104 [103, 112, 72]), 0x1c234467891),
((.up 104 [103, 120, 72]), 0x1e234467891),
((.up 104 [102, 100, 72]), 0x1a233464891),
((.up 104 [102, 112, 72]), 0x1c234466891),
((.up 104 [102, 120, 72]), 0x1e234466891),
((.up 104 [100, 112, 72]), 0x1c234464891)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows32 : List C6Projection.Row := [((.up 104 [100, 120, 72]), 0x1e234464891),
((.up 104 [112, 120, 72]), 0x1e238468891),
((.up 106 [108, 110, 42]), 0x3746c8d5),
((.up 106 [108, 122, 42]), 0x3d46c8d5),
((.up 106 [108, 74, 42]), 0x3646a895),
((.up 106 [110, 122, 42]), 0x3d46e8d5),
((.up 106 [110, 74, 42]), 0x3746a895),
((.up 106 [122, 74, 42]), 0x3d46a895),
((.up 107 [108, 111, 43]), 0x1be3646b857),
((.up 107 [108, 123, 43]), 0x1ee3646b857),
((.up 107 [111, 123, 75]), 0x1ee37c6b897),
((.up 107 [111, 75, 43]), 0x1be35c4b857),
((.up 107 [123, 75, 43]), 0x1ee35c4b857),
((.low 107 [105, 111, 99, 123, 75, 43]), 0x3d86f0d71a43184b056),
((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.cycle [107, 108, 123, 124]), 0x1f23dc6c8d7),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 112]), 0x1c23646b8d5),
((.up 108 [107, 106, 76]), 0x3646b8d5),
((.up 108 [107, 112, 100]), 0x1c23646b8c9),
((.up 108 [107, 112, 124]), 0x1f23846c8d7),
((.up 108 [107, 112, 76]), 0x3846c8d7),
((.up 108 [107, 100, 124]), 0x1f23646b8c9),
((.up 108 [107, 100, 76]), 0x3646b8c9),
((.up 108 [107, 124, 76]), 0x3e46c8d7),
((.up 108 [106, 112, 124]), 0x1f23846c8d5),
((.up 108 [106, 112, 76]), 0x3846c8d5),
((.up 108 [106, 100, 124]), 0x1f23646a8c9),
((.up 108 [106, 100, 76]), 0x3646a8c9),
((.up 108 [106, 124, 76]), 0x3e46c8d5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows32OK : C6Projection.checkRows cut rows32 = true := by decide +kernel
private def rows33 : List C6Projection.Row := [((.up 108 [112, 100, 124]), 0x1f23846c8c9),
((.up 108 [112, 100, 76]), 0x3846c8c9),
((.up 108 [112, 100, 44]), 0x1c236464859),
((.up 108 [112, 124, 76]), 0x3e4708d9),
((.up 108 [112, 124, 44]), 0x1f23846c859),
((.up 108 [112, 76, 44]), 0x3846c859),
((.up 108 [100, 124, 76]), 0x3e46c8c9),
((.up 108 [100, 124, 44]), 0x1f236464859),
((.up 108 [100, 76, 44]), 0x36464859),
((.up 108 [124, 76, 44]), 0x3e46c859),
((.low 108 [107, 106, 112, 100, 124, 44]), 0x3e0700d91ac35064058),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 109 [110, 125, 77]), 0x1f63746d89b),
((.up 109 [111, 101, 77]), 0x1be36c6589b),
((.up 109 [111, 125, 77]), 0x1f637c6d89b),
((.low 109 [110, 111, 105, 101, 125, 45]), 0x3e86f0dc1b63486505a),
((.up 110 [109, 112, 106]), 0x1c23746d8d5),
((.up 110 [109, 112, 102]), 0x1c23746d8cd),
((.up 110 [109, 112, 126]), 0x1fa3846e8db),
((.up 110 [109, 106, 102]), 0x1ba36c6a8cd),
((.up 110 [109, 102, 126]), 0x1fa3746d8cd),
((.up 110 [112, 106, 102]), 0x1c23746a8cd),
((.up 110 [112, 106, 126]), 0x1fa3846e8d5),
((.up 110 [112, 106, 78]), 0x1c23746a89d),
((.up 110 [112, 102, 126]), 0x1fa3846e8cd),
((.up 110 [112, 102, 78]), 0x1c23746689d),
((.up 110 [112, 102, 46]), 0x1c23746685d),
((.up 110 [112, 126, 78]), 0x1fa3846e89d),
((.up 110 [112, 126, 46]), 0x1fa3846e85d),
((.up 110 [106, 102, 126]), 0x1fa3746a8cd),
((.up 110 [102, 126, 78]), 0x1fa3746689d),
((.low 110 [112, 106, 102, 126, 78, 46]), 0x3f0700dd1a83304e05c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows33OK : C6Projection.checkRows cut rows33 = true := by decide +kernel
private def rows34 : List C6Projection.Row := [((.low 110 [109, 106, 102, 126, 78, 46]), 0x3f06e8da1a83304e05c),
((.low 110 [109, 112, 106, 126, 78, 46]), 0x3f0700dd1b43504e05c),
((.low 110 [109, 112, 106, 102, 78, 46]), 0x3806e8da1a83304e05c),
((.low 110 [109, 112, 106, 102, 126, 46]), 0x3f0700dd1b43506605c),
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
((.up 111 [109, 107, 103]), 0x1be36c6b8cf),
((.up 111 [109, 107, 127]), 0x1fe37c6d8d7),
((.up 111 [109, 103, 127]), 0x1fe37c6d8cf),
((.up 111 [107, 103, 127]), 0x1fe37c6b8cf),
((.up 111 [107, 127, 79]), 0x1fe37c6b89f),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f),
((.up 111 [103, 127, 79]), 0x1fe37c6789f),
((.up 111 [103, 127, 47]), 0x1fe37c6785f),
((.low 111 [109, 107, 103, 127, 79, 47]), 0x3f86f8da1ac3384f05e),
((.low 111 [112, 109, 103, 127, 79, 47]), 0x3f8700df1b43384f05e),
((.low 111 [112, 109, 107, 127, 79, 47]), 0x3f8700df1b43584f05e),
((.low 111 [112, 109, 107, 103, 79, 47]), 0x3806f8da1ac3384f05e),
((.low 111 [112, 109, 107, 103, 127, 47]), 0x3f8700df1b43586705e),
((.up 112 [111, 110, 108]), 0x1c237c6e8d9),
((.up 112 [111, 110, 128]), 0x2023846f8dd),
((.up 112 [111, 110, 48]), 0x1c237c6e861)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows34OK : C6Projection.checkRows cut rows34 = true := by decide +kernel
private def rows35 : List C6Projection.Row := [((.up 112 [111, 108, 104]), 0x1c237c6c8d1),
((.up 112 [111, 108, 48]), 0x1c237c6c861),
((.up 112 [111, 104, 128]), 0x2023846f8d1),
((.up 112 [111, 104, 48]), 0x1c237c68861),
((.up 112 [111, 128, 48]), 0x2023846f861),
((.up 112 [110, 108, 104]), 0x1c23746c8d1),
((.up 112 [110, 108, 48]), 0x1c23746c861),
((.up 112 [110, 104, 48]), 0x1c237468861),
((.up 112 [108, 128, 48]), 0x2023846c861),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x400708dc1b034050060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x400708de1b034050060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x400708de1b834050060),
((.low 112 [111, 110, 108, 128, 80, 48]), 0x400708de1b836050060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x400708de1b836068060),
((.low 112 [111, 110, 108, 104, 128, 80]), 0x400708de1b8360680a0),
((.up 113 [114, 97, 49]), 0x39471863),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 114 [113, 122, 82]), 0x1ea394718a5),
((.up 115 [113, 119, 83]), 0x1de39c718a7),
((.up 115 [113, 123, 83]), 0x1ee39c718a7),
((.up 116 [120, 124, 100]), 0x1f23c4748c9),
((.up 116 [120, 124, 84]), 0x1f23c4748a9),
((.up 116 [120, 124, 52]), 0x1f23c474869),
((.up 116 [120, 100, 84]), 0x1e23a4648a9),
((.up 116 [120, 100, 52]), 0x1e23a464869),
((.up 116 [120, 84, 52]), 0x1e23a454869),
((.up 116 [124, 100, 84]), 0x1f23a4648a9),
((.up 116 [124, 100, 52]), 0x1f23a464869),
((.up 116 [124, 84, 52]), 0x1f23a454869),
((.low 116 [115, 114, 124, 100, 84, 52]), 0x3e0748e61c832054068)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows35OK : C6Projection.checkRows cut rows35 = true := by decide +kernel
private def rows36 : List C6Projection.Row := [((.low 116 [115, 114, 120, 100, 84, 52]), 0x3c0748e61c832054068),
((.low 116 [115, 114, 120, 124, 84, 52]), 0x3e0780e91cc39054068),
((.low 116 [115, 114, 120, 124, 100, 52]), 0x3e0780e91cc39064068),
((.cycle [116, 120, 124, 128]), 0x2023e4788e9),
((.up 117 [118, 113, 85]), 0x1da3ac718ab),
((.up 118 [120, 126, 102]), 0x1fa3c4768cd),
((.up 118 [120, 126, 86]), 0x1fa3c4768ad),
((.up 118 [120, 126, 54]), 0x1fa3c47686d),
((.up 118 [120, 102, 86]), 0x1e23b4668ad),
((.up 118 [120, 102, 54]), 0x1e23b46686d),
((.up 118 [120, 86, 54]), 0x1e23b45686d),
((.up 118 [126, 102, 86]), 0x1fa3b4668ad),
((.up 118 [126, 102, 54]), 0x1fa3b46686d),
((.up 118 [126, 86, 54]), 0x1fa3b45686d),
((.up 118 [102, 86, 54]), 0x1da3345686d),
((.low 118 [117, 114, 126, 102, 86, 54]), 0x3f0768ea1c83305606c),
((.low 118 [117, 120, 114, 102, 86, 54]), 0x3c0768ea1c83305606c),
((.low 118 [117, 120, 114, 126, 86, 54]), 0x3f0780ed1d43905606c),
((.low 118 [117, 120, 114, 126, 102, 54]), 0x3f0780ed1d43906606c),
((.cycle [118, 120, 126, 128]), 0x2023f4788ed),
((.up 119 [120, 127, 103]), 0x1fe3c4778cf),
((.up 119 [120, 127, 87]), 0x1fe3c4778af),
((.up 119 [120, 127, 55]), 0x1fe3c47786f),
((.up 119 [120, 103, 87]), 0x1e23bc678af),
((.up 119 [120, 87, 55]), 0x1e23bc5786f),
((.up 119 [127, 103, 87]), 0x1fe3bc678af),
((.up 119 [127, 103, 55]), 0x1fe3bc6786f),
((.up 119 [127, 87, 55]), 0x1fe3bc5786f),
((.up 119 [103, 87, 55]), 0x1de33c5786f),
((.low 119 [117, 115, 127, 103, 87, 55]), 0x3f8778ea1cc3385706e),
((.low 119 [120, 117, 115, 127, 87, 55]), 0x3f8780ef1d43985706e),
((.low 119 [120, 117, 115, 127, 103, 55]), 0x3f8780ef1d43986706e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows36OK : C6Projection.checkRows cut rows36 = true := by decide +kernel
private def rows37 : List C6Projection.Row := [((.cycle [119, 120, 127, 128]), 0x2023fc788ef),
((.up 120 [119, 118, 116]), 0x1e23bc768e9),
((.up 120 [119, 116, 128]), 0x2023c4778e9),
((.up 120 [119, 128, 56]), 0x2023c477871),
((.up 120 [119, 104, 56]), 0x1e23bc68871),
((.up 120 [118, 116, 56]), 0x1e23b474871),
((.up 120 [116, 128, 56]), 0x2023c474871),
((.up 120 [116, 104, 56]), 0x1e23a468871),
((.up 120 [128, 104, 56]), 0x2023c468871),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x400788ec1d034058070),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x400788ee1d034058070),
((.low 120 [119, 118, 128, 104, 88, 56]), 0x400788ee1d834058070),
((.low 120 [119, 118, 116, 104, 88, 56]), 0x3c4770ec1d034058070),
((.low 120 [119, 118, 116, 128, 88, 56]), 0x400788ee1d83a058070),
((.low 120 [119, 118, 116, 128, 104, 56]), 0x400788ee1d83a068070),
((.low 120 [119, 118, 116, 128, 104, 88]), 0x400788ee1d83a0680b0),
((.up 122 [124, 126, 106]), 0x1fa3e47a8d5),
((.up 122 [124, 126, 90]), 0x1fa3e47a8b5),
((.up 122 [124, 126, 58]), 0x1fa3e47a875),
((.up 122 [124, 106, 90]), 0x1f23d46a8b5),
((.up 122 [124, 90, 58]), 0x1f23d45a875),
((.low 122 [121, 126, 114, 106, 90, 58]), 0x3f07a8f21c83505a074),
((.low 122 [121, 124, 114, 106, 90, 58]), 0x3e07a8f21c83505a074),
((.low 122 [121, 124, 126, 114, 106, 58]), 0x3f07c0f51e43906a074),
((.up 123 [124, 121, 127]), 0x1fe3e47b8f3),
((.up 123 [124, 127, 107]), 0x1fe3e47b8d7),
((.up 123 [124, 127, 91]), 0x1fe3e47b8b7),
((.up 123 [124, 127, 59]), 0x1fe3e47b877),
((.up 123 [124, 107, 91]), 0x1f23dc6b8b7),
((.up 123 [124, 107, 59]), 0x1f23dc6b877),
((.up 123 [124, 91, 59]), 0x1f23dc5b877),
((.up 123 [127, 107, 91]), 0x1fe3dc6b8b7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows37OK : C6Projection.checkRows cut rows37 = true := by decide +kernel
private def rows38 : List C6Projection.Row := [((.up 123 [127, 107, 59]), 0x1fe3dc6b877),
((.up 123 [107, 91, 59]), 0x1ee35c5b877),
((.low 123 [121, 127, 115, 107, 91, 59]), 0x3f87b8f21cc3585b076),
((.low 123 [124, 121, 115, 107, 91, 59]), 0x3e07b8f21cc3585b076),
((.low 123 [124, 121, 127, 115, 91, 59]), 0x3f87c0f71e43985b076),
((.low 123 [124, 121, 127, 115, 107, 59]), 0x3f87c0f71e43986b076),
((.up 124 [123, 122, 116]), 0x1f23dc7a8e9),
((.up 124 [123, 128, 116]), 0x2023e47b8e9),
((.up 124 [123, 128, 108]), 0x2023e47b8d9),
((.up 124 [123, 116, 108]), 0x1f23dc748d9),
((.up 124 [123, 116, 92]), 0x1f23dc748b9),
((.up 124 [123, 116, 60]), 0x1f23dc74879),
((.up 124 [123, 108, 60]), 0x1f23dc6c879),
((.up 124 [122, 116, 108]), 0x1f23d4748d9),
((.up 124 [122, 116, 60]), 0x1f23d474879),
((.up 124 [122, 108, 60]), 0x1f23d46c879),
((.up 124 [128, 116, 108]), 0x2023e4748d9),
((.up 124 [128, 116, 60]), 0x2023e474879),
((.up 124 [128, 108, 60]), 0x2023e46c879),
((.up 124 [116, 108, 92]), 0x1f23a46c8b9),
((.up 124 [116, 108, 60]), 0x1f23a46c879),
((.up 124 [116, 92, 60]), 0x1f23a45c879),
((.up 124 [108, 92, 60]), 0x1f23645c879),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x4007c8f41d03605c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x4007c8f61d03605c078),
((.low 124 [123, 122, 116, 108, 92, 60]), 0x3e47b0f41d03605c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x4007c8f61e83605c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x4007c8f61e83a05c078),
((.low 124 [123, 122, 128, 116, 108, 92]), 0x4007c8f61e83a06c0b8),
((.up 125 [126, 127, 109]), 0x1fe3f47d8db),
((.up 125 [126, 127, 93]), 0x1fe3f47d8bb),
((.up 125 [126, 109, 61]), 0x1fa3ec6d87b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows38OK : C6Projection.checkRows cut rows38 = true := by decide +kernel
private def rows39 : List C6Projection.Row := [((.up 125 [127, 109, 61]), 0x1fe3ec6d87b),
((.low 125 [127, 121, 117, 109, 93, 61]), 0x3f87d8f21d43685d07a),
((.low 125 [126, 121, 117, 109, 93, 61]), 0x3f07d8f21d43685d07a),
((.low 125 [126, 127, 121, 117, 93, 61]), 0x3f87e0fb1e43a85d07a),
((.up 126 [125, 118, 94]), 0x1fa3ec768bd),
((.up 126 [125, 110, 94]), 0x1fa3ec6e8bd),
((.up 126 [122, 118, 110]), 0x1fa3d4768dd),
((.up 126 [122, 118, 94]), 0x1fa3d4768bd),
((.up 126 [122, 110, 94]), 0x1fa3d46e8bd),
((.up 126 [118, 110, 94]), 0x1fa3b46e8bd),
((.up 126 [118, 94, 62]), 0x1fa3b45e87d),
((.up 126 [110, 94, 62]), 0x1fa3745e87d),
((.low 126 [128, 122, 118, 110, 94, 62]), 0x4007e8f41d83705e07c),
((.low 126 [125, 128, 118, 110, 94, 62]), 0x4007e8fa1d83705e07c),
((.low 126 [125, 128, 122, 110, 94, 62]), 0x4007e8fa1e83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0x4007e8fa1e83b05e07c),
((.low 126 [125, 128, 122, 118, 110, 62]), 0x4007e8fa1e83b06e07c),
((.up 127 [128, 123, 63]), 0x2023fc7b87f),
((.up 127 [125, 123, 95]), 0x1fe3ec7b8bf),
((.up 127 [125, 111, 95]), 0x1fe3ec6f8bf),
((.up 127 [123, 119, 111]), 0x1fe3dc778df),
((.up 127 [123, 119, 95]), 0x1fe3dc778bf),
((.up 127 [123, 119, 63]), 0x1fe3dc7787f),
((.up 127 [123, 111, 95]), 0x1fe3dc6f8bf),
((.up 127 [123, 111, 63]), 0x1fe3dc6f87f),
((.up 127 [123, 95, 63]), 0x1fe3dc5f87f),
((.up 127 [119, 111, 95]), 0x1fe3bc6f8bf),
((.up 127 [119, 111, 63]), 0x1fe3bc6f87f),
((.up 127 [111, 95, 63]), 0x1fe37c5f87f),
((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e),
((.low 127 [128, 125, 119, 111, 95, 63]), 0x4007f8fa1dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows39OK : C6Projection.checkRows cut rows39 = true := by decide +kernel
private def rows40 : List C6Projection.Row := [((.low 127 [128, 125, 123, 119, 95, 63]), 0x4007f8fa1ec3b85f07e),
((.up 128 [127, 126, 120]), 0x2023fc7e8f1),
((.up 128 [127, 126, 112]), 0x2023fc7e8e1),
((.up 128 [127, 126, 96]), 0x4047f8fd),
((.up 128 [127, 124, 120]), 0x2023fc7c8f1),
((.up 128 [127, 124, 112]), 0x2023fc7c8e1),
((.up 128 [127, 124, 96]), 0x4047f8f9),
((.up 128 [127, 120, 112]), 0x2023fc788e1),
((.up 128 [127, 120, 96]), 0x4047f8f1),
((.up 128 [127, 112, 96]), 0x4047f8e1),
((.up 128 [126, 124, 120]), 0x2023f47c8f1),
((.up 128 [126, 124, 112]), 0x2023f47c8e1),
((.up 128 [126, 124, 96]), 0x4047e8f9),
((.up 128 [126, 120, 112]), 0x2023f4788e1),
((.up 128 [126, 120, 96]), 0x4047e8f1),
((.up 128 [126, 112, 96]), 0x4047e8e1),
((.up 128 [124, 120, 112]), 0x2023e4788e1),
((.up 128 [124, 120, 96]), 0x4047c8f1),
((.up 128 [124, 112, 96]), 0x4047c8e1),
((.up 128 [120, 112, 96]), 0x404788e1),
((.low 128 [127, 126, 124, 120, 112, 64]), 0x808fe1f83e0780e0),
((.nth 9 19 42), 0x6b8a912a15c14815),
((.nth 9 31 35), 0xc912a12420815),
((.nth 9 31 42), 0xd712a15c20815),
((.nth 9 31 47), 0xe112a18420815),
((.nth 9 35 47), 0x708c912a18424815),
((.nth 9 42 47), 0x708d712a1842b815),
((.nth 10 31 47), 0xe112e18420817),
((.nth 11 17 31), 0x14a10412819),
((.nth 11 18 31), 0x14e10413819),
((.nth 11 19 26), 0xb71520dc14819),
((.nth 11 19 31), 0x15210414819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows40OK : C6Projection.checkRows cut rows40 = true := by decide +kernel
private def rows41 : List C6Projection.Row := [((.nth 11 19 35), 0xc915212414819),
((.nth 11 19 41), 0x1aa2a414819),
((.nth 11 19 42), 0xd715215c14819),
((.nth 11 19 55), 0xf11521c414819),
((.nth 11 19 57), 0xf51521d414819),
((.nth 11 19 58), 0xf71521dc14819),
((.nth 11 19 59), 0xf91521e414819),
((.nth 11 19 62), 0xff1521fc14819),
((.nth 11 20 31), 0x15610415819),
((.nth 11 20 35), 0xc915612415819),
((.nth 11 21 31), 0x15a10416819),
((.nth 11 22 25), 0xb515e0d417819),
((.nth 11 22 31), 0x15e10417819),
((.nth 11 22 55), 0xf115e1c417819),
((.nth 11 22 59), 0xf915e1e417819),
((.nth 11 22 62), 0xff15e1fc17819),
((.nth 11 24 31), 0x16610419819),
((.nth 11 25 31), 0x16a1041a819),
((.nth 11 26 31), 0x16e1041b819),
((.nth 11 26 47), 0xe116e1841b819),
((.nth 11 26 54), 0xef16e1bc1b819),
((.nth 11 29 59), 0xf917a1e41e819),
((.nth 11 30 55), 0xf117e1c41f819),
((.nth 11 31 35), 0x19212420819),
((.nth 11 31 37), 0x19a13420819),
((.nth 11 31 38), 0x19e13c20819),
((.nth 11 31 41), 0x35420819),
((.nth 11 31 42), 0x1ae15c20819),
((.nth 11 31 45), 0x1ba17420819),
((.nth 11 31 46), 0x1be17c20819),
((.nth 11 31 47), 0x1c218420819),
((.nth 11 31 53), 0x1da1b420819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows41OK : C6Projection.checkRows cut rows41 = true := by decide +kernel
private def rows42 : List C6Projection.Row := [((.nth 11 31 54), 0x1de1bc20819),
((.nth 11 31 55), 0x1e21c420819),
((.nth 11 31 57), 0x1ea1d420819),
((.nth 11 31 58), 0x1ee1dc20819),
((.nth 11 31 59), 0x1f21e420819),
((.nth 11 31 60), 0x1f61ec20819),
((.nth 11 31 61), 0x1fa1f420819),
((.nth 11 31 62), 0x1fe1fc20819),
((.nth 11 35 37), 0xcd19213424819),
((.nth 11 35 41), 0x1aa32424819),
((.nth 11 35 47), 0xe119218424819),
((.nth 11 35 55), 0xf11921c424819),
((.nth 11 35 59), 0xf91921e424819),
((.nth 11 35 62), 0xff1921fc24819),
((.nth 11 37 41), 0x1aa33426819),
((.nth 11 37 61), 0xfd19a1f426819),
((.nth 11 38 42), 0xd719e15c27819),
((.nth 11 41 42), 0x1ae3542b819),
((.nth 11 41 47), 0x1c235430819),
((.nth 11 41 55), 0x1e235438819),
((.nth 11 41 62), 0x1fe3543f819),
((.nth 11 42 47), 0xe11ae1842b819),
((.nth 11 42 55), 0xf11ae1c42b819),
((.nth 11 46 55), 0xf11be1c42f819),
((.nth 11 46 59), 0xf91be1e42f819),
((.nth 11 47 51), 0xe91c21a430819),
((.nth 11 47 55), 0xf11c21c430819),
((.nth 11 47 57), 0xf51c21d430819),
((.nth 11 47 58), 0xf71c21dc30819),
((.nth 11 47 59), 0xf91c21e430819),
((.nth 11 47 62), 0xff1c21fc30819),
((.nth 11 53 59), 0xf91da1e436819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows42OK : C6Projection.checkRows cut rows42 = true := by decide +kernel
private def rows43 : List C6Projection.Row := [((.nth 11 55 57), 0xf51e21d438819),
((.nth 11 55 59), 0xf91e21e438819),
((.nth 11 55 62), 0xff1e21fc38819),
((.nth 11 59 62), 0xff1f21fc3c819),
((.nth 17 31 41), 0x1aa29420825),
((.nth 17 31 55), 0xf114a1c420825),
((.nth 17 31 58), 0xf714a1dc20825),
((.nth 19 31 35), 0xc915212420829),
((.nth 19 31 37), 0xcd15213420829),
((.nth 19 31 41), 0x1aa2a420829),
((.nth 19 31 42), 0xd715215c20829),
((.nth 19 31 47), 0xe115218420829),
((.nth 19 31 55), 0xf11521c420829),
((.nth 19 31 57), 0xf51521d420829),
((.nth 19 31 58), 0xf71521dc20829),
((.nth 19 31 59), 0xf91521e420829),
((.nth 19 35 42), 0x6b8c915215c24829),
((.nth 19 41 42), 0xd71aa2a42b829),
((.nth 19 41 47), 0xe11aa2a430829),
((.nth 19 41 59), 0xf91aa2a43c829),
((.nth 19 42 47), 0x708d71521842b829),
((.nth 19 42 59), 0x7c8d71521e42b829),
((.nth 20 31 37), 0xcd1561342082b),
((.nth 24 35 37), 0x668c916613424833),
((.nth 26 31 35), 0xc916e12420837),
((.nth 26 31 55), 0xf116e1c420837),
((.nth 29 31 47), 0xe117a1842083d),
((.nth 29 31 59), 0xf917a1e42083d),
((.nth 29 47 59), 0x7c8e117a1e43083d),
((.nth 31 35 37), 0xcd19213424841),
((.nth 31 35 41), 0x1aa32424841),
((.nth 31 35 45), 0xdd19217424841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows43OK : C6Projection.checkRows cut rows43 = true := by decide +kernel
private def rows44 : List C6Projection.Row := [((.nth 31 35 47), 0xe119218424841),
((.nth 31 35 55), 0xf11921c424841),
((.nth 31 35 59), 0xf91921e424841),
((.nth 31 37 47), 0xe119a18426841),
((.nth 31 37 55), 0xf119a1c426841),
((.nth 31 37 59), 0xf919a1e426841),
((.nth 31 38 62), 0xff19e1fc27841),
((.nth 31 41 47), 0x1c235430841),
((.nth 31 41 51), 0x1d235434841),
((.nth 31 41 55), 0x1e235438841),
((.nth 31 41 59), 0x1f23543c841),
((.nth 31 41 61), 0x1fa3543e841),
((.nth 31 42 47), 0xe11ae1842b841),
((.nth 31 42 59), 0xf91ae1e42b841),
((.nth 31 45 55), 0xf11ba1c42e841),
((.nth 31 45 59), 0xf91ba1e42e841),
((.nth 31 46 47), 0xe11be1842f841),
((.nth 31 46 55), 0xf11be1c42f841),
((.nth 31 46 59), 0xf91be1e42f841),
((.nth 31 47 51), 0xe91c21a430841),
((.nth 31 47 53), 0xed1c21b430841),
((.nth 31 47 54), 0xef1c21bc30841),
((.nth 31 47 55), 0xf11c21c430841),
((.nth 31 47 58), 0xf71c21dc30841),
((.nth 31 47 59), 0xf91c21e430841),
((.nth 31 47 61), 0xfd1c21f430841),
((.nth 31 53 59), 0xf91da1e436841),
((.nth 31 54 59), 0xf91de1e437841),
((.nth 31 55 57), 0xf51e21d438841),
((.nth 31 55 58), 0xf71e21dc38841),
((.nth 31 55 59), 0xf91e21e438841),
((.nth 31 55 60), 0xfb1e21ec38841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows44OK : C6Projection.checkRows cut rows44 = true := by decide +kernel
private def rows45 : List C6Projection.Row := [((.nth 31 55 61), 0xfd1e21f438841),
((.nth 31 55 62), 0xff1e21fc38841),
((.nth 31 59 60), 0xfb1f21ec3c841),
((.nth 31 59 61), 0xfd1f21f43c841),
((.nth 31 59 62), 0xff1f21fc3c841),
((.nth 35 37 41), 0xd519a32426849),
((.nth 35 37 46), 0x6f8cd19217c26849),
((.nth 35 37 47), 0x708cd19218426849),
((.nth 35 37 58), 0x7b8cd1921dc26849),
((.nth 35 37 59), 0x7c8cd1921e426849),
((.nth 35 41 47), 0xe11aa32430849),
((.nth 35 41 55), 0xf11aa32438849),
((.nth 35 41 59), 0xf91aa3243c849),
((.nth 35 42 59), 0x7c8d71921e42b849),
((.nth 35 47 55), 0x788e11921c430849),
((.nth 35 47 58), 0x7b8e11921dc30849),
((.nth 35 47 62), 0x7f8e11921fc30849),
((.nth 35 55 59), 0x7c8f11921e438849),
((.nth 37 47 55), 0x788e119a1c43084d),
((.nth 37 55 61), 0x7e8f119a1f43884d),
((.nth 41 42 47), 0xe11ae35430857),
((.nth 41 42 59), 0xf91ae3543c857),
((.nth 41 47 55), 0xf11c235438861),
((.nth 41 47 59), 0xf91c23543c861),
((.nth 41 55 59), 0xf91e23543c871),
((.nth 47 53 59), 0x7c8ed1c21e436861),
((.nth 47 54 59), 0x7c8ef1c21e437861),
((.nth 47 55 58), 0x7b8f11c21dc38861),
((.nth 47 55 59), 0x7c8f11c21e438861),
((.nth 47 55 62), 0x7f8f11c21fc38861),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows45OK : C6Projection.checkRows cut rows45 = true := by decide +kernel
private def rows46 : List C6Projection.Row := [((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 19 0 35 0), 0x1902a024028),
((.pair 19 0 59 0), 0x1f02a03c028),
((.pair 21 0 25 0), 0x1682b01a02c),
((.pair 21 0 32 1), 0x5602c),
((.pair 21 0 37 0), 0x1982b02602c),
((.pair 21 0 55 0), 0x1e02b03802c),
((.pair 22 0 25 0), 0x1682b81a02e),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 25 0 35 0), 0x1902d024034),
((.pair 25 0 38 0), 0x19c2d027034),
((.pair 25 0 47 0), 0x1c02d030034),
((.pair 25 0 55 0), 0x1e02d038034),
((.pair 26 0 32 1), 0x5b036),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 47 0), 0x70060),
((.pair 32 1 55 0), 0x78070),
((.pair 32 1 59 0), 0x7c078),
((.pair 32 1 61 0), 0x7e07c),
((.pair 32 1 62 0), 0x7f07e),
((.pair 35 0 59 0), 0x1f03203c048),
((.pair 37 0 38 0), 0x19c3302704c),
((.pair 37 0 55 0), 0x1e03303804c),
((.pair 38 0 42 0), 0x1ac3382b04e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows46OK : C6Projection.checkRows cut rows46 = true := by decide +kernel
private def rows47 : List C6Projection.Row := [((.pair 38 0 47 0), 0x1c03383004e),
((.hole 3), 0x82044008),
((.firstc false 1 3), 0x155209),
((.hole 5), 0x8304600c),
((.stayc false 2 1), 0x15f2ab),
((.incc false 2 2 5), 0xb0155a0d),
((.hole 6), 0x8384700e),
((.stayc false 3 1), 0x1692bf),
((.stayc false 3 2), 0x16a2c1),
((.incc false 3 2 6), 0xb515fa0f),
((.hole 9), 0x8504a014),
((.stayc false 4 1), 0x1732d3),
((.stayc false 4 2), 0x1742d5),
((.incc false 4 2 9), 0xba169a15),
((.hole 10), 0x8584b016),
((.stayc false 5 1), 0x17d2e7),
((.stayc false 5 2), 0x17e2e9),
((.incc false 5 3 10), 0xbf974a17),
((.stayc false 6 1), 0x1872fb),
((.stayc false 6 2), 0x1882fd),
((.stayc false 6 3), 0x1892ff),
((.hole 15), 0x88050020),
((.stayc false 7 2), 0x192311),
((.incc false 7 2 15), 0xc9187a21),
((.incc false 7 3 15), 0xc9988a21),
((.incc false 7 4 15), 0xca189a21),
((.stayc false 8 2), 0x19c325),
((.stayc false 8 3), 0x19d327),
((.stayc false 8 4), 0x19e329),
((.hole 18), 0x89853026),
((.stayc false 9 2), 0x1a6339),
((.stayc false 9 3), 0x1a733b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows47OK : C6Projection.checkRows cut rows47 = true := by decide +kernel
private def rows48 : List C6Projection.Row := [((.stayc false 9 4), 0x1a833d),
((.incc false 9 4 18), 0xd419da27),
((.stayc false 10 2), 0x1b034d),
((.stayc false 10 3), 0x1b134f),
((.stayc false 10 4), 0x1b2351),
((.hole 23), 0x8c058030),
((.stayc false 11 3), 0x1bb363),
((.incc false 11 3 23), 0xdd9b0a31),
((.incc false 11 5 23), 0xde9b2a31),
((.hole 24), 0x8c859032),
((.stayc false 12 3), 0x1c5377),
((.incc false 12 4 24), 0xe31bba33),
((.stayc false 12 5), 0x1c737b),
((.hole 27), 0x8e05c038),
((.stayc false 13 4), 0x1d038d),
((.incc false 13 4 27), 0xe81c5a39),
((.stayc false 13 5), 0x1d138f),
((.incc false 13 6 27), 0xe91c7a39),
((.stayc false 14 4), 0x1da3a1),
((.stayc false 14 5), 0x1db3a3),
((.stayc false 14 6), 0x1dc3a5),
((.stayc false 15 4), 0x1e43b5),
((.stayc false 15 5), 0x1e53b7),
((.stayc false 15 6), 0x1e63b9),
((.hole 33), 0x91062044),
((.incc false 16 5 33), 0xf79e4a45),
((.incc false 16 6 33), 0xf81e5a45),
((.incc false 16 7 33), 0xf89e6a45),
((.hole 34), 0x91863046),
((.stayc false 17 5), 0x1f93df),
((.stayc false 17 6), 0x1fa3e1),
((.incc false 17 6 34), 0xfd1efa47)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows48OK : C6Projection.checkRows cut rows48 = true := by decide +kernel
private def rows49 : List C6Projection.Row := [((.stayc false 17 7), 0x1fb3e3),
((.hole 36), 0x9286504a),
((.incc false 18 6 36), 0x1021f9a4b),
((.stayc false 18 7), 0x2053f7),
((.incc false 18 7 36), 0x1029faa4b),
((.hole 39), 0x94068050),
((.stayc false 19 7), 0x20f40b),
((.incc false 19 7 39), 0x107a04a51),
((.incc false 19 8 39), 0x108205a51),
((.hole 40), 0x94869052),
((.stayc false 20 7), 0x21941f),
((.stayc false 20 8), 0x21a421),
((.incc false 20 8 40), 0x10d20fa53),
((.incc false 20 9 40), 0x10da10a53),
((.stayc false 21 7), 0x223433),
((.stayc false 21 8), 0x224435),
((.stayc false 21 9), 0x225437),
((.hole 45), 0x9706e05c),
((.stayc false 22 8), 0x22e449),
((.incc false 22 8 45), 0x117223a5d),
((.stayc false 22 9), 0x22f44b),
((.incc false 22 9 45), 0x117a24a5d),
((.stayc false 23 8), 0x23845d),
((.stayc false 23 9), 0x23945f),
((.stayc false 24 8), 0x242471),
((.stayc false 24 9), 0x243473),
((.stayc false 25 8), 0x24c485),
((.stayc false 25 9), 0x24d487),
((.stayc false 26 8), 0x256499),
((.stayc false 26 9), 0x25749b),
((.hole 54), 0x9b87706e),
((.stayc false 27 8), 0x2604ad)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows49OK : C6Projection.checkRows cut rows49 = true := by decide +kernel
private def rows50 : List C6Projection.Row := [((.stayc false 27 9), 0x2614af),
((.incc false 27 9 54), 0x130a56a6f),
((.hole 57), 0x9d07a074),
((.stayc false 28 9), 0x26b4c3),
((.incc false 28 9 57), 0x135a60a75),
((.hole 58), 0x9d87b076),
((.stayc false 29 9), 0x2754d7),
((.incc false 29 10 58), 0x13b26ba77),
((.stayc false 30 9), 0x27f4eb),
((.stayc false 30 10), 0x2804ed),
((.hole 63), 0x140100),
((.stayc false 31 10), 0x28a501),
((.incc false 31 10 63), 0x14527fa81),
((.capc false), 0x515),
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
((.stayc true 6 3), 0x2d3593)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows50OK : C6Projection.checkRows cut rows50 = true := by decide +kernel
private def rows51 : List C6Projection.Row := [((.stayc true 6 4), 0x2d4595),
((.incc true 6 4 13), 0x16a2c9a1d),
((.incc true 6 5 13), 0x16aacaa1d),
((.hole 14), 0x8784f01e),
((.stayc true 7 3), 0x2dd5a7),
((.stayc true 7 4), 0x2de5a9),
((.incc true 7 4 14), 0x16f2d3a1f),
((.stayc true 7 5), 0x2df5ab),
((.incc true 7 5 14), 0x16fad4a1f),
((.incc true 7 6 14), 0x1702d5a1f),
((.hole 16), 0x88851022),
((.incc true 8 4 16), 0x1742dda23),
((.incc true 8 5 16), 0x174adea23),
((.incc true 8 6 16), 0x1752dfa23),
((.incc true 8 7 16), 0x175ae0a23),
((.stayc true 9 4), 0x2f25d1),
((.stayc true 9 5), 0x2f35d3),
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
((.stayc true 13 4), 0x31a621)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows51OK : C6Projection.checkRows cut rows51 = true := by decide +kernel
private def rows52 : List C6Projection.Row := [((.stayc true 13 5), 0x31b623),
((.stayc true 13 6), 0x31c625),
((.stayc true 13 7), 0x31d627),
((.hole 28), 0x8e85d03a),
((.stayc true 14 5), 0x325637),
((.incc true 14 5 28), 0x192b1aa3b),
((.stayc true 14 6), 0x326639),
((.incc true 14 6 28), 0x19331ba3b),
((.stayc true 14 7), 0x32763b),
((.incc true 14 7 28), 0x193b1ca3b),
((.stayc true 15 5), 0x32f64b),
((.stayc true 15 6), 0x33064d),
((.stayc true 15 7), 0x33164f),
((.stayc true 16 5), 0x33965f),
((.stayc true 16 6), 0x33a661),
((.stayc true 16 7), 0x33b663),
((.stayc true 17 5), 0x343673),
((.stayc true 17 6), 0x344675),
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
((.hole 44), 0x9686d05a)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows52OK : C6Projection.checkRows cut rows52 = true := by decide +kernel
private def rows53 : List C6Projection.Row := [((.incc true 22 6 44), 0x1bb36ba5b),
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
((.stayc true 31 10), 0x3d4795),
((.capc true), 0x7a9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows53OK : C6Projection.checkRows cut rows53 = true := by decide +kernel
private def rows : List C6Projection.Row := (((((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12)))) ++ (((rows13 ++ (rows14 ++ rows15)) ++ ((rows16 ++ rows17) ++ (rows18 ++ rows19))) ++ ((rows20 ++ (rows21 ++ rows22)) ++ ((rows23 ++ rows24) ++ (rows25 ++ rows26))))) ++ ((((rows27 ++ (rows28 ++ rows29)) ++ (rows30 ++ (rows31 ++ rows32))) ++ ((rows33 ++ (rows34 ++ rows35)) ++ ((rows36 ++ rows37) ++ (rows38 ++ rows39)))) ++ (((rows40 ++ (rows41 ++ rows42)) ++ ((rows43 ++ rows44) ++ (rows45 ++ rows46))) ++ ((rows47 ++ (rows48 ++ rows49)) ++ ((rows50 ++ rows51) ++ (rows52 ++ rows53))))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12)))) ++ (((rows13 ++ (rows14 ++ rows15)) ++ ((rows16 ++ rows17) ++ (rows18 ++ rows19))) ++ ((rows20 ++ (rows21 ++ rows22)) ++ ((rows23 ++ rows24) ++ (rows25 ++ rows26))))) ((((rows27 ++ (rows28 ++ rows29)) ++ (rows30 ++ (rows31 ++ rows32))) ++ ((rows33 ++ (rows34 ++ rows35)) ++ ((rows36 ++ rows37) ++ (rows38 ++ rows39)))) ++ (((rows40 ++ (rows41 ++ rows42)) ++ ((rows43 ++ rows44) ++ (rows45 ++ rows46))) ++ ((rows47 ++ (rows48 ++ rows49)) ++ ((rows50 ++ rows51) ++ (rows52 ++ rows53))))) (C6Projection.checkJoin cut (((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12)))) (((rows13 ++ (rows14 ++ rows15)) ++ ((rows16 ++ rows17) ++ (rows18 ++ rows19))) ++ ((rows20 ++ (rows21 ++ rows22)) ++ ((rows23 ++ rows24) ++ (rows25 ++ rows26)))) (C6Projection.checkJoin cut ((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ((rows6 ++ (rows7 ++ rows8)) ++ ((rows9 ++ rows10) ++ (rows11 ++ rows12))) (C6Projection.checkJoin cut (rows0 ++ (rows1 ++ rows2)) (rows3 ++ (rows4 ++ rows5)) (C6Projection.checkJoin cut rows0 (rows1 ++ rows2) rows0OK (C6Projection.checkJoin cut rows1 rows2 rows1OK rows2OK)) (C6Projection.checkJoin cut rows3 (rows4 ++ rows5) rows3OK (C6Projection.checkJoin cut rows4 rows5 rows4OK rows5OK))) (C6Projection.checkJoin cut (rows6 ++ (rows7 ++ rows8)) ((rows9 ++ rows10) ++ (rows11 ++ rows12)) (C6Projection.checkJoin cut rows6 (rows7 ++ rows8) rows6OK (C6Projection.checkJoin cut rows7 rows8 rows7OK rows8OK)) (C6Projection.checkJoin cut (rows9 ++ rows10) (rows11 ++ rows12) (C6Projection.checkJoin cut rows9 rows10 rows9OK rows10OK) (C6Projection.checkJoin cut rows11 rows12 rows11OK rows12OK)))) (C6Projection.checkJoin cut ((rows13 ++ (rows14 ++ rows15)) ++ ((rows16 ++ rows17) ++ (rows18 ++ rows19))) ((rows20 ++ (rows21 ++ rows22)) ++ ((rows23 ++ rows24) ++ (rows25 ++ rows26))) (C6Projection.checkJoin cut (rows13 ++ (rows14 ++ rows15)) ((rows16 ++ rows17) ++ (rows18 ++ rows19)) (C6Projection.checkJoin cut rows13 (rows14 ++ rows15) rows13OK (C6Projection.checkJoin cut rows14 rows15 rows14OK rows15OK)) (C6Projection.checkJoin cut (rows16 ++ rows17) (rows18 ++ rows19) (C6Projection.checkJoin cut rows16 rows17 rows16OK rows17OK) (C6Projection.checkJoin cut rows18 rows19 rows18OK rows19OK))) (C6Projection.checkJoin cut (rows20 ++ (rows21 ++ rows22)) ((rows23 ++ rows24) ++ (rows25 ++ rows26)) (C6Projection.checkJoin cut rows20 (rows21 ++ rows22) rows20OK (C6Projection.checkJoin cut rows21 rows22 rows21OK rows22OK)) (C6Projection.checkJoin cut (rows23 ++ rows24) (rows25 ++ rows26) (C6Projection.checkJoin cut rows23 rows24 rows23OK rows24OK) (C6Projection.checkJoin cut rows25 rows26 rows25OK rows26OK))))) (C6Projection.checkJoin cut (((rows27 ++ (rows28 ++ rows29)) ++ (rows30 ++ (rows31 ++ rows32))) ++ ((rows33 ++ (rows34 ++ rows35)) ++ ((rows36 ++ rows37) ++ (rows38 ++ rows39)))) (((rows40 ++ (rows41 ++ rows42)) ++ ((rows43 ++ rows44) ++ (rows45 ++ rows46))) ++ ((rows47 ++ (rows48 ++ rows49)) ++ ((rows50 ++ rows51) ++ (rows52 ++ rows53)))) (C6Projection.checkJoin cut ((rows27 ++ (rows28 ++ rows29)) ++ (rows30 ++ (rows31 ++ rows32))) ((rows33 ++ (rows34 ++ rows35)) ++ ((rows36 ++ rows37) ++ (rows38 ++ rows39))) (C6Projection.checkJoin cut (rows27 ++ (rows28 ++ rows29)) (rows30 ++ (rows31 ++ rows32)) (C6Projection.checkJoin cut rows27 (rows28 ++ rows29) rows27OK (C6Projection.checkJoin cut rows28 rows29 rows28OK rows29OK)) (C6Projection.checkJoin cut rows30 (rows31 ++ rows32) rows30OK (C6Projection.checkJoin cut rows31 rows32 rows31OK rows32OK))) (C6Projection.checkJoin cut (rows33 ++ (rows34 ++ rows35)) ((rows36 ++ rows37) ++ (rows38 ++ rows39)) (C6Projection.checkJoin cut rows33 (rows34 ++ rows35) rows33OK (C6Projection.checkJoin cut rows34 rows35 rows34OK rows35OK)) (C6Projection.checkJoin cut (rows36 ++ rows37) (rows38 ++ rows39) (C6Projection.checkJoin cut rows36 rows37 rows36OK rows37OK) (C6Projection.checkJoin cut rows38 rows39 rows38OK rows39OK)))) (C6Projection.checkJoin cut ((rows40 ++ (rows41 ++ rows42)) ++ ((rows43 ++ rows44) ++ (rows45 ++ rows46))) ((rows47 ++ (rows48 ++ rows49)) ++ ((rows50 ++ rows51) ++ (rows52 ++ rows53))) (C6Projection.checkJoin cut (rows40 ++ (rows41 ++ rows42)) ((rows43 ++ rows44) ++ (rows45 ++ rows46)) (C6Projection.checkJoin cut rows40 (rows41 ++ rows42) rows40OK (C6Projection.checkJoin cut rows41 rows42 rows41OK rows42OK)) (C6Projection.checkJoin cut (rows43 ++ rows44) (rows45 ++ rows46) (C6Projection.checkJoin cut rows43 rows44 rows43OK rows44OK) (C6Projection.checkJoin cut rows45 rows46 rows45OK rows46OK))) (C6Projection.checkJoin cut (rows47 ++ (rows48 ++ rows49)) ((rows50 ++ rows51) ++ (rows52 ++ rows53)) (C6Projection.checkJoin cut rows47 (rows48 ++ rows49) rows47OK (C6Projection.checkJoin cut rows48 rows49 rows48OK rows49OK)) (C6Projection.checkJoin cut (rows50 ++ rows51) (rows52 ++ rows53) (C6Projection.checkJoin cut rows50 rows51 rows50OK rows51OK) (C6Projection.checkJoin cut rows52 rows53 rows52OK rows53OK))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h42 h76 h96 h64 h97
  have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = true := (C6Projection.modelSeenZ z d' w' 42 (by decide)).mpr h42
  have m76 : Higher.Six.model (C6Projection.ofZ z) d' w' 76 = true := (C6Projection.modelSeenZ z d' w' 76 (by decide)).mpr h76
  have m96 : Higher.Six.model (C6Projection.ofZ z) d' w' 96 = true := (C6Projection.modelSeenZ z d' w' 96 (by decide)).mpr h96
  have m64 : Higher.Six.model (C6Projection.ofZ z) d' w' 64 = false := Bool.eq_false_iff.mpr (fun e => h64 ((C6Projection.modelSeenZ z d' w' 64 (by decide)).mp e))
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  apply Case0.close hs hc sub
  intro k hk
  change (0xa000000000200000100000000002000000000000000000000 : Nat).testBit k = true at hk
  rw [show (0xa000000000200000100000000002000000000000000000000 : Nat) = (2^85) ||| ((2^153) ||| ((2^193) ||| ((2^128) ||| ((2^195))))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [m42,m76,m96,m64,m97]
