import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def rootWords : List Nat := [0x2,0x82,0x1a,0x9a,0x62,0xe2,0x10,0x90,0x10601c02803,0x2041081101201401802003,0x10a20c02803,0x2a02402803,0x2a03402803,0x8a05402803,0x2082102202402803004005,0x8e05c03803,0x8e09c03803,0x20c2182302602c03804007,0x5204404807,0x9204404807,0x5204404805,0x9204404805,0x5206408809,0x9206408809,0x920a408809,0x12222408809,0x9606c05803,0x5a04406805,0x9a04406805,0x5a0740880d,0x9a0740880d,0x9a0b40880d,0x1222340880d,0x5e04407807,0x9e04407807,0x5e07c0880f,0x9e07c0880f,0x9e0bc0880f,0x12223c0880f,0x1220440780d,0x12204407809,0x1220840880f,0x1220c40880f,0x1221440880f,0x12204406809,0x1220840880d,0x1220c40880d,0x1221440880d,0x12208408809,0x1220c408809,0x12214408809,0x1220c410811,0x12214410811,0x12214418811,0x2201401802002203806008,0x14224410811,0x16224418811,0x1a224428811,0x6606c09803,0x740c815,0x640a805,0xd40c815,0xd40e815,0xd40a805,0x2540a805,0x2541a815,0x2282501a01c03005409004,0x2540c815,0x1d41a815,0x8a903,0x6e07c0c817,0xae07c0c817,0xae0640b807,0xae0dc0c817,0xae0dc0b807,0x12e15c1b817,0x22c2582b03603c05c09006,0x22c2581b01e03005c09006,0x25c0c817,0x8b903,0x640b815,0x840c817,0xe40c817,0xe40c815,0xe410819,0x2301601c0200320580a008,0x2e41c819,0x3642c819,0x13607c0e81b,0x1360ec0e81b,0x1360ec0f81b,0x2341681d01e03806c0900a,0x13a26c0e81b,0x13e26c0f81b,0x17626c1d81b,0x1b626c2d81b,0x8d903,0x8d915,0x2382702e03c0400740a00c,0x23c2782f03e04007c0b00e,0x8f911,0x820840f811,0xc20840f811,0x420740c811,0xc20840e811,0x820840c811,0xc20840c811,0xc210410811,0xc60cc11803,0x6a0b414825,0x5a0a412805,0xca0b414825,0x14a0b414825,0x6a0a412805,0xca0d414825,0x14a0d414825,0x14a0a412805,0x6a0b412805,0xca0d416825,0x14a0d416825,0x2482903203405009411004,0x2482903202c05009411004,0x720d414825,0x15229414825,0x92903,0x6e0bc14827,0x5e0a413807,0xce0bc14827,0x14e0bc14827,0x6e0a413807,0xce0dc14827,0x14e0dc14827,0x6e0bc13807,0xce0dc17827,0x14e0dc17827,0x24c2983303605c09c11006,0x24c2983303605009c11006,0x720dc14827,0x93903,0x2502a0340380600a412008,0x2502a0340380600a413008,0x2502a03403005209812008,0x2502a0340380600a413024,0x2501a01c03005209812008,0xf21a41c829,0x94911,0x94919,0x760bc1682b,0xd60bc1682b,0x2542a83503a0580ac1100a,0x9591b,0x5a0ac1280d,0xda0b415825,0x2582b03603c0600b41200c,0x2582b03603c0600b41500c,0x2582b01e03005a0a81200c,0xfa1b41e82d,0x96929,0x620bc15827,0xde0bc1580f,0x25c2b83703e0600bc1300e,0x25c2b83703e0600bc1500e,0x25c2b83703005e0a81300e,0x25c2b83703e0600bc15026,0x25c2b81f03005e0a81300e,0xfe1bc1f82f,0x97919,0x97929,0x9792d,0x620bc16811,0x620bc14811,0x820c417811,0xe20c417811,0x620b414811,0x820c416811,0xe20c416811,0x820c414811,0xe20c414811,0xe210418811,0xe60dc1a833,0x1660ec1b833,0x2642c83903a06c0cc11012,0x2642c83903a0680cc11012,0x720dc1a833,0x99903,0xea0f41a833,0x16a0d419825,0x16a0f41a825,0x2682d03a03c0700d412014,0x2682d03a03c06a0c812014,0x2682d03a03806a0c812014,0x2682d03a03c0700d419014,0x2682d03a03c0700d419024,0x9a919,0x9a929,0x16e0fc1c837,0x7e0dc19817,0xee0dc19827,0xee0dc19817,0x26c2d83b03e06e0c813016,0x26c2d83b03e0700dc13016,0x26c2d83b03e0700dc19016,0x26c2d83b03e0700dc19026,0x26c2d81f03806e0c813016,0xf21dc1c837,0x9b919,0x9b929,0x9b92f,0x820e41b835,0x720dc1a829,0x720dc1a819,0xf20e41b835,0x1720e41b835,0x820e41b829,0x820e41b819,0xf21041c837,0x720dc14819,0xf20e41b829,0x1720e41b829,0xf20e41b819,0x1720e41b819,0x1721e41c837,0x820e41a829,0x820e41a819,0xf21041c835,0x720d414819,0xf20e41a829,0xf20e41a819,0x820e414819,0xf21041c829,0xf21041c819,0x1721e420839,0xf20e414819,0x2e420839,0xf60f41d81b,0x760cc1581b,0xf60ec1981b,0xf60ec1581b,0xfa1041e83b,0xfa0f41d835,0x820f41a82d,0xfa1041e835,0xfa1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0x17a0f41a82d,0xfa0f41a81d,0x17a1f41e835,0xfa0f41681d,0x17a1f41e82d,0x2782f03e04007a0e81a01c,0x2f42083d,0x9e91b,0x820fc1d82f,0x820fc1b82f,0xfe1041f837,0x17e1041f837,0x820fc1781f,0xfe1041f82f,0xfe1041f81f,0x7e0ec1b82f,0xfe0fc1d837,0xfe0fc1d82f,0xfe0fc1b82f,0xfe0fc1b81f,0x17e1fc1f837,0x17e1fc1f82f,0x2fc2083f,0x1041f83d,0x1041f839,0x1041f821,0x2042083f,0x1041e839,0x1041e831,0x1041e821,0x2042083d,0x1041c821,0x20420839,0x20420831,0x20420821,0x2802002083e0780e018020,0xa0929,0x13424845,0xca13424845,0x19424845,0x12422805,0x19426845,0x13422805,0x16424845,0xae13c24847,0xce13c24847,0x9e12423807,0xce15c24847,0xae12423807,0xce12423807,0xae13c23807,0x28c3183305609c11c21006,0x28c3183304e09011c21006,0xa3903,0xd212423845,0xd216424847,0xb212423809,0xd212423809,0x1921a424847,0xd216424845,0xd212422809,0x1921a424845,0xd216428849,0x290320340580a012422008,0x290320340580a012423008,0x2903203405009211822008,0x2903202c05009211822008,0x290320340580a012423044,0x2901a02c05009211822008,0xa4905,0xa4907,0xa4911,0xa4919,0xa491f,0xa4929,0xa492d,0xa492f,0xa4937,0xa4941,0xb613c2684b,0xd613c2684b,0x2943283505a09c12c2100a,0x2943283505a09812c2100a,0xa5903,0xa5915,0xba13425845,0x9a12c2280d,0xda1742684b,0x19a1b42684b,0xda17426845,0x2983303605c0a01342200c,0x2983303605c0a01342500c,0x2983303605009a1282200c,0x2983302e05009a1282200c,0x2983303605c0a013425044,0x2981b02e05009a1282200c,0xa6911,0xa691f,0xa6929,0xa692d,0xa692f,0xa6949,0xbe13c25847,0xde13c25847,0x9e12c2380f,0xde17c2784b,0xbe13c2580f,0xde13c2580f,0xde17c27847,0xbe13c2380f,0xde13c2380f,0x29c3383705e0a013c2300e,0x29c3383705e0a013c2500e,0x29c3383705009e1282300e,0x29c3382f05009e1282300e,0x29c3383705e0a013c25046,0xfe1bc2f84f,0xa7911,0xa792d,0xa792f,0xa7935,0xa7949,0xa213c24811,0xc214427811,0xe214427811,0xa213424811,0xc214426811,0xe214426811,0xc214424811,0xe214424811,0xe218428811,0x16c2b853,0x1cc2b853,0x2a43483905a0ac14c21012,0xa9903,0xa9915,0x1742c853,0x1d42e853,0x17429815,0x1d429845,0x14c22815,0x35429845,0x1d429815,0x35429815,0x1d42c845,0x3543a859,0x1d42e845,0x17422815,0x1d422815,0x5506a0740b816022014,0x5506a0740b814822014,0x5506a0740b014822014,0x5506a0740b816029014,0x5506a05c0b014822014,0x5506a0740b816029044,0x5503a05c0b014822014,0x1842e859,0xaa929,0xaa949,0xaa94d,0xbe15c29847,0xee15c29847,0x1ae1dc2b853,0x1ae15c29817,0xee17c2b847,0xbe15c23817,0x1ae17c2b847,0x1ae15c23817,0x2ac3583b05e0b015c23016,0x2ac3583b0580ae14823016,0x2ac3583b05e0b015c29016,0x2ac3582f0580ae14823016,0x2ac3583b05e0b015c29046,0xf21dc2c857,0xfe1dc2f857,0xab937,0xab949,0xab94f,0x1842c857,0x1642b849,0x1e42c857,0x1642b819,0x3642c857,0xc21642b849,0xf21842c857,0xf21642b849,0xf21642b819,0x1842c849,0x1e430859,0x1842c819,0x36430859,0x1e42c849,0x16424819,0x3642c849,0x1e42c819,0x3643c859,0xf21842c849,0xc216424819,0xf21842c819,0xf617c2d81b,0xf616c2981b,0xf616c2581b,0x1842e85b,0x1742d84d,0x1f42e85b,0xfa1742d84d,0x1842e84d,0x1f43085d,0x1842e81d,0x3743085d,0xfa1842e84d,0x1f42e84d,0x1742681d,0x3742e84d,0x1f42e81d,0x3743e85d,0x1c23743085d,0xfe1842f85b,0xc217c2b84f,0xfe1842f857,0x1be1842f857,0xfe1842f84f,0x1be1842f84f,0xfe1842f81f,0x1be1fc3085f,0xbe16c2b84f,0xfe17c2d857,0xfe17c2b84f,0xfe17c2b81f,0x1be1fc2f857,0x1be1fc2f84f,0x1021fc3085f,0x1c237c3085f,0x1c21842f85d,0x1021842f821,0x1021842e821,0x1c21842e821,0x1c220430821,0x2c0380400610b816028020,0x2c0380400610bc16028020,0x2c0380400610bc17028020,0x2c0380400610bc1702c020,0x2c03803085e0b816028020,0x2c0380400610bc1702c050,0x2c02003085e0b816028020,0xb0905,0xb0907,0xb0911,0xb0919,0xb091f,0xb0929,0xb092d,0xb092f,0xb0935,0xb0937,0xb0941,0xb0949,0xb094d,0xb094f,0xb0955,0xb0957,0x1c619c32863,0x1c61ac32863,0x1c61cc32863,0x1c61cc33863,0x2c41c8350660c818c21022,0xb1903,0xb1915,0xb191b,0xb1933,0xb194b,0xb1953,0xd219431845,0xda19431825,0x2c83903a06c0d019422024,0xb2929,0xb2961,0xee1a433863,0xee1bc33863,0xde19c31847,0xee19c31847,0xe21a433849,0xf21a433849,0xd219c24829,0xe21a432849,0xf21a432849,0xd219424829,0xf21c434849,0xf21c434829,0x1d21e438869,0xe21a424829,0x1d21c434849,0x1d21c434829,0xf21a424829,0x1d21e434849,0x1d21e434829,0x1d21a424829,0x1021e438869,0x1e23a438869,0x1f23a43c869,0xde1b435863,0xf61b435863,0xf61bc35863,0xde1ac3184b,0xde1ac3182b,0xf61ac3184b,0xf61ac3182b,0xd618c2582b,0x2d43a83d06e0d81ac2502a,0xfa1c43686b,0xe21b43584d,0xfa1b43584d,0xfa1b43582d,0xda1ac2682d,0xfa1c436865,0xe21b43284d,0xfa1c43684d,0xfa1c43682d,0x1da1f43886d,0xe21b42682d,0x1da1c43684d,0x1da1c43682d,0xfa1b43284d,0xfa1b43282d,0xda1942682d,0xfa1b42682d,0x1da1f43684d,0x1da1f43682d,0x1da1b42682d,0x2d83b03e06d0d41902602c,0x1021f43886d,0x1e23b43886d,0xb6903,0xfe1c437867,0xe21bc3384f,0xfe1c43784f,0xfe1c43782f,0x1de1fc3886f,0xe21bc2782f,0x1de1c43784f,0x1de1c43782f,0xfe1bc3584f,0xfe1bc3582f,0xde1ac2782f,0xfe1bc3384f,0xfe1bc3382f,0xde19c2782f,0xfe1bc2782f,0x1de1fc3784f,0x1de1fc3782f,0x1de1bc2782f,0x2dc3b83f06f0d41982702e,0x2dc3b83806f0d41982702e,0x2dc3b83f0700de1a83304e,0x1021fc3886f,0x1e23bc3886f,0xb7903,0xb7963,0xe21bc36869,0xe21bc34831,0x1e21c436869,0x1e22043886d,0x1e220438869,0x2e03c0400710d81a028030,0x2e03c0400710dc1a028030,0x2e03c0400710dc1b028030,0x2e03c03886e0d81a028030,0x2e03c0400710dc1b034050,0x2e02003886e0d81a028030,0xb8905,0xb8911,0xb8929,0xb892d,0xb892f,0xb8935,0xb8937,0xb8941,0xb8949,0xb894d,0xb894f,0xb8955,0xb8957,0xb8961,0xb8965,0xf61dc39863,0xee1cc31853,0xf61cc31833,0x1e43a873,0xf21d439835,0x1f43a873,0x1f43c875,0xfa1e43a835,0x1e43a865,0x1e43a835,0x3d43c875,0x1f43a865,0xfa1d432835,0x1f43a835,0x3d43e875,0x3d43a835,0x1021f43c875,0xfe1e43b873,0xf21dc39857,0xf21dc39837,0xfe1e43b867,0xfe1e43b857,0xfe1e43b837,0x1ee1fc3c877,0xf21dc33857,0xf21dc2b837,0x1ee1e43b857,0x1ee1e43b837,0xfe1dc39857,0xfe1dc39837,0xee1cc2b837,0xfe1dc33857,0xfe1dc33837,0xfe1dc2b837,0x1ee1fc3b857,0x1ee1fc3b837,0x1ee1dc2b837,0x1021fc3c877,0xf21dc3a869,0x1f22043c877,0x1f21e43b869,0x1f21e43a869,0x1f22043c869,0x1f21e434839,0x2f03e0400790e81a02c038,0x2f03e0400790ec1a02c038,0x2f03e03c8760e81a02c038,0x2f03e0400790ec1d02c038,0x2f03e0400790ec1d034038,0x2f03e0400790ec1d034058,0x2f02003c8760e81a02c038,0xbc911,0xbc919,0xbc91d,0xbc929,0xbc92d,0xbc92f,0xbc935,0xbc937,0xbc941,0xbc949,0xbc94d,0xbc94f,0xbc955,0xbc957,0xbc961,0xbc971,0xfe1f43d873,0xfe1f43d86b,0xfe1f43d85b,0xfe1f43d83b,0x1f61fc3e87b,0x1f61f43d873,0x1f61f43d86b,0xfe1ec3585b,0x1f61fc3d86b,0x2f43e83e07b0e41a82d03a,0x1021fc3e87b,0xbd963,0x1fa1f43d86d,0x2f83f04007d0e81b02e03c,0x2f83f04007d0f41b02e03c,0x2f83f04007d0f41d02e03c,0x2f83f04007d0f41d03603c,0x2f83f04007d0f41d03605c,0xbe929,0xbe92d,0xbe92f,0xbe935,0xbe941,0xbe949,0xbe94d,0xbe94f,0xbe955,0xbe957,0xbe961,0xbe96b,0xbe971,0xbe979,0xfe1ec3b86f,0xfe1ec3b83f,0xfe1ec3785f,0x1fe1fc3d86f,0xfe1ec2f83f,0x1fe1fc3785f,0x2fc3f83f87a0ec1b82f03e,0x2fc3f84007f0ec1b82f03e,0x2fc3f84007f0f41b82f03e,0x2fc3f84007f0f41d82f03e,0x2fc3f84007f0f41d83703e,0x2fc3f84007f0f41d83705e,0xbf91f,0xbf929,0xbf92f,0xbf937,0xbf941,0xbf949,0xbf94d,0xbf94f,0xbf955,0xbf961,0xbf971,0xbf979,0xbf97d,0x1021fc3e879,0x1021fc3e871,0x1021fc3e861,0x1021fc3e841,0x1021fc3c871,0x1021fc3c861,0x1021fc3c841,0x2022043f879,0x1021fc38861,0x1021fc38841,0x2022043f871,0x1021fc30841,0x2022043f861,0x1021f43c871,0x1021f43c861,0x1021f43c841,0x1021f438861,0x1021f438841,0x1021f430841,0x1021e438861,0x1021e438841,0x2022043c871,0x1021e430841,0x2022043c861,0x1021c430841,0x21441803,0x21c41803,0x14a23442883,0x14a25442883,0x12e23c43883,0x14e25c43883,0x2a448889,0x32448889,0x1922a448889,0x15a2744888d,0x19a2744888d,0x19a2b44888d,0x3305609c11a2284200c,0x15e27c4888f,0x19e27c4888f,0x19e2bc4888f,0x3385709e11e2284300e,0x12223c46811,0x12223c44811,0x16224447811,0x1a224447811,0x12223444811,0x14224446811,0x16224446811,0x1a224446811,0x14224444811,0x16224444811,0x1a224444811,0x1a228448811,0x1a22c448811,0x340580a012223846088,0x13625449883,0x13625c49883,0x2d44e895,0x3544e895,0x2744a815,0x3545a895,0x2d44a815,0x3505a09c12a24842014,0x3646a895,0x2dc4f897,0x35c4f897,0x35c5b897,0x2dc4b817,0x35c4b817,0x1ae2dc4f897,0x1ae2dc4b817,0x3585b09e12e24843016,0x2e45b897,0x3646b897,0x25c4a819,0x25c44819,0x3645c897,0x2e44b819,0x3644b819,0x3644a819,0x3645c889,0x2e444819,0x36444819,0x3645c819,0x6c0b814025044018,0x6c0b814025844018,0x6c0b81402584a018,0x6c0a012c25044018,0x5c0a012c25044018,0x6c0b81402584a088,0x13e2744d81b,0x1762744d81b,0x1b62744d81b,0x17627c4d81b,0x1b627c4d81b,0x3685d09e13826c4908a,0x13a26c4a88d,0x17a2744d895,0x1ba2744d895,0x17a2744d88d,0x1ba2744d88d,0x1ba2f44e89b,0x3705e0a013a2504601c,0x13e26c4b88f,0x17e27c4d897,0x1be27c4d897,0x17e27c4d88f,0x1be27c4d88f,0x1be2fc4f89b,0x3785f0a013e2584701e,0x2844f891,0x1c22844f891,0x2844e891,0x1c22844e891,0x50891,0x38450891,0x38450891,0x1c629451883,0x16a2b4548a5,0x15a2a452825,0x16a2a452825,0x16a2b452825,0x3905a0ac14a28842024,0x3905a0a814a28842024,0x17a2d4568a5,0x16e2bc548a7,0x15e2a453827,0x16e2a453827,0x16e2bc53827,0x3985b0ae14e28843026,0x3985b0a814e28843026,0x398570a814e28843026,0x15229c52889,0x1d22a4538a5,0x1d22a452829,0x1d22a444829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a0580a914c29044028,0x2e0580a914c29044028,0x3a05c0b015229852088,0x1f23a45c8a9,0x1762bc568ab,0x15e2b45582b,0x3a85d0ae1562884502a,0x3a85d0ac1562884502a,0x3a85d0ae1582ac5108a,0x17a2b4558a5,0x1da2f4568ab,0x17a2b45288d,0x1da2f4568a5,0x17a2b45282d,0x1da2b45288d,0x3b05e0b015a2904602c,0x3b05e0ad1542904602c,0x3b05e0b015a2a84602c,0x3b0580ad1542904602c,0x3b05e0b015a2a85202c,0x2f0580ad1542904602c,0x1fa3b45e8ad,0x17e2bc558a7,0x1de2fc578ab,0x1de2bc5588f,0x17e2bc5388f,0x1de2fc578a7,0x17e2bc5382f,0x1de2bc5388f,0x1de2fc5788f,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x3b85f0b015e2a85302e,0x2f8580af1542984702e,0x2c457891,0x1e22c457891,0x1622b454891,0x2c456891,0x1e22c456891,0x2c454891,0x1e22c454891,0x3c458891,0x3c85d0b616628849032,0x3c85d0b416628849032,0x17a2d4598a5,0x17a2d459895,0x1ea2f45a8b3,0x16a2cc52895,0x17a2d452895,0x1ea2f45a8a5,0x1ea2f45a895,0x1ea2d452895,0x1ea2d452835,0x3d05e0b816a2904a034,0x3d05e0b816a2c84a034,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x2f45c8b5,0x17e2dc598a7,0x17e2dc59897,0x1ee2fc5b8b3,0x16e2cc53897,0x17e2dc53897,0x1ee2fc5b8a7,0x17e2dc53837,0x1ee2fc5b897,0x17e2dc4b837,0x1ee2fc5b837,0x1ee2dc53897,0x16e29c4b837,0x3d85f0b816e2984b036,0x3d85c0b71642984b036,0x3d85f0b816e2c84b036,0x3d85f0b816e2c853036,0x2f85c0b71642984b036,0x2fc5c8b7,0x2e45b8b5,0x2e45b8a9,0x5c8b7,0x3e45c8b7,0x2e45b839,0x2e45b8a9,0x1f22e45b8a9,0x2e45b839,0x2e45a8a9,0x5c8b5,0x3e45c8b5,0x2e45a839,0x2e45a8a9,0x1f22e45a8a9,0x5c8a9,0x3e45c8a9,0x7c8b9,0x5c839,0x17e2f45d89b,0x17a2ec5989b,0x17a2ec5589b,0x1f62f45d89b,0x17e2ec5589b,0x1f62fc5d89b,0x1f62ec5589b,0x2f45d8b5,0x2f45d8ad,0x3f45e8bb,0x2f45a8ad,0x2f45a89d,0x3f45e8b5,0x2f45a83d,0x2f45689d,0x3f45e8ad,0x2f45683d,0x3f45e89d,0x2f44e83d,0x3f45e83d,0x1fa2f45a8ad,0x4047e8bd,0x2fc5d8b7,0x2fc5d8af,0x3fc5f8bb,0x2fc5b8af,0x2fc5b89f,0x3fc5f8b7,0x2fc5b83f,0x2fc5789f,0x3fc5f8af,0x2fc5783f,0x3fc5f89f,0x3fc5f83f,0x1fe2fc5b8af,0x3f85f8ba16c2b84f03e,0x4047f8bf,0x4045f8bd,0x2fc5e841,0x2fc58841,0x2fc50841,0x4045f841,0x4045e8b9,0x2f45c841,0x2f458841,0x4045e841,0x2e458841,0x40458841,0x800bc1702c050040,0x800be1702c050040,0x800be1782c050040,0x800be1782e050040,0x800be1782e058040,0x5f0bc1702c050040,0x800be1782e0580a0,0x38c62883,0x38c63883,0x38c65883,0x38c69883,0x38c41843,0x1ae33c648c7,0x1d2364688c9,0x1b234464849,0x1d234464849,0x1d236464849,0x1b232444849,0x1d232444849,0x3a06c0c918c31044048,0x3a0680c918c31044048,0x360680c918c31044048,0x3a06c0d019231862048,0x3a06c0d019231862088,0x1f23a46c8c9,0x1b633c668cb,0x1da3746688d,0x1da3746684d,0x3b06e0d019a3104604c,0x3b06e0cd1943104604c,0x3b0680cd1943104604c,0x370680cd1943104604c,0x3b06e0d019a3286204c,0x3b06e0d019a3286208c,0x1fa3b46e8cd,0x1de37c6788f,0x3b86f0cf1943184704e,0x3b86f0d019e3184704e,0x3b8680cf1943184704e,0x378680cf1943184704e,0x3b86f0d019e3286304e,0x1fe3bc6f8cf,0x1a233c66891,0x1a233c64891,0x1c234467891,0x1e234467891,0x1a233464891,0x1c234466891,0x1e234466891,0x1c234464891,0x1e234464891,0x1e238468891,0x1b635c6a8d3,0x3746c8d5,0x3d46c8d5,0x3646a895,0x3d46e8d5,0x3746a895,0x3d46a895,0x1be3646b857,0x1ee3646b857,0x1ee37c6b897,0x1be35c4b857,0x1ee35c4b857,0x3d86f0d71a43184b056,0x3d86c0d71a43184b056,0x3786c0d71a43184b056,0x3d86f0d81ae34863056,0x1f23dc6c8d7,0x1fe3dc6f8d7,0x1c23646b8d5,0x3646b8d5,0x1c23646b8c9,0x1f23846c8d7,0x3846c8d7,0x1f23646b8c9,0x3646b8c9,0x3e46c8d7,0x1f23846c8d5,0x3846c8d5,0x1f23646a8c9,0x3646a8c9,0x3e46c8d5,0x1f23846c8c9,0x3846c8c9,0x1c236464859,0x3e4708d9,0x1f23846c859,0x3846c859,0x3e46c8c9,0x1f236464859,0x36464859,0x3e46c859,0x3e0700d91ac35064058,0x1be3746d89b,0x1f63746d89b,0x1be36c6589b,0x1f637c6d89b,0x3e86f0dc1b63486505a,0x1c23746d8d5,0x1c23746d8cd,0x1fa3846e8db,0x1ba36c6a8cd,0x1fa3746d8d5,0x1fa3746d8cd,0x1c23746a8cd,0x1fa3846e8d5,0x1c23746a89d,0x1fa3846e8cd,0x1c23746689d,0x1c23746685d,0x1fa3846e89d,0x1fa3846e85d,0x1fa3746a8cd,0x1fa3746689d,0x3f0700dd1a83304e05c,0x3f06e8da1a83304e05c,0x3f0700dd1b43504e05c,0x3806e8da1a83304e05c,0x3f0700dd1b43506605c,0x1c237c6d8d7,0x1c237c6d8cf,0x1fe3846f8db,0x1c237c6b8cf,0x1fe3846f8d7,0x1c237c6b89f,0x1c237c6b85f,0x1fe3846f8cf,0x1c237c6789f,0x1c237c6785f,0x1fe3846f89f,0x1fe3846f85f,0x1be36c6b8cf,0x1fe37c6d8d7,0x1fe37c6d8cf,0x1fe37c6b8cf,0x1fe37c6b89f,0x1fe37c6b85f,0x1fe37c6789f,0x1fe37c6785f,0x3f86f8da1ac3384f05e,0x3f8700df1b43384f05e,0x3f8700df1b43584f05e,0x3806f8da1ac3384f05e,0x3f8700df1b43586705e,0x1c237c6e8d9,0x2023846f8dd,0x1c237c6e861,0x1c237c6c8d1,0x1c237c6c861,0x2023846f8d1,0x1c237c68861,0x2023846f861,0x1c23746c8d1,0x1c23746c861,0x1c237468861,0x2023846c861,0x400708dc1b034050060,0x400708de1b034050060,0x400708de1b834050060,0x400708de1b836050060,0x400708de1b836068060,0x400708de1b8360680a0,0x39471863,0x39c71863,0x3ac71863,0x3cc71863,0x1ea394718a5,0x1de39c718a7,0x1ee39c718a7,0x1f23c4748c9,0x1f23c4748a9,0x1f23c474869,0x1e23a4648a9,0x1e23a464869,0x1e23a454869,0x1f23a4648a9,0x1f23a464869,0x1f23a454869,0x3e0748e61c832054068,0x3c0748e61c832054068,0x3e0780e91cc39054068,0x3e0780e91cc39064068,0x2023e4788e9,0x1da3ac718ab,0x1fa3c4768cd,0x1fa3c4768ad,0x1fa3c47686d,0x1e23b4668ad,0x1e23b46686d,0x1e23b45686d,0x1fa3b4668ad,0x1fa3b46686d,0x1fa3b45686d,0x1da3345686d,0x3f0768ea1c83305606c,0x3c0768ea1c83305606c,0x3f0780ed1d43905606c,0x3f0780ed1d43906606c,0x2023f4788ed,0x1fe3c4778cf,0x1fe3c4778af,0x1fe3c47786f,0x1e23bc678af,0x1e23bc5786f,0x1fe3bc678af,0x1fe3bc6786f,0x1fe3bc5786f,0x1de33c5786f,0x3f8778ea1cc3385706e,0x3f8780ef1d43985706e,0x3f8780ef1d43986706e,0x2023fc788ef,0x1e23bc768e9,0x2023c4778e9,0x2023c477871,0x1e23bc68871,0x1e23b4748d1,0x1e23b474871,0x2023c474871,0x1e23a468871,0x2023c468871,0x400788ec1d034058070,0x400788ee1d034058070,0x400788ee1d834058070,0x3c4770ec1d034058070,0x400788ee1d83a058070,0x400788ee1d83a068070,0x400788ee1d83a0680b0,0x1fa3e47a8d5,0x1fa3e47a8b5,0x1fa3e47a875,0x1f23d46a8b5,0x1f23d45a875,0x3f07a8f21c83505a074,0x3e07a8f21c83505a074,0x3f07c0f51e43906a074,0x1fe3e47b8f3,0x1fe3e47b8d7,0x1fe3e47b8b7,0x1fe3e47b877,0x1f23dc6b8b7,0x1f23dc6b877,0x1f23dc5b877,0x1fe3dc6b8b7,0x1fe3dc6b877,0x1ee35c5b877,0x3f87b8f21cc3585b076,0x3e07b8f21cc3585b076,0x3f87c0f71e43985b076,0x3f87c0f71e43986b076,0x1f23dc7a8e9,0x2023e47b8e9,0x2023e47b8d9,0x1f23dc748d9,0x1f23dc748b9,0x1f23dc74879,0x1f23dc6c879,0x1f23d4748d9,0x1f23d474879,0x1f23d46c879,0x2023e4748d9,0x2023e474879,0x2023e46c879,0x1f23a46c8b9,0x1f23a46c879,0x1f23a45c879,0x1f23645c879,0x4007c8f41d03605c078,0x4007c8f61d03605c078,0x3e47b0f41d03605c078,0x4007c8f61e83605c078,0x4007c8f61e83a05c078,0x4007c8f61e83a06c0b8,0x1fe3f47d8db,0x1fe3f47d8bb,0x1fa3ec6d87b,0x1fe3ec6d87b,0x3f87d8f21d43685d07a,0x3f07d8f21d43685d07a,0x3f87e0fb1e43a85d07a,0x1fa3ec7a8bd,0x1fa3ec768bd,0x1fa3ec6e8bd,0x1fa3d4768dd,0x1fa3d4768bd,0x1fa3d46e8bd,0x1fa3d46e87d,0x1fa3d45e87d,0x1fa3b46e8bd,0x1fa3b45e87d,0x1fa3745e87d,0x4007e8f41d83705e07c,0x4007e8fa1d83705e07c,0x4007e8fa1e83705e07c,0x4007e8fa1e83b05e07c,0x4007e8fa1e83b06e07c,0x2023fc7b87f,0x1fe3ec7b8bf,0x1fe3ec6f8bf,0x1fe3dc778df,0x1fe3dc778bf,0x1fe3dc7787f,0x1fe3dc6f8bf,0x1fe3dc6f87f,0x1fe3dc5f87f,0x1fe3bc6f8bf,0x1fe3bc6f87f,0x1fe37c5f87f,0x4007f8f61dc3785f07e,0x4007f8fa1dc3785f07e,0x4007f8fa1ec3785f07e,0x4007f8fa1ec3b85f07e,0x2023fc7e8f1,0x2023fc7e8e1,0x4047f8fd,0x2023fc7c8f1,0x2023fc7c8e1,0x4047f8f9,0x2023fc788e1,0x4047f8f1,0x4047f8e1,0x4047f881,0x2023f47c8f1,0x2023f47c8e1,0x4047e8f9,0x2023f4788e1,0x4047e8f1,0x2023f478881,0x4047e8e1,0x2023e4788e1,0x4047c8f1,0x4047c8e1,0x4047c881,0x404788e1,0x40478881,0x40470881,0x4047f0fc1f03c070080,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0xca894,0xcb816,0xcc818,0xd28a4,0xd38a6,0xd48a8,0xd58aa,0xd68ac,0xd78ae,0xd98b2,0xda8b4,0xdb836,0xdc8b8,0xde83c,0xdf83e,0xe0840,0xe28c4,0xe38c6,0xe48c8,0xe58ca,0xe68cc,0xe98d2,0xea8d4,0xeb8d6,0xec858,0xee85c,0xef85e,0xf08e0,0xf4868,0xf48e8,0xf686c,0xf68ec,0xf786e,0xf8870,0xfa874,0xfb8f6,0xfc878,0xfd8fa,0xfe87c,0xff8fe,0x100900,0x6b8a912a15c14815,0xc912a12420815,0xd712a15c20815,0xe112a18420815,0x708c912a18424815,0x708d712a1842b815,0xe112e18420817,0x14a10412819,0x14e10413819,0xb71520dc14819,0x15210414819,0xc915212414819,0x1aa2a414819,0xd715215c14819,0xf11521c414819,0xf51521d414819,0xf71521dc14819,0xf91521e414819,0xff1521fc14819,0x15610415819,0xc915612415819,0x15a10416819,0xb515e0d417819,0x15e10417819,0xf115e1c417819,0xf915e1e417819,0xff15e1fc17819,0x10115e20417819,0x16610419819,0x16a1041a819,0x16e1041b819,0xe116e1841b819,0xef16e1bc1b819,0xe117a1841e819,0xf917a1e41e819,0xf117e1c41f819,0x19212420819,0x19a13420819,0x19e13c20819,0x35420819,0x1ae15c20819,0x1ba17420819,0x1be17c20819,0x1c218420819,0x1da1b420819,0x1de1bc20819,0x1e21c420819,0x1ea1d420819,0x1ee1dc20819,0x1f21e420819,0x1f61ec20819,0x1fa1f420819,0x1fe1fc20819,0xcd19213424819,0x1aa32424819,0xe119218424819,0xf11921c424819,0xf91921e424819,0xff1921fc24819,0x1aa33426819,0xfd19a1f426819,0xd719e15c27819,0x1ae3542b819,0x1c235430819,0x1e235438819,0x1fe3543f819,0xe11ae1842b819,0xf11ae1c42b819,0xf11be1c42f819,0xf91be1e42f819,0xe91c21a430819,0xf11c21c430819,0xf51c21d430819,0xf71c21dc30819,0xf91c21e430819,0xff1c21fc30819,0xf91da1e436819,0xf51e21d438819,0xf91e21e438819,0xff1e21fc38819,0xff1f21fc3c819,0x1aa29420825,0xf114a1c420825,0xf714a1dc20825,0xc915212420829,0xcd15213420829,0x1aa2a420829,0xd715215c20829,0xe115218420829,0xf11521c420829,0xf51521d420829,0xf71521dc20829,0xf91521e420829,0x6b8c915215c24829,0xd71aa2a42b829,0xe11aa2a430829,0xf91aa2a43c829,0x708d71521842b829,0x7c8d71521e42b829,0xcd1561342082b,0x668c916613424833,0xc916e12420837,0xf116e1c420837,0xe117a1842083d,0xf917a1e42083d,0x7c8e117a1e43083d,0xcd19213424841,0x1aa32424841,0xdd19217424841,0xe119218424841,0xf11921c424841,0xf91921e424841,0xfd1921f424841,0xe119a18426841,0xf119a1c426841,0xf919a1e426841,0xff19e1fc27841,0x1c235430841,0x1d235434841,0x1e235438841,0x1f23543c841,0x1fa3543e841,0xe11ae1842b841,0xf91ae1e42b841,0xf11ba1c42e841,0xf91ba1e42e841,0xe11be1842f841,0xf11be1c42f841,0xf91be1e42f841,0xe91c21a430841,0xed1c21b430841,0xef1c21bc30841,0xf11c21c430841,0xf71c21dc30841,0xf91c21e430841,0xfd1c21f430841,0xf91da1e436841,0xf91de1e437841,0xf51e21d438841,0xf71e21dc38841,0xf91e21e438841,0xfb1e21ec38841,0xfd1e21f438841,0xff1e21fc38841,0xfb1f21ec3c841,0xfd1f21f43c841,0xff1f21fc3c841,0xd519a32426849,0x6f8cd19217c26849,0x708cd19218426849,0x7b8cd1921dc26849,0x7c8cd1921e426849,0xe11aa32430849,0xf11aa32438849,0xf91aa3243c849,0x7c8d71921e42b849,0x788e11921c430849,0x7b8e11921dc30849,0x7f8e11921fc30849,0x7c8f11921e438849,0x788e119a1c43084d,0x7e8f119a1f43884d,0xe11ae35430857,0xf91ae3543c857,0xf11c235438861,0xf91c23543c861,0xf91e23543c871,0x7c8ed1c21e436861,0x7c8ef1c21e437861,0x7b8f11c21dc38861,0x7c8f11c21e438861,0x7f8f11c21fc38861,0xb,0x8b,0x13,0x93,0x23,0xa3,0x54028,0x1902a024028,0x1f02a03c028,0x1682b01a02c,0x5602c,0x1982b02602c,0x1e02b03802c,0x1682b81a02e,0x5702e,0x5a034,0x1902d024034,0x19c2d027034,0x1c02d030034,0x1e02d038034,0x5b036,0x64048,0x6604c,0x6704e,0x6b056,0x70060,0x78070,0x7c078,0x7e07c,0x7f07e,0x1f03203c048,0x19c3302704c,0x1e03303804c,0x1ac3382b04e,0x1c03383004e,0x1e038038060,0x82044008,0x155209,0x8304600c,0x15f2ab,0xb0155a0d,0x8384700e,0x1692bf,0x16a2c1,0xb515fa0f,0x8504a014,0x1732d3,0x1742d5,0xba169a15,0x8584b016,0x17d2e7,0x17e2e9,0xbf974a17,0x1872fb,0x1882fd,0x1892ff,0x88050020,0x192311,0xc9187a21,0xc9988a21,0xca189a21,0x19c325,0x19d327,0x19e329,0x89853026,0x1a6339,0x1a733b,0x1a833d,0xd419da27,0x1b034d,0x1b134f,0x1b2351,0x8c058030,0x1bb363,0xdd9b0a31,0xde1b1a31,0xde9b2a31,0x8c859032,0x1c5377,0x1c6379,0xe31bba33,0x1c737b,0x8e05c038,0x1d038d,0xe81c5a39,0x1d138f,0xe89c6a39,0xe91c7a39,0x1da3a1,0x1db3a3,0x1dc3a5,0x8f85f03e,0x1e43b5,0x1e53b7,0x1e63b9,0xf31dba3f,0x91062044,0xf79e4a45,0x1f03cd,0xf81e5a45,0xf89e6a45,0x91863046,0x1f93df,0x1fa3e1,0xfd1efa47,0x1fb3e3,0xfd9f0a47,0xfe1f1a47,0x9286504a,0x1021f9a4b,0x2053f7,0x1029faa4b,0x2063f9,0x1031fba4b,0x94068050,0x20f40b,0x107a04a51,0x108205a51,0x108a06a51,0x94869052,0x21941f,0x21a421,0x10d20fa53,0x21b423,0x10da10a53,0x223433,0x224435,0x225437,0x9706e05c,0x22e449,0x117223a5d,0x22f44b,0x117a24a5d,0x23845d,0x23945f,0x242471,0x243473,0x24c485,0x24d487,0x256499,0x25749b,0x9b87706e,0x2604ad,0x2614af,0x130a56a6f,0x9d07a074,0x26b4c3,0x135a60a75,0x136261a75,0x9d87b076,0x2754d7,0x2764d9,0x13b26ba77,0x27f4eb,0x2804ed,0xa0080080,0x28a501,0x14527fa81,0x515,0x81042004,0x295205,0x81843006,0x29f52b,0x29f207,0x150295a07,0x8284500a,0x15529fa0b,0x155aa0a0b,0x2b4555,0x2b5557,0x84849012,0x15fab4a13,0x1602b5a13,0x2c957f,0x2ca581,0x8704e01c,0x2d3593,0x2d4595,0x16a2c9a1d,0x16aacaa1d,0x8784f01e,0x2dd5a7,0x2de5a9,0x16f2d3a1f,0x2df5ab,0x16fad4a1f,0x1702d5a1f,0x88851022,0x1742dda23,0x174adea23,0x1752dfa23,0x175ae0a23,0x2f25d1,0x2f35d3,0x2f45d5,0x2f55d7,0x2fc5e5,0x2fd5e7,0x2fe5e9,0x2ff5eb,0x3065f9,0x3075fb,0x3085fd,0x3095ff,0x31060d,0x31160f,0x312611,0x313613,0x31a621,0x31b623,0x31c625,0x31d627,0x8e85d03a,0x325637,0x192b1aa3b,0x326639,0x19331ba3b,0x32763b,0x193b1ca3b,0x32f64b,0x33064d,0x33164f,0x33965f,0x33a661,0x33b663,0x343673,0x344675,0x345677,0x34d687,0x34e689,0x34f68b,0x35769b,0x35869d,0x35969f,0x3616af,0x3626b1,0x3636b3,0x36b6c3,0x36c6c5,0x36d6c7,0x9686d05a,0x3766d9,0x1bb36ba5b,0x3776db,0x1bbb6ca5b,0x3806ed,0x3816ef,0x99072064,0x38b703,0x1c5b80a65,0x1c6381a65,0x99873066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x9a87506a,0x3a172f,0x1d0b96a6b,0x1d1397a6b,0x3ab743,0x3ac745,0x9c879072,0x3b6759,0x1db3aba73,0x3c076d,0x3ca781,0x3d4795,0x7a9]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x3b5627483c89d6f1b245548eb69da7262c4e94ed18faa3aea427c62b132a213a767c4c50bbe17022ecc2cb0bb21702766caa70c16274a765c06500c20f24764c56f0a8d1b8e08686e29d8f15c42a34ec589d21312761c6d10da61bf2760c35d0bde0f2a75fc7f30e6d1b8e3718c829d7b1d1c55288169d771b2455488169d73278c5174eb791ee254275ac7cf102d3ace3a289750df13ac63378097192d3abe3e788229d5b1fb440c4eab8eb6205a754c7451d4f25b437c479d8d8e230c3ce4ea58d8e22fc3484ea387420b2a750c74512e21be274fca8b12a93a7627483ca9d371efc3e08c9d192231cc4648977107919b63368c8e9d331b946474e978cbe1e943474e958d6219d2749c7cb102d26fe4ec89bf13a526964ea89a513b13a460718029022d3a3e20083fe9d1b1e5c33586909d17241c34f4e8981b604ca33bc6950cee1a3a743c0fb02313a1654a8e83921e254a740caa311d6254273fc66b0f3939f6555896d13a91eae32f87ab0d1d1e76310879d0d2139ee23384cc91cb244434f487f90fe239451d88da9cf3245454a89529cdf39bc1ff4d958c42365273bc48b05ca131273ac6c712a120be41788409cd70f3c6d1c5dd0b81368607d80db023d1c7e38f87250e45365e438897e92c3258473a496392c639aa6c7cda31b4125764ae8d9692bf257c6c74e7392da25bc08c4e6f8802004a6cfc3a30a2e17026cdc1c509f615126cac7af0dfd0de606a83790795261e311884092d3326c3e187bf098a131c215846508ce11a46488967992631ec43589658c56214a4b1ce6f1ce6258673b8e791cfa39ea4afcd9512bb366c6d18d9e8017261c00548d992d2002a46bc967001523564b2800a8013002c4b1800891a7002c4b0800890fb002c4af800890f7002c4ae8008800f2364003487991ae001a43bc8d5000d21d64698006801f21f4007487390f6003a438c879001d21be43b800e90db21d4007486b90e6003a416c871001d20ae437800e905321b4007482790d6003a001c00b105a000a412c00b1056000a3e1c00b1052000a3e0c00b104e000a3dfc00b104a000a3dec7c3000d1eee3e080068f731efc00347b78f7a001a3a6c7bb000d1d2e3dc80068e931edc00347478e9a003a3a2c74b001d1d0e3a4800e8e831d1c007473f8e8a003a368c743001d1b3e3a0800e8d9b1cfc00746cb80061b4400546c98d9e003a363c6cd001d1b16365800e8d871b2400746bf8d8e003a35ec6c5001d1aee361800e8d731afc00346b78d7a001a35ac6bb000d1ac635c80068d5f1adc00346ad8d6a001a355c6b1000d1aa635780068d4f1ab400346a58d56001a351c6a9000d1a8635380068d3f1a940034005800e1a8c002469d800e1a84002469b800e1a7c0024657800e1a740024655800e1a6c0024653800e195c0014651800e1954001464f8ca6003a006c00f0ca20032326c00f0c9e0032325c00f0c9a0032324c00f0c960032323c00f0c920032322c00f0c8e0032321c00f0c8a0032320c00f0c86003231fc00f0c82003231ec00f0c7e003231dc00f0c7a003231cc00f0c76003231ac00f0c720032319c635001d18c6319800e8c5b18c4007462b8c5a003a314c62b001d189e314800e8c4b189c00746238c4a003a310c623001d187e31080028c3b187c001461b8c3a000a30cc61b0005000600186190001185e0018617000113c6278800889df13bc00444ed89da0022229c453001111462288008889f113c004444d889a0022225c44b001111262248008888f111c0044445888a002220ec41d0011106e20d8008883310640044417882e0022207c40f00111036206800887ff0ffc00443fd80120ff400543fb80120fec00543f980120fe400543f780120fdc005437f86fe00121bec37d00090dee1bd800485e30bc400642ef85de0032176c2ed00190bae175800c85d30ba400642e785ce0032172c2e500190b8e171800c85c30b8400641db83b600120ecc1d90009075e0eb800483ab0754002416582ca00320b1c163001905860b0800c82bf057c006415d82ba00320adc15b001905660ac800c82af055c006415582aa00320a9c1530019036600080d90011035e06b800c81ab035400640d381a60032068c0d10019033e067800c819b033400640cb8196003205fc005017e001a05ec005017a001a05dc0050176001a05cc0050172001a05bc0b7000902d600280b5000d02ce00280b3000d02c600280b1000d01d60028075000101ce0068073001d01c60068071001d01be006806f001d01b6036800c80d70034035800e80d30034034800e80cf0034033800e80cb0034032800e80c70034031800e80c30034030800e80bf003402f800e80bb003402e800e80b7003402d800e80b3003402c800e80af003402b800e80ab003402a800e80a70034029800e80a30034028800e809f0034027800e809b0034026800e8097012c006404980920032023c04700190116022800c8087010c0064041801a0104007403f807e003201ec03d001900ee01d800c807300e40064037806e003201ac001006a0012019c00d0066003a018c031001900be017800c805b00b4006402b80560032014c0290019009e013800c804b009400640218042000200fc01f0001006e00d8000803300640004017802e000200ac001002a000a009c0130001004600080110005) (ReplayFast.packedGroup 6 0x219a817cc6d18d23d4a816c74718da31a44d487f3150e28f435d869f0fb2206a40fcc6d18d2207c40b86bf1de10436641800110fa31c408686e8a05705646414cd582b23352814cc9b13aa276c4378c93054211e44c68c9ea04f324c43787c30f7e11744c8896518f540960938142a0471b4c63d500b993e326c469887b13b62754801886f13392a26437898f13b129ce544900a90cf219c31e885e94d329a453989d4a0431f0c3e08c95124a407280fcc95203b269c4168866a0371f0c3e08c95105a401a80bc7c10f7e405a80ccc9d085e326c4b9c97312ea10ea80bc07305da40564208c90a02721dc4908a8290ff02fc490887ea0231e8c3e58822a01f2a5c806c7f31045402e4c589daa0131f043df883d1921401e31988629fbb20943e08fdca00b192c4e95003932211e4649474998da31a43a48fe6a0031f0c3df846508ce11a46498c7b104e25927ffc20103c63eaa7fec7430e7e31cc63d80db1f0d0be617c80129ff7219464a4ff98df231ca7fbc82d13a5210e641848d0b810fe641287c107f120f641e864b10853fd664887c10f7e003432488409fe70eb44948ca09fe30f2c1ea83911fdf1f0c3df8c9310da21527f6c85519253fae23384c29fd31bdc6394fe78d721a7a7f2c64310a53f8e1d483a111393f8631f88549fbf1f043df807305da3f7c4218c909fbf0bc41768c9b12d632427eec339125222727edc3a107a13f666398e8782aa3a1a7ebc8eb11d2327c7eac4651925022e04580129fa731b463486cf8fca1fc434f44a58946129464186cf13a93f4655988189f9f18944204fcd9f56174c2e0495992b219344ab4fcb8ae2132a7e4ce7719353f1e31086f69cdb20943e085190a3e148c7368ca09f8b1b24559800f12a53f0e41287c113e639b6487889c87f705947d443f98d5e1ae444d43f787ee0fe41fd8e5d1cca39c47308e6912c32584736435f8a2e0d7c2a34fc18c52209c3274f3f85ce3cfa7dfc027049209b27dec7b11c272a4c40c4e079c1e384c7034fbb8a4a0bd41a24fb9874617d41e54fb7885610bc41f4c7f8c0231fa555c96d1556274a35ec6bd123625527dac48d0bce131a7d9c7ad13c628da7d8c1c51f5f13fc2a24fad8bee1312222c4c3088a13127d5c1650bee08ca7d4c4c3096213227d0caa11f41002e38c87230016268a7d3c4e109be0a8402c826a9f4b0bbc2328237072616342d085af04d6018c2614fa380de08c47d0c7d5102d3e7e31387d30d65030605b80c100253e762b985750aee15e4202c3ff080a02da7cdc00f1566275254ac00f152a275200fc01f1cdd3e660f180d70b1a16ac1e44f979512262c4eb4f9592da2a3c4ea4f93916a23a44a84f918f8a1f3434f4f8f8e7e2aa47c6c7d5104529f653e89af0b813a160078e849f17147c28b8c8f0fda3282651c00d0c92328a077c6d501de31ea7c4c6450c7e328e3df87c1107d31de320863f0d2d31d63658c7b190a03bc36d443b887631d421c8c76887710ec21e8ca28d771aec35f869e9f0f058c21881169f0b09141654f83850209b276fccd509223b7a7c0c38b0b1a13e44f48a349eff24b448a83ca9efb16c42c64f7b89f215127bcc9f31402151a7bbc25304af095c0094f758aca09aa7b9c05302813dc646f88f11de13a0e4538e829edf08dc26484df04d53db62a28f6b8ae2130a7b4c04b02813d9e08c8f658ab215127b1c3631e7d3d8613582b705413b9626b84c899ab012c7724ccf99aa333a7afc7cf19093d7627f85590a913d6e48a89529eb3134c08c4f5785e20e8424883cb09d2131a7aac07b1ea13d4e3e487d90d3d3d4606a802d012606c4055411d81b6068c08e4f4f89aa134c08d805902653a3e00981291d1d3d361c584f90b193d2e1ba85469e93147c1ae85469e8f1d1c54b88189e8b184406b8161039608ca7a1c47703ca16327a0c24504d93cfe11b826a9e7b17bc1d383d4879f0f3c03483d29e7707941194f39947a1a7a79bc6c50f6620620c0c18903013cd640c8749102d3cbe4588f2e9e670f441ed83ed07e201b4138829905a13cc605f88da9e5f27cc5184f2d94e2208a795c9ab1e53053c0a04f2781a20334792cdc51b9e37646e54f2392d628c2091c12300d93c863f187eb0d3d3c7e06d8f1982f2061408b4183830605e2770c06500c60144770499994ca298c42d899e91432264450889a88fb265c4cc847c82e706841e48efd07d20fac0ca81730465329e283838b1df931fe1c58f1918fb13e41c58316933f267c23ec47d08de11b463e447d98fe11f46534f1d835e147c2a34eef902e20643e48eee9e370e9c1e64f1987e60f2278bc62b132a1c6278ac4d502653c4e18b856b0a9d3c4624684c49e1f19443314f0d89d2130a159c13305660a82785c56f07a9102e20583fe9e1311ac0994f0789161702782c3a107953bee3688efa9e07242c34f4f0192121a7a77fc00f1d013bf61e483f3062d2a764b58a9d13a53bee315864e880f101c1ff4ef98f9e08644114ef7891a050277ac7cf1de7208c778c7e71ddf1fdc34f4eed91c23bae48589549dd31f3c5548822995b1ae43dd80070d3d19b64b58a9d145d184e758866c8c1f184c3078ab519593b9e36986f69dcb12440a04ee3902e1ffc4104ee182823b7e26b84c49dbb32641e483f3062d3b6e3fd87369b07360c6be4ed98f9e3aea76bcec90795))) ((.seq (ReplayFast.packedGroup 6 0x453623590d6a297012c64151498f3227d45498a3683d307940f48c7b0da61d928a3c48b091a123c64a8c830dc218cc39b51458dc2320a8a1c6d30f961d928a0c1d118e53ed60ac8fb4a27f259c648513d8c5a44ee413886292cf1f0c3df846508d2119c4b35139839244de3738118a26b12342459098a12f425c64a4fcf9936422c43d887d0f821efc648900910e23f3c4c046ed990631cc000887d18e2040608086eca267019c1e5511f9932326c0b280d7079213a42628fc9092612446508c830ff71fec88f51318926124464187030e713e1e0188f86a25f326c038873f0986119c63d50fb904a1f0487d512d98da31a479051238a36448c64b512b95263ab284acc9b193e42fc469887b0f861efc6498851134218ac42a886b104e4252894c7791031449e3f48c82a00f122c2478ff1190632544a2900695232a444fa8a30a24b188c42249f9904a1f0464b89f9224719ac44c429785960b4c028829704dd448664d87c30f7e130c262846908ca119c8008c9318f6325431586d1092612444298c830c7a447e3708736a23b10cc8448a2ea237326c88ccfa9222f3f2483a5115992e19ac4505113898e444627483d4a21f32641db83b312a644364158c94a21732640078e74914320943e088a0a2130b2c16d81408dd731cc000887d18e21baa883ceb10efd424606d9090a13b31b4634909c94e726a45394eff99321b1c77f51058ade152a74ac00118da3ac474a4eff9dfe3262881c8250f82440644e8c96a1ff321487ec7cf1d791dfe0008c6d0efe1abc33a4785993a325c28f86c50e8e406421b8c730c421ebc37c86970f0a04347589057203543ee64b866b113543e623b858c9143228464b50f7992221cc4c350f5a03221ec43e86230c4225f2879c3ad113943c60c880fb1ff1291e2bd8a46a1df0eb41e950ed87f2325a875c72f021943a6310868e935f26bc2538c82a1cf324c4c788509fab400c4ef89db10de3f52872c3a71941438e80187c30f7e119c23289cf21c331ec4b28c92a1bf25b463950bb8c4231ca794c0fb1e523a1a7ebcfd72175318663085c0a1bb31b4634891b1de21a7c3e388228b1316241ff50db8916123483543758922320a14fcc9b05e21f0c3e084c51f92123c7f8848d192a0eb4641863310c620a4648837507960f4c030829f04d5436664d90d5098601c40b2815f1dc6435e3ea8c7aa1ab2a3464d8c6d18d211f485f885108d631ec3ea8a6114761cfc77948518f861efc4284eef951a3bba773cee718e5434e17885650ade15c41e483d300c2019c13682c5098943463eb8c7a8b3b16342ce817aa19f12347f8848b1906325448f8fd2a19343242c650cd875a3fc27ffc1a11ffd432e64d816320fa3ea2864c59d02f1431e0188c72a18b12347f88c8310ea3f4a1adc35b21870e8c1e950c198e61b8c37c4fff81ae3ffa85fc7c30f7e1194234885190a2324a42bcc6d18d220943e08c97214627cc34f892111392146428864510ad42f6648886b130d42a6019862304d9428e41287c1192e19a445046eb820e1baa1e2ca9302ca0f127f8c7c30f8242a21e2c07121450efe64d8c9f21760bc4469887b0f861efc2d784e90b1a0f141df83911fe2324c322862b1342215a85dc46708ca31ec649862b1fdd42e664890b790e2261a85ac0311e81261e3e087bf130d42ce3588eb10f662abc363800118da40d479b89070efe19d2858c3b30b8142be2d7858ca15b078c0f881eb102e1cfc63d509ba136326a855c6451fdd42a6245848f214f219c64a50a591222562851c1591e6e1fcc641509ba13613127c9c86d1f254286438882b21293f0e7e18c96a11310bc844509f834e06cc6428c730c423a5a84ec90b12363bc4817881aa137326c3e187c11cee123484cc48f192a320c84bc82b200d39b6736851f192d42567a08c94a1271f043df807305de261e4c38c90a123056c08b508f90e6325480d89a71906275480c89711fb1407e1d2901ea11b1554055501f8f861f041d183a1203d422e64e9019211310ac8045087992a1f0c3e0906114ea219a842c2110b81420e3e087bf0c4a25dc4388844a10308042e050638742418a83fc8631929415e1d09056a0fb10c421a9008a0f7188c4b588449e833d046485079904e215431a8864a0ef324464d83ed09d209b4261824520eb400464a49b187963ee41d089b1194141ce3e087bf16fa188c838c871108141be1e583f5067941b605583dd079126c63e187c1192a18cc4d88f7f10bd41ae80d8c82a0d318441e450678f861f041e483d10bf60e841d2901fa03e328280dd01b1929413e3a38c9b0e8631cc82784351947328c64850659476298a831c3a520b9418664b887d001214d43c08a711409417e64a8ffb10d2218a82ec7c30f82325443389b3134e26c464d8c83200218140ac84c6a0b7209c7fd5059840207fc65089a91905415e122833ca0ab03ec0c85053848a414602582caa09f1d0c3a38c730862326a826cc850da631ca825c82b1532412648a89549def05641088ef6a08f15c42665045807e31ea821c91519413fee3e187c11ff53a4e3d18e92a08326a454a503f82c6130a80dc9ad203540f63e58820a07700fc09945838b06290a81cc245206f245464a450d8a8e14342a45035902e1d2440c503399221f043df897110e620fa45bcc9112ee22dc80450319366) ((.seq (ReplayFast.packedGroup 6 0x137c1ea83a1192a3fec31c8631202a2fa479f8c9311e2237c778836f0f66208a80ac7c10f7e4052005cc9d193e326c43d800919321b24005904b192a475481b9121086231cc3d891d7006600bc7f488c30d1e44744459074a3af327464f8c990d92002c8258c9523aa326c81b9121086231cc17290bf0c0e230c8eb51db990a47663e58c7aa3af32743d88c9922421b248258c95193e3f0c4a88959210628c412283530c8a246c4858a751fde208c1c9823706de168413851d599360b9485f8c990c0e059426184e109be473c02c91d3118625428e9c64510e221b47f78c910726474611b82a0a39f326407888c5117a22a47a08c9681e332647e1895110e242841a98c908017326464e8c9b0016448488380f11186473a870c7c30f7e11a4232846721c1473e64e8c99224210c463987b10d92327c43d8009223a28c454888870a12323c4f591cf10461fcc53a810d12a6192c37c51cf98e632643648c6d18d21d7437b864b12a621d448d8f90a243324445e9008a20f00cc3648c9d193e21ec004802f006231cc3d788c3145e3fa4347888720eb1424838c76113d503c60058c99193a03c445e8871224903c664c8c9d118632743d980f0962722f484148b79e8241d42c640f199363244177800b19321b2464e8c9f0c0e05945188fc317f62a444f983531046323c3f9908719063d0424884df0989002e64c8c9d193621ec43e87c10f7e40dc005803301e231cc4bf8031117a41c2078cc9b193a40dc00580650066016464c86c918de000c000861718ce31ac63687b112ee32440178031004e00ac00988c301f23f0c347869106a62224352861301e2208c3f687f70fe6323c589867481e3327c1cd8c9b0c0e059463781f9116e31ec23384c30b5e13542c681330a0e140c078875b190940de21989791921002e64f839b19321b2464e8c9b0c0e059443d887d001625fc45e887112ce254c43a891b122a325417284c30b5e134c1b78bbd0f66208a5decc730fda1fcc459cc8f190606ac7ec436f993e31b463481f91165002e64f839b19321b2464e8c9b0c0e05946368c690f6225dc64882ef00161fb489088230b5e137c0fc8bfb06de22a449c894904da3cfc64b8245192632547fd88df200218c4459cf910b1a1bd62838c84801732744bb87b1193e22cc64c86c9191e002c37a88c31f862fec5de88231646441c348400b991e32743d88c990d92185c81b800b01a6230c3108fc317f61a3c34888230d4a3ac43f9877f162704344f98b130dfa28d43b08f0ea06f323c64e87b119321b240d681a1190a230c3108bfb0d1e1a444118eb10fe61dfc08689f304071bf43b08a348017323c3d88c990d92327c64d860702ca21ec4618fc317f6208c10187f3021a40dc11981e303ca321463d8ec30da6192c31f89530e3221d423490dd11e2002a81bcc9106a6326c177828909ba3f5e7a0903097f707e464d8c9105de32643648c9f0c0e05947e18353116e31ec23384c309be42847a0903712a522de3558c9119321b2464f8c9b0f9632142838fa5192621b446f90dd12a522ce64c8c9b0c0e059443d887d1fae22cc4748bfb1f86324c17584c309be22dc4bf8be5217122de45988b721060d4c79f51cd93161c628e5c6ed0f0d09ee13d806ca393324c4c488508897112c14851c7931e0a8280ec7c30f82325448a901ca38b3fcc88151c394a2274a8e0c9af13ad46fe31a8862a37b42ec7f451bb8c6a21528dcc76f0eb21bf28dbc6c51032208c0e0915aa1f318fc7f44391872243e28dac7590f15291e6508c9f11a6002452351b38da63fa28d8c3911e8546be639887b0c2e193432588230dee46b63ea8c74a3531f0c3e087bf00e60bb417182e9235232428d5d0030b2946a664a8c9310a2215431a8f891382218a8d3cca1076e242464a824505c2128c02585d8a34b18d47fd42d785ae01b28d1cc6d18d2255435e8f02a34340bc411519f875a3fea339c0d5193102666478c970ce631bc0018c6718d602628cec1571905466e1e48c988ce3325c4ff88250f8219c44938896a33332544168ffaa32f320c0ab820704653a863128ea0a06740cc64851958c463d047fd51938f821efc41f8c90a3231b84373811918e5463e3b78766a07711dc81d518b8c4a462a8c6d00310a51d5e3f688230eae1e2a892c7c10f7e44928c5c7c10f7e25c44225189934e218a7fbcff71929461e4d79028829717140a585c8a30b26bc7ea51838c723fea8c0c7c30f8226bc25190a6a2ff15dc2c8517d992a091464b517b8c423aa28bcd01b0db945de8018c9e8dbb081c64140e798e6321443d861718e2039c36e51758e1e1ce2220c4410f821efc215842d192231cc4398625107d07a60f181e8a2e71b143cb87ed1e8d0266009809f013145c688a90fb075a3282819c625206545be08b8c72a2db00cc017802d206631ca0f4c1e9190945ae4298c92a24720943e085172245453685f8483193e453442851699b3e17041db8954a08732543e187c10966436c8218866a2cf32548b2c91510cd458e2f085c0a2c33d0481b515f992225ac804515d903220747fe915b8f9e3212826c1c703a2413284dc6e10fd21e1a818cc9519361f0c3e084c5213640c465051598f36071c0e88c8518e61d0c76c515789f645560e38544a2a71b4c38c5031922a40c28a8c3a5092a429a8a7c24d1cdd) (ReplayFast.packedGroup 6 0x242158bed098641dc85f900108ce438464b8c9518f618f44f9849119061fcc8989013150e30bc52241818016326422181810dbe31cc1ba8bdf962632421bac00b1932110c0c086df18e61ec403283bf1936327c1b786c909f2181c0b2836b0856130c46185af0ae23f0c2c6837517be208a36fc031192222f485b457d9d8631ca221cc9b193e0dbc1df81cf1f9e22fc64841cf89f20dac177842b039d0efe64d8c9f06de234c43d83930736324c7f788510c5626821b7c46521c221b464941cf8c0e059426185af0ae216341118544830332643648c9f001613e464d860702ca06046489121117a21c44b38a2b08863f0c4a8895306aa302443a891b122a325417284c30b5e15c41b78375104506060058c3319321b2464f84f91936181c0b288d300120dac177842b17da073c5168a191152325c1df818112720dd4542882310ee30bc3db8a44839f002c5f68c9b08560bbc1b58c99193e13e430381651f8606042be8799039e323c73685508afb327c64d8607001613e41b5842b19323f0c0b282ef17da06041ba83bf0d922fec41143758fda3e2c64781af0aa106062b285711fad002e64e857d00162324648400b8d8a326c00582f1193e060485f81650c0e0e2c06b83750afa0da41e484e9098610c46398621193a31cc3d88c9b00160bc464f8181217e0594303838b01ae0dd42be8369079213a4261903707c616ac37c8fe90dbe2f76411894d8fda1fcc086c10d191d1b7e64d8c9f217e181c0b288d310f607e42c68507190a1b7c36b8c7b134204cc01f88508afb0dd464d8c9f030242fc00582f10716035c64e860702ca3e042d584e9098640dc83e900918e60d8c3d8911d146214244fa89f31f3216346478c8503ca3d5c63d864723650dd60c0800b193a327c1ba88c3006601643648c9b217e0bc41c580d7193a181c0b28fc306a2300c2be84c320c6304483e83d5224231cc1f7802f0f62474c3488a9112b63a54647457d8d920e2c06b84e109d2474c2be83d486eb32744618374877f324464d8c9f217e181c0b284c309be3cfc84a43758d92326c64f8181217e002c178838b01ae327430381651f860d4460186bf182241f48908c730f6244745488a310a12323c1df84c720c60f542d5858d03f2208c3f98375210d0efe0058c0306a21b240c08c9b05e2327c1c580d70c0e13a41df83d503f20e8484388228d7f0d443648c9b05e2035c0b284c309d2137c1ea90a10afb302c4ad4181993e002c1c580d7193a326c303894d0d7e00cc2be903717ba220447e89050d8a0602482cc9110d6464a47ec8fd0d3624120c0cc9b00160bc464f838b0c0e035c4a68c9d0d7e15f45ee836907920fd41f383eb110240dc0188c7303021ebc89f4bdda06e00cc1788c9f071621ec004907d201231cc1b1802f04ca1ec488e86c5110e14243478edd0cc227aa2bec6bf129a326c00582f1193e0e2c06b8c9d0c0e059463788d30006319c635800917ba22041b483c907d60f9c1f683f509d2130c2628445223640044b3846708c2438464a8c9118f618f4244849109263efc018802b1906060400987f3142610048988a8707fe21dc2be8a4497bb00cc64d82f10716035c30381650c2e3e0427484c3098a40044b390e1192a32443268491005e00c46418c730fe61ebc87488230d1e3214355889f9112201e0418f0e8d7f441c35f8c911192327235fcc9b193a002c1788c9f0716181c06b894d220e0da41e484e917ba40dc1fa83e707d622040b2843118e61ec40c084c7227e1afc403890110ea21dc82e8ff12225060664e8c730f620da406b8c9f0c0e059443d8009200243848748c950c9632147f4850703c603bc4f59149146e323c44f89f70342325c82b8181046544fe6398c9b05e2327c1c5860701ae0da41e484e902ca1f0c3e084c7227e208c3f687f3191e320c0868491092a1be464a864b0c72218a89fc2f1193e0e2c30380d706d20f2427485ab1102200c0fc86ab0b1e24042dc887510ee4174889c4931505441e4a68c9b00160bc464f838b01ae3274303887b00123e042d584e917ba40dc83e900918e60d8c3d8911d1462221c28489f513e627ac64790e90d8a3d5a874c46908ce438463d864520eb1f2c8a94f57992e327c1c580d71936181c0b2858d03f2208c3f990871eae320a5eecc9b00160bc464f860702ca2f7489f84c29f03466c1e68351192e27cc8e24bdd929a326c00582f1193e0e2c06b8c9d0c0e059463788d30006319c635800906c60f241f684e909861314222911b2002259c233846121c2325483b826b18f618f47df84890922124c64b823d190627cc00987f3150e10048989013148a15f41ff494d9936002c1788c9f0716035c64e860702ca21ec000861710fa31b45fc86c9129624f44a68fc321c20d446019075006640548838be9005e30444bf84c30f621a3c2d784e90d221a9458a83d50c26198c1d08c951ff618c433a87ed13ea208c5ee8f80a0eb002c64e894b1f86300c1a88c9b193e253487086c905e20e2c06b860702ca41d4608907d18e61ec45188a91191e43a441187f3210e320c1d08491222543a6004887b193a002c83a8c112242252c64d907d18e61ec488e8bf9193e14244f586c90ebe2d948745075801632744a58fc306a2326c64f894d21c224f436482f10716035c303816518da31a426185af09d2))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x183e64c85ad0d92326c1778a8d0c1e130c45e887109be03c67e180f112a623bc48a8c93192a08dc12282748c0f327464c8c9b001605943038bef06de183c2ab843118e61ec4461897294ab32643648a8d10461f243ec87cf235e468a4b9c6c9151a28bc5188a5714aa208c53a8958918b32744618a2e8c1f32642d686c919360bbc54684c309be073e79f8c9311de473c1ba8c948017002c40a8a93153232740e78c988017326c64f860702ca234c43d87c30f7e002c00686430e7e413c8708c7b13420794409860f09f216342d784c305d645aa307cc9f0016204c3a18c73193a1bac018860e9027190c00687c30f7e0e4c1cd8fec8dd7324465188471fe9183e64e8c9f00161cfc63d81e50e8631cc3668c83193600348708813209e181c43d887d05de44bc2d784d30b1a14242e58c8f13ea452451a883712fd172e0d58e868b5b23141a98fc28aaf40dc80c45538dd6323a275cf891921134663984b78dc63a6225acab70c1d12164b7897288fb188c6484409931a11f21ffc4b707fd100e20483fe83f7100c1ff40b783f602da096c12d016d030e06180b6802712d40094455890a004a149c293002505c60b88012822b045400940f981f2004a04fc09f002510562d68454882313ac208441388261042064c4150821031e06480c684ff09fc06343df87be031a157c2af018d133e2e580c6818b155c062406d89a201b2064c0c900d90f6e1ed806c855b0ab403642798aa601b2011c27900450f661ec8022803b133c00e427784ee00721ebc3d7003934466888d549a27344c6aa4d119a32352a687cd1b1a95342e68b8d4a9a1334546a54d039a0634fa680cd011a7d341e6838d3e9a0b341469f4d039a1e34c2680cd091a6133fe6888d3099ef33dc6934cfd99fa349a67dccfb1a4d33e667c8d2699ef340c68e4cf599fe3472679ccf51a1533be6798d0a99d733bc6854ce599ca3402670cce11a0133966728cf699d333ac67b4ce799d233da671cce319ed337e6918d6699af347c6b34cd199be339a667ccd119ad33266678cd6998f331c66b4cc39a523602660ccc91986330265bccb7198125764ae8d90997334bc6c8495d92ba36224afc95f1b1132d665a8cb897f72fec6dd4ccd999a36ea5fdcbfb1b6130ce6198db0995f32bc6d8496192c239c24b1c9631cc935f66be8e64996332c4732496392c63972669ccd31cb935f66be8e5c996332c472a496392c63952669ccd31ca935ee6bd8e549a8b35146ee4d439a8637726a0cd411bb934f669e8ddc9a7734ec6e74d359a6a373a6bfcdd51b9d34ee69d8dc49a7334e46e24d379a6e37126aecd5d1c1d35666ac8e0e9aef35dc7234d739ae6391a658ce69196135f67348e609af739647284d799c9a39126bbce4f1c8535d67248e429ae7392c7204d719c7e38e26b7ce3d1c6d35b671d8e349ad738cc7164d699c6238aa6b2ce2f1c51358e7138e209ac3389470f4d5f9c4638726aece1b1c15356e70a8e0a9ab3385c7044d579c2238226a9ce0d1c0935467008df89a9f37fc6fb4d4d9bfa37d26a4cdfb1be5351e6f78de69a8b37b46f24d439bd6378a6a0cde91bc134f66ef8dd09a77376c6e64d399bae373269bcdd31b9534d66ec8dc89a67374c6e44ccd9b8236f2619cc33199932be6198cae92bb25746c64d2f92ba362a696cd931b1534ae6c28d7e9a53361c6be4ccb9af6332a65ecd79197934966b68d649a4735bc6b14d219ad2358a68fcd6b1ac1346e6ae8d529a33357c6a84d179ab2354268acd571a9d344e6ad8d4c9a23351c69e4d0f9a9234ea686cd431a7134266a28d369a0f351469a4d059a8234ca681cd2f1a4933fe6958d2499fb34bc6914cfb9a5a348267ccd291a3d33d668d8d1499e734646894cf19a323442677cd171a1d33b668b8d0c99d7342467f4ce99a0a33f2672cd0719f5338e6818cfa99c3341c67c4cdf99ea33ba66eccf519d9336e6798cea99b333c46744cd199ca337a667cce319b9331e6708cda998b338466c4cc3999e331a65bccb7198d32fe65b8cc4996732cc6614cb5997e32d265dccbb1969258e4b18cd099a7399c668ce631cb532c672f8e5a97f7370c6df8bfa986736dc6d94bfb986632c45fd4ccd9b562fea617cc2f1b31332e6bb8d72997b35d46b84cb799a63332659ccd11995308665e8cb3184132d665a8c20996732dc6594cb19b5e36a2657cdad1b5130ce6dc8db4985f363c6ce4c21996232ba5fdcda71b492a2e0ad8f4e89130e8c7604443891a05947d6442f95163bb2200c747201d0dd6364904a830320ac824400b993e326c3038165001613e40c080d707160d9417881cf18360dd41e480330b5615bc27484011922259c7cc858d098632140f2842f085a1e9c7738c7a8803327c64d81650c0e25a427c8c6f0006319c6358031004e00ac2158c730026130c22290e9080240042308c85192a07040f184890aa2164427683fe839f326c1788365193e0e2c06b84f90c0e059422183c90b5615bc27481cf1922259c7cc858d098632140f29019085a31ec63987a30c4a46ca0e7cc9f09f2326c303842b039e151480090e1035e072c64a863d191e447c639437599360604178800b06ca327c1c580d70c0e059460d83c909d20dd464889670986232484443758016327c64d816503020bc4303838b01ae0d9460d83c909d225a46108c3311a6) ((.seq (ReplayFast.packedGroup 6 0x22c464b894109d2130c20490bf14bd25068cd89410795300e1b18c9d10f6185c348868f0c261dfc4f98a3513c227944f18c8518ea020c5ef8389046e3bf25efcc93132a214247cc6c518e61ec464d8c6d18d21f0c3e0838f233613a426184c511f21fcc3f68c83191e124424a8c9510ce21d44928ef11d2a1a9434b48f98d8a31cc3d88a8d10f6185c41187cf0faa293463d8c7508d61bdc64988f911ce40bc58d868f0d2e284c3588ff115092c6e3e78c850106304a58ac84700661b7c63987b117be2fe43648a8d000231b4461868f1f861a4458a8c031636304c41187f70fda19d2609c61718da1f643e78662908f00cc64c86df18e61ec44238bdf805e2f7a423cc990d922a340008c6d11861a3c3488613108e2564485891b121e40bc33a8bbd8fda208a423c6c9151a185c6368c6911c223ac47a8ef50cc6020c6424607993a326c3038c91108e155c464900892830e241d08d1c908f327430386470f662502323cc910c8e193480a8847232525064a08c9b0016327430386bf11961aec17880d70c2a30443fc87f30fda320c6478c1318e62ef407d83e1029e33548cd83891a39304e6488c9d12ee23248044c1199360bc454688230fb24364274919b07960e244288d1d14960e841d483a7192e27cc54249419936002c64e86070d7e232c35d82f101ae18546488a8d02ca0e3c8cd83e109d21ecc26184c50d8a348c4a08823177a1fcc4bb86251906464c2488c0b905232524a0cc910faa34a463d89770c4a11ac4828c9291971aec17880d70c2a324454687c10f7e232c192883d1f02155c4bb86c50f660f8463988bd977a231235fcc9b00161aec17880d70c2a324454686c9224222f44388c1112ee3f0c80a83510c7218fc4a0895b1fde302c1c483d50d7e0f8423587b3177a3e3c63d494186a231cc36480d7151a24f447b81cf1ff60e841ea83e10f66231669488228d77324464c88bd10e2261a303cc9d00162a3464d8c6d18d20bbc303861506c6035c46289410812304c85f885108d60e2411b8c7b0faa297c53087b313c227944f18a3d14763bf464286bb010601f47cf90d49827326c64e800b151a1ecc3628d1f0aae10c4609882318e6253431086f89a5f31ec3698c84982710c4639855710f6185c3e787d518ea304a68fcc9b05de2314303836301ae18541c7919b09d205942628c9d0f660fb41f0800b151a31b463487c30f82347c64a89b310ce248c495902f10462ef477888fb19263d8c5db8d229a3f326c17788c50c0e0d8c06b8615071e466c2748165098a32743d983ed07c2002c5468e770922124c64187f31a3e208c6918bb71a531f3c3ea8c8518f6349e0de90909a47327463989771a45347e6368c691e7e3d046498c9711f6239c4f98a81150e249c79c4941918a181c06b8363193618541778c9d001605944a088ad0aae10c468f84c70d8a348e64e8d2318e61ec4546887b0c2e124464187f310461f3c3ea8c750c423fa2691cc9d18e61ec454687c30f8232544d98867124624ac8178823129a188437c4d1f81ae327441287c109d2466c1e583891a3a0e841d48c9713e622c444e48ad86c6326c17788250f82130c27484df23360f2c1c48d1d0752347c1d08c9713e622b444e4d1f84da3d0464b89f311623f7268ecc930f861f043df8c951efe41e24a0c8c50c0e035c1b18c9b0c2a0bbc0058165071e466c27484c3098e1b144a04d178df23fa44a68823182b1f3c8d64941993a10c463987b10aae2a3443d86171282124464187f310461f3c3ea8c75182718847f44941993a31cc3d88a8d0f861f0464a89b310ce21d4495902f10461fcc3f6810d0c421be2462c607193a002c64d86c91282155c2188c730f622314609897308d631ec7c787f30fda043431086f8918b327464d8607128210c463987b10aae1b2430a82ef00162a340b2887b0c2e345c46284c7182a295c2488c830fe63e3c4118c7b0f9e347463a90f91fdd34765f480d706c60e2411b8bf11a3209c415b8d1b807e0a8268cc2bb058a0aa41f783d494af1f0c3e09166918b327463987b117f22fa406b8a8d10f6185c27284e909be23144f289e314ae324c4b98fef132a18fc68acc751fd1295e1b18389046e0c841ea8271065a325c4588fc292831b245f48c9b0c2a0bbc0058a8d02ca250426f8a5709861f546098c7b08d625ca4a0c3630f861efc79f8c9310da23bc42a86351a2a25044548ffb1e82325a68acfc322c2256a303cc9b193a002c64c86071a2a155c2188c730f62345c52a87f30fda043431086f89a2f1b2454681cf1046294c4624d1599321b2464d82ef00162a340b28bef0462088407882851a2a1ecc204897308d631ec3ea8f8f0fe61fb46418c8f039e0dd45308a5f192a29b466a895512ae03ec3258a1b2181073e6368c6911c223d477840f1993216b43648a8d039e22f443880f09a2b32643648c9b05de2a3415b84df09921ecc68a8375192a124464187f31f1e208c63d87c90fb2468c322886d1fde08dc01f827b05860a9268ac6c918da31a447088f711de23d46498ef1046e3e3c150803f18f5073e64c85ad0d922a340e74bef993216b43648c9b05de002c54681650c1e10244b9846b046e31ec3ea8a5704ea09ac45e88711f8640e44a94a578d92002c5468c9b02ca137c26290310922320c3f987b3104525ce64988ef10a1) (ReplayFast.packedGroup 6 0x241245ecc91117e3f3a163c3751922191c303800b151a326c3e087bf058e40642168c730c4a3edc43bcff90c9a25347c688ac858f1b14005860717de326c4628c9905e2035c1ba8c910c8e18340b28877192621ac47c82c7147a338c65d8cd9198e32ca43bcc030016181c5f78c9b118a326417880d706ca191c3068a8d02ca0e248cd856f07c213a47d88545117a130c64284f917862eec5dc840908d61f3c52f8a6518f621dc8a186a51205300e3628375192231cc3128cbb1966002c3038bef118a326406b8647193618340b28cc7143a33646498ce310d60b1a5f7ca8d035e46dc3f68c8e858f324c64d8c9905e20d945468c2f1a5a34ac6658d250f8620943e087bf19d623e4428885508120104261806d0ae213a42a2919b0796347418882ff058e0b0467c8d111a0123e66368c9906ca2a34634838f11ce23ec8cd8ef50ade23e250ecc731936326417880d70c0e0d94323860d00162a340b28389233615bc27484c308d62872462c3751922191c45f8fce86eb191c64d86070c1a002c0b2842b06d60bbc1ba8c9901ae23143d78c7317de232c8cd838f10a2102426185711f621e9464248cb98e615bc4654bef9932326c177836b08560e248cd87a50ade3ec464248c58d8a231258acc931457214c42d8854918b28ac1ba8c9901ae326c177860706d610ac323860d00162a340b28b15118a208c3fc87f30fda320c64780fb17de214420484c309d2135c66a8d1c97df326406b83891a3e466c5db83e111792c563038a2b039631b41ba8c9901ae326c177836b0856191c306800b151a0594634838f233615bc1f084e91f62151445e84c3190a13e45e18bb708121f3c5328d1f104621dc6498a2d91f63bc2515c6c5145a0dd464c80d719360bbc303836b0856191c306800b02ca21ec43e8a2b10a22f7c20484c30ae213a41e589411a3a0ea464b8a3d115a260c41b91031ef227fc52ac1af191d28f664987c30f7e192c7f04a2b86ea326406b8c9b05de181c1b5842b0c8e183400581650712466c2b784e91456130a516c3751932035c64d82ef0c0e0dac21586470c1a002c0b2838f233613a426186c506d631b464c80d70c1a0bbc1c7919b0ade10ac5468c691456324c47d88e71de23bd48db88f8945731cc64c80d705de0dac215860d151a347c2358625143b31ec3ea88230fda25346478ec3035e23e67d78c8486eb326c177860706d610ac323860d001605943e187bf06ea035c5f48a1d03a61ebc63988f91e7e09ac1368c9312e621b4477840910aa130c020857109d201b42a28d1d058e0c441ea4a1d90fa21ec64d86070856191c1ba8be913061b24177836b0c1a002c0b286bf101a134c26f8f3f1fde2f7c31f88ad177e22f2456ca8d10f6185c63986f91fd225347578c74901b1b245468c9b098a40c486c84910fb2403464143758d92181c64d86470c1a002c5468165115a072c1ba880d1456287464d82ef06d610ac64989731fde21b420486290986468c2b88a3d0a8a13e42808a629457326c0b2800b0c0e183432388ad06ea2a344778c93143b08dc3648c9b05de0dac21588f91e7e09d443888bf12a6243c48a917c9437091464a48f98aca232e7d887a519090dd63648c9b05de10ac54686bf06ea325446288230ff21fcc3f68c83191e03ec76f48c599360bbc1b5842b0fb21f3c86c8c850ae23ec2456cc730f5e211e63986c919360bbc303836b0856191c306800b151a059435f8375192a21043f987ed129a320c6478491098a15c44238f1d0df2325c325890f12a9211e43d887d130621c441b895090831b24546887b10fa295441189830f921f6443891a28d7f1b2464d82ef06d610ac5468c6d18d2238447788f5039e3bd464991b70d773e3c6428c7b09fe11ac7b646479936181c306800b02ca191c58a86bb108228ac51690088d77181c0058647108e0d9458a806500c200cc6188c9b0c1a2a340b2842b006200bc63988f90f621b1460888030fda253464786f9143a28a450b8a630d2229b43099103180a1dfa323cc9b0c0e18340058165115a1aec35f86471196035c17888c5085a2f1c3d988bd07c2134c8cd84c318120e2460f48bd951a22f2462cc9118e61ec43128c02915b326c303860d001605942158bed06d60bbc5f780d718361ecc68b8d1f19261b1450d8bc7118a22b460fcc1f10a1231606b8a8d18da31a41c788fb11ce466c77883e11189347e1c48f3f07da466a68bcc1b01ae326c177836b0c1a1f0c3df864b0c7e345c8cd8c0907123fb268bc63f0c96326c1778bed085618340b287c30f7e0fb42748f630986324c60f88529437002c64d86070c1a10ac5f782ef06d6306c06b816514362dc447c4c138f9e23ec4738ef2943731cc0058c9b0c0e18342158bef06d6306c3d980d718622a340b288ad1822307c401894d14be287437c46078016326c0b28c9d0c0e211c30a8b1514361ecc420c6471922211c032806100662a3464d87c10f7e300c464884120fa42f44148c93192a0e247c084e909861314235849118f6320c3ea900c9807191c6488a8d18e625dc8c986f9129a208c3e791ae9437181c0198c9d00162a3464d887b0c2e00c463987b10d8a286c2ab8d169437181c01786c5193a00c463987b10016211c1b18b1519361854032806100662a340b288f91822200c3f6894d191e1be437e8c031436))))) ((.seq (ReplayFast.packedGroup 6 0x1b3a700c6cd0fd220626fcc82b1bf137363588f909aaf0e5c6e64d3789fe1542107c20f2049347e6ab8d511be235046e38d371a3e34f26ffc4c30ae20d1a6fec0f122d137ee0d88e869bdf1e4c6f74d2f836617b469484d31a5d37e648689529bef23847904df589ee15cc2ca4df3805a070c8484def8f9e20726f6c48d210936fe6e085711b7d37ae2358d1a9bd307cc01d813281230244128833c9bcf0e148bf40cf8af2083c2e340c58172033c0f9803b073201dc0624de58d9e206a6f1c55921213786743819d1a21377e1088f289bbb01ec78c4ddb88f211dc38c4dd988060a3a6ebc4a320a1375648388e112b1374e48b8f009ba31b2455488ef12a11536489854c9b7b056c6de81329b9f17b473b4dcd86e2372e03d831685ab0b4416a82ce9b93071c03d81789b671f2c38c44fb89f636ca6e2c7c70d3d370e319864e9b83057c7f54dbf8bfe36026c2c5ff1b0936e60db8d8084ab095c12a4ca9838e36e2472c1631d11153648c83b919510d1e2a283470a99202e364880b0f8e1f4c472895281c31b640708c7a9b7b037c06e8e6e9b771ac449748eb91d625626dcc3711b6f13fc2a44d878bca361a6dac90912a936ce0f5858c9b6313fc1b891549b5f03ec7b44dad83a236026d5c38505e60c726d4c5331411369e28b83550a9d36960f58e889b3b338c79a8fe69b33237c7904d938f463b6207fc0fd01fe39ba6c8c6b50c6d31e60fa87d718f1363e04b86749aab1b3c6aa4d8d8ae639ba6c5c7d50f21362648389111f21361e28b83551b0b13e42a74025804a040c08c41df83be07bc2024d6788ae359a087c115021d36061b88f7a9aab1b245548d551222254a6b3c5750b2935563648aa91036254c3e487d91d15352e3a6869e9a7f15d473748ed91ba23b436749bd891e26f2698c02901ba046a697c48d1d0e03ec1088ee09a5305647884d2382be131268fc0b31a8e381c6a74c118dc2304268bc0e3003934461089054986330c46bf4d01842233ae07d8cd4905f20a44174ce390321f844104cc78fd22082659c7670ee21a5a618cd41183f35646a88df098231fa439b4791902e1e4440d4c038d8a3a32471c8e30d3d2fc63ca86e10df92fbe393872297cf1e8c7614bc38a3206dc2a34bb98ae2151258ac1c11f5d297e64b8f41192928ae3e087bf10e222fc422480d8f861f044064a1d87160e2443b49419d46325247cc8bb13c228ba1ebc61700fe00e41eb48cb9162325a462c2f5229d230664888c9201122f682b8c96915b0dd4454c9a110a521de1ba8c9e908f078c0f28d2e90833a54348403d807200f4060480f9e1a1162406c495092241fa35fc8ef11ee0a8235dc63b001a325448a8ffa8c8f1f7c8a9460f8c2e201c642452985ea14a419f460799261f0c3e08c95104e26cc8df837488b332648cd83691f0110661b78c9f081225ca175cf3f19210b1e64b88a91f85074e6368c6901e3238447a869e8017326c0b288d310f621f40058a8d03a60034321873f209e203c3a18c7b18e60dd4175846b007e03c464e89810c1a072c65184c3006208dc1b5857109c2137c2a28f3f09f214045f1899f05422f9c52f40f19936002c0e9800d0c860dd4175873f18f6413c0b286eb01e2326430a80d706c60b1a1bac7c30f7e2c52163cc99193611ac1c484c3027f13a48cd40f19936074c37582ef0e8631cc01886cd19061cfc63d904f0c860034005816506ea11ac01f82c7045208c430a80f10506137c13d8135027e13221bac7c30f7e324c4778854858f074c37585ad19360bbc3a18c7300621cfc63d904f0016059423582370c1e130c1c48be917e23e9a0e9cc9b02ca181c3068647058e0dd40e98419085a1ebc6394419806621ec43e845919321ebc639898100620094014890508320e24649445990f621f43d78c73130200c480488bf19210dd616380330c8e181c0058a8d19360dd480c842b085a21dc8c943758016181c5f782c700ca01843238c9b0c1a05941ba8c9906ca116401880250052324420c838f071221446498409217a130c45784e91282325a20ccc9906ca01940308c9b18de000c6338c6b1d96466c2b784e9083111661ba800b0c0e2fbc163806500c200cc3238c9b0c1a05943e187bf08b2324c35d86410c9a28aa35dcc9318da32641b28a8d193621ec43e8c690f861efc47c885117be102445684c3130615c4435854510aa13e427f85010c521aea22cc375058e00cc3628a1c88331514262844509fa13cc20c8e6e86eb0b1c32383750062324445f8fce86eb1b24005860717de0b1c03280330c8e326c3068a8d02ca21ec43e8c6d18d21f0c3df8375192625cc43688ef132a215440688ad0c5215c44c184590a8a13e427f85010d7732143e790651de911661b288c112a10dd6364800b0c0e2fbc16380650c8e326c3068a8d02ca0dd46488fcf10e20dcc4538c9708b2252c40685710a8e15147c584ff1ebe208a22cc6c9085e116440688410ae2118e7c5854688b31b245468c9b18da31a447a81cf1dea1aea1bac00b0c0e2fbc16380650c8e326c306816518de000c6338c6b06d600ac01386bf108e08dc4068be907122fc42b884df1f4e151c2a2827308b2118c279841d1cdd0b1e3238c9b0c0e0dd416388bd085a1ebc63948bd9936183443d887d117a32641b280d705e21ebc4c088cb23360e3c1c48c93147a) ((.seq (ReplayFast.packedGroup 6 0x192c3484f39995a299a794c23d047639ba6eec1c31bb93c6e79f838907da0f3a0fdc1fb01091b2e176800f105a21bc1ad83ed0d95093e1278404824304842a74f198bea12342634cb180562fea1feccb107fa2582788c1cb0a893c3e29385730b893c262768e6e9e0b22bc4c14f038a661702780c38b07a93bd68b185469ddb129c2e04eeb894e367a02fc05f00b6230c4678fb89d6b02ec02d804f011e3ad2773ccab193d3b8673b8c949db710dc7a54eb5876a0f7a6d7cdaf1905129e253848d0946326c64a8747105a275274fca1711393a3e019862304d611f2734c48b192a12342478c830c661f043e18862933711b44cd8c929c1f24547bf8c989bb326cc4d384c4995723bc74f4ca585c63c6a329cc8501062144328c65111123b1a105c38f0712214206cc20b024e052203ac07501b239ba30fc6970d1e194c3bb86af0c3e184c33c8674991b20b475a4c8b8dee32143698c7a806b00d4227837f1bb1264e035805d1326471a644c36319111b064c7886f13a5169e18b85a70b19025633486c08047025401146fb8df61c0437e479f8dc21e7c37e4c8980d6019c03183891ec60fb41e44aa7954e321e4c489d2990326a476d47bd95022a1c00387bd0d3d24d65408a87000e24d2597c141028e010c74748d7890a10ac4d24861875a0e9c430435d86ba145c76182f11cd11ab646b872f0dd10e1e16f82b7070e0a2c168804f054d187630e86ad0ce92c862f985f1103125ee4bd897704d91906322864115323baa424c849104e21924f8c86511b6209c47e48d58bd2430a388c7cf1c1d1bce025910881130c7c04483208c331c4430c46cb84da09146558f6319490d2e01880fb02aa06cc21b811e850f20b44d3887883371bcc54987af0d8a1d0c5988b2316423cbc79b8ee31dc23b9c0cd875d145e28dc46788c311921fcc64189f70ff206c407d8191069632644fb8c9120ae421a0cdc74315262c8c79b87f3033603ec641419b9dc21b143a187af16462a4c79b87f903622c8459886170de603dc36589f11176066c0c88b2f146e2cb446a86db1f4200244f5419b93e2230c4678ee703360a1c7a88c98850f06744f888c91186233c7738ee10e861ebc5918a931e6e1fcc3798b311e5e06c401680f71902055408f8c8d165638ac03d834b050e322c6438c8905da09141d08271060a0d0a646c07b190e10c464649f18d8a1d0c3d78b2315261bcc598861701ee1b2c5188a2f13e22cb446a86db1f422c9c4f54ee78f5e2a4c3798b311e5e325a770c7af15261bcc5988f2f0126325a640c07b190123663c188d914093b7e5498f2e9dbb035c30482328a6b147c29a8a309da70b8c7824ecb8d8e22fc34c4ec78d4a198a75cc09306ae02aa30dc6a30c361d6c3314e79801e39e23d6c7ad1d713b0e2f6842d0a8d10e621c84370ded0d86049836101553b06320895112a61aa47814a3b94763ce275ac9ad13a93abe28b84f91b0e0486090854a9d4718d43228641152e1fcc4d4881b22ea275a395c63d0e56275a74cc7d523993a360078e3a9d132a3440d4e7b88160bda364caaf0d92205a73ac1a70a9539ce2b78e2c9ce31fcc7a34e698ade1222733c7d51d79399603580670c0238b2731c00f15463b4a730c2010a32064272fc5ef1cbd276e54b89a913b5397e1d383ca9cbb003432687a71d69396e3d98f2e9cb32d1c3a74e55874209141e583ed04d9394621e8f831ce5393e13682c50795393637091368c5f1b8489c46198d4e1864317476d90361db440c47938f221e4c7c887eb1031392e2f6835e9c93036c6e44e478e7e1e4c81e420f80ce014c246820e9b6b20ac6da4107820e13421a7c245069d390e4d58e429c8b06440cf814119aa26ac54a4e4389222752720c40702d51206034806709010d3e0348053067a0d3c1654e3f81f634440cf81409c7b1d0c55787b11c77254c3a289509c7320ac54c8f5a9c6f1db47c886af10311e563a187951d5938d65268a849c4715ac2a54e198916161c2f385df1ced38362ac850c9aa71d744f54d4d80d2019c030826d09be120626284810991351655788c312a534ee40b8f350d461a7a69ac5ed085a39da3a2c8751c1902d63638e2281671d0c37b40b192e21d1437b401b803602cc0588d34803738646a98d4d1a8a34ec69c80b5003534d669a801b9aba350c7018d48802f006c00b826a9c67009c126826c8a0b179c73d42398062039428282390826045a43cc86110f2218a07ac11901ea046a699c1a31d0d307e6ad8e031a92350c6998d351a8202d460f4d9d8d9210bc48d8f5292131b2440b87d912123672427c86d11de213a718c8c31ce937963668de49c5f0b9424584c693bb277400689da9c5b0d941c583c89c5720b43a389a7152e2752714c5f7091a1332708c8ef05de08dc7084e279d8e34a2697c42d1a5d0d262e183490b8d16fe07e80430281161e2e085870b7d389639f8fa09c4720ac3274e218d922abc3cc8e009c3f1cfc3e587909c3b01ec28383169c37145c2988a309c2f145c2988a349c2b121c29585c09c2300fc23583970541383e55088168e2b1c547074bef97de2082707c1f5207535566ea86c912a223d46aa4d4b9a961ce2706c81710323cd43558fe69c1700fc7844e0592a6254448889071c0937ee0168dfa8d9f1b343674e0983a20462702c6ab0d3d1b3e40b88190d56) (ReplayFast.packedGroup 6 0x44c13582b7054e0fb42b28c9d0c9a20943e086d90c02327c3d383d107420ea41608c97113a09ec50089ff191e1ea47388e671906054c63d47a9993a06ec2a484ff0f4a32123d3c00f1932180464f8a970502019c8b98c8f0e021ebc3d281bb18e63a446424701805608f4006864b0c9a185c77190851f461f3c13b8c7b01d6321236ccc9d19320e246488113001a192c039864d104a1f0478d919b07420ea406a8c97113a28046018f790f6a1a3c2a78c8f213e3b8c27c83c19636327a14ec00f19320e244378c9102260034039864d104a1f0422089c7139e2744305826b1ec23f5478d856507da11ac64f83a10752466c63d8c97113a035c4ff8f791cce06ec647408180523244089802b047a0034039864d193602044368c9907120a7464e908b0c1609ac64483ed09be466c26284c301ae1244232846b1906327c63d82cd8faa3a2214ec0291922044c040886d1932209c64d8039005608f4006864b00e6193400585ad18e63ef43d8894d0fe63fe4641855702b21244025826b04f60b7c26f84c509920f0414e82cc8b5b002c5498c9b1922044c015823d001a01cc326907d04d6137c00a8c850f4e39747718c9f0f9618146e08c7a82270dac1b18c9d0b5a3262040cc9b007200a4648802b047a0034325864500e6193430b870118e6058c83e826b056e0a0400a8c850f520e247b08deb08ca11b463d8c9f0fbe1c6436c811704ee046c03c8081022619dc64747a9992201cc13582811936002c64c87a9077e327c2328f608f532a64639800d0c9a1f3c76c8e890f221ea47eb8c828e0300e40148c91005608f4006864d18da31a415f800b19322a643808397077e256448d890b1ea61ebc77147018c9a326c648800d00e6124c845826b056e3c943d78ee2857f326c01c8c91005608f4006864b0c8a01cc30b8389057e124c64e908b0c1609ac7b0856508ca11ac2368c9f18f6191c642807f1f6209dc36a87af0ded124e15f8c9b1922003432580730c9a002c7de87b1129a3b8c7fc8f2520fa0adc13542bf9936324400680730c9a21ec43e8557130609ac0058701056e3c947714029801a192c322863d00e621cc438886b193632646498389048200e415f88350aae311409e806100c600a46398e9b12ee182c8cd856f07de13a46f582a1098a31ec232846d0922124c64f864719061fec6428c8f09fe33ae0d38544988b21c464c886b19260e244398365193a002c4bb8cea827b21cc64d8871193221ac6498389027a31140058cea988b21cc64d855710e232644358977188a182c64e4ceb9936155c00680730c9a21ec43e8c7313022a4c3d98f3722563b8c3f987f9191e3c9464182b519d504f603381650279311664c8c930712326c00680730c9a311406b87af1dc63c9427084c308ca11ac86b8c9e9e4b324c6f582a118f611948064c459932324c1c48c9b188a466a15fc86b192600e41208873201200ac00582be988b0fbc27483db054e0b0c26242bf90e23264804836310e6326c435800d0c9601cc326800118da04f403380d5057e3c9454987b31e6e1a443478f3522563b8c3fb86130d4619d442b8c451cb53c9664c836319260e2464d8c9d2116182c1e983ef07da13a415382750576131215fc06706c6324c1c48c9b104a1f041d083a90782325c44e89f321163c9426282bf058a0a9c15b82749e4b138426f82a7057209d209ecc9919260e2403988250f8204f41e483d10c160e841d48c9d15f7325c4f9889c827b324c006864500e619344698c6918e20fbc1f28deb054231ec232846d193e2a343ea881b0e3a3a243f387f919061c1c66a813d15f3012c1ed4af79aee35bc6b48d611ab6380c6a48d431e4a3334008c6170002004257acaf5090a2bda3a0cafb08122be2071c62b0e82193a00ac01500fe038c13b5095848a012c170827b04e9421604080790d1d2a7e4778a9f12b5296e52d84691f0541e60b081cb086e045a83bcaad0e8e2752836c6c50f4a205a035c06700d60f22832c1c51d213efe1708fbe874b0e941d088649bbb00b46ee42d7805e091416b4bbd951a2ef2744c7f31d113a76100815d04651e8e1b28d848da31e8c3e586d11d263b8c55c406d82b600fc036405580a6015474e505593ae26144ec505381aa01ec0e1906ca0a310244c484c2954726245514f7580d201847ba854685af0b5c1654aa3801e2a8c4e944f589ea143c2a5504b898616bc2c748eb953e23aa824c00714cd40f62458c94a07717042e98232a07312341038ece9f0b0b847c25037839a151a818c03905410dde176837707951eae31087aaa04b01ec1b3817f031a02aa361c8f50d86003c55189508e371c6c3218720a02b0a0479f500f829e34ca791ca8f1e4540363ea8c9e9d3b3a742624fed992a0b848294537995214dc6d84feb829e36ba7f3c0db03d605e27f0c04f05413f5e7438c8e855b0ab41504c8790de321a7e7c3a705c60f2a7d7c3a70b0d36960ad8da49f5b21c471d4fa1924e24847a94f8d846e0c5a7c4c49119293e0e1c585070b193e061c5835111a93dfe0d190909ef708fc7ce4f6d8aca3cfa7b4c163098a134c08e4e0d836638347ad4f5f8e8e2ab479b409581760252657c85d0d6e18da619c7470d8a1ecc5568816802332bc0088c329eb706cc7434f578cd61a5a7a8c90912b53d3e8488df3038a1a443be8a349e97))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x3a4c63d84771ec24064215900a86573244034806100b60ca4195826b203210ac814441399321ffc6368c6910da3dc44aa43c38e8632a42868c851b26327a1e0c8b1192d075e64b87f319061fb464787f9129a01a4033805300c201bc4508613032e075c639813d1eb603ec0d9819f058e1c040ce83e1029e0d947f989250322050464a853b09220f4c64d838b071e0e248e48c9e83af25343f687f718da22840cb8613192e1fcc6418c8f0ff21ffc3f3806f18d21f0c41287c10e861ebc31081d701f606cc0cf836501ae035440b868f1a761a8c05f892110ae22745008a6b0322236c2b088890a1a0f020cfc7ed191e06cc3f98c8301f61fe464c8e851cda38e464d8191192a067c66a41d798da18843d78743192e1ffc4a6806f10f621f46348ff90dfa075c64c8e8500160b1c71d88711305075e3fb8c6d0c421ebc3a18c970ffe01bc63487c3104a1f0406b80d5102e1a3c69d86a30eb602fc490860f113a222453588da832f413c8448c9b21ee121421b8c730f5e18847fc413d98e6325c3e087bf027a406421b8c91115e20f209ec7ed191e31cc0d987f3190603ec3fc806700c221ec43e813d193e13e43d387a9193626042ff900902263d9a09ec0610fda323c3f98c8318e606cc7ec814f033a03ec64b87f9104a1f040cb88a10c260644291889d124a325466a8c9b0e8e04f20cbc7f300a61fe43f68c8f190631cc07d806700c206cc7ec814f02820a043ff87e70fee01a443d887d06e6065c4578c911ec625f4649860719aa326c3a3886f1c85065e030806f18da31a464c890f114e03c46488f3f2156255209ecc9b192e40843f98c8300a61fe43f68c8f01f6019c0a78141094226ac24d814905020674158855903661f9c3fb8a9700d2018402d8c6d18d631a46338011199a371c63788d310f621f400488250f8231c445090f70c26044c0c881970a26148c73681d712c2227464c8d7d1242035c0668f531afe41b46a08c851be213fc7d88d51078635646b08d691ade35d46bd823b01ca104c814826b081204f44eb47a980c2323c63981b31fb2067407d806709f21e9c45090f70c26044c0c88f671cda180464c47a789f2323c63981b301f6325c033806106e63d9c30088ab19311c0664b88250f8227cc458889c8c9b035464c901d0fda323c63980fb193a1fe4033805300c23e2c0498e45032240640ce8fd88b5b3f6c64c44bf8f821efc2168fb70c4a31ca23cc40908f2327a219c82d1929102e00580d7001e3262191cc9100e6003c4168c99192a0e8412283d1057f0fb4138429d801e21bc64c8389192509de64c83d3074203a64578c96810301cc3e187c1192a209c4968c9310ce32246ec402980e61f0c3e08029192a209c414882b105a324c6488c991936090401c802b02260e2415f8c7302c641f42d6826b193a0fb426f860b07a6376449688668053003432580730c9a21ec43e8029192208f401581130102324c437886d1936326413b8c9d2116182c13589830aca0fb426f829d192e0a2c07489ff1ef2280464781bb03661e8c0d78ff9193e2534671428b9932326c649828b07950a7664c8c9b19260e84769828b879e019c1c5838f0986327c4cb885084ef0204649886d193221bc64d882700523244089802b047a0034039800b152609dc64b83a1051509de0408c9310de002c549886d1932326c41380291922044c015823d001a01cc4f980e904ee0a2e122827105be3cdc3f98c83009612447c2427793e632646488113001a01cc3268c6d18d220943e0889d124e2484145826b07da09dc1c58c9f1ea61ecc771428b952610cc2158e5a84ef326400680730c9a31b463483d30c0a327c7a987b31dc503a641287c11fc502060148c91022600ac11e8073104a1f0401c8081001e32641c4828b053a0fb407480d707a2419c1d48afa81d300a4648823d005600e4040828b053a0fb4547800f19320e24089800d0c9601cc326800118da03a464b83a107a203543d98f3722e61a443fb8d8f191d03a61458081001e326441287c113e63f8c0148c910102003c64c838905162a3c11e802b00720a741f6886f00e60adc153832305420a0416f882d0226003432586450c9a185c1e983d1097e014c06a82cb180626ac3d98701191e40a47389085193e25b44e48485190609dc23b8c731a6603a463d8db319090c8e64c8113001a192c039864d18da31a441287c1048a0ae464b83d113e6035444e892712421ecc160cd3b0d1d0a76547800f19323244089800d0c9601cc7b18271090a091464b89f31fba0a74160894d0f66396c21b8ff885832a3c0068f36853b12140078c99071221bc006807301ae0f441f782a1054e12f415e902907b626a48ce428b8102003c64c838910de00e40148c91022600ac11e800d0c7a01cc3268c6f000631ac4128c9d053a0b042428421084e10dc63987a704e209143d480d70c221b641f9856f07de0a9c146828b057a0f6c0ab815d190631ec53989a9193e1fec27c8c8f035e152c289840b05ee0c8c190807900fe1eac64247a998e60034325864d152e1ebc40c894d1d651e9e639800f1932003432580730c9a0adc1f686d9152e40a43ca89a9021a1ebc37c42c1993a02040078c99071200a46488113005608f4039826b07da0b0436cc0d720d10b060148c91047a00e4040800f19320e2443780730056) (ReplayFast.packedGroup 6 0x26ac64a901d10ce326449180d71a751e9e4428c73086a1d1c1ac806100de0f940a78f5b0b96327440b88c31636326464f901f071618141e7453b98e610d403087ed191e1fcc641811f012e0d641e080fb06621d1c3fc87ff0fee01a4033805300de31b4634864b0c72188c4068141029e0a142e58d331e82205c64282871f210cc608f809706b21fcc64187ed191e1fe4033805300c2326c1e083310c9618e431f86230c4211f44068c73086203ec0a0828509ae3cfc24084a186ea327a1e0c7b30f4a1ebc3da8c9d190a31cc7c584ff085a15242ac8d328663002c64d87f70fda047c04b843d0fe6320c64787f90ffe2534034806700a601bc34b8885078231cc07d84350662327c58d8ee3001a18ec321873f06ea203463d846b1dca0502198cc9b086a185c198846908ca43842338653001a31ec3e5906c886b10c4216843511823272198cc8301f6326c1ac806900ce014c3e187c1066110f60008c8f18da19e46c743c18f5e01bc3a1881719360d64641806900ce014c3e187c1110a1a8c58d860f193e3a4c3ad8c7b0dfa365423380fb086a0cc619888c319320e2c30284c309d2135c1e9814119aa4542198cc9b00d2019c64e81b309f217fc6ff40df90f621f44588f04812f185c08f87ed191e1ffc3fb894d00d2019c037887b0f86209406f87430c421ebc348868f012e1dfc44a889303ae04f440b869b0662326c1e08ff90dfa155c3ad8c750c1e1f5438987d71112327c3298f31217e0e4c520904b0c0a255c64c43c199361ffc037874303ae205c08f861718da2c3c5e5866316363a4c3af8c9f18f6119c1e08a3519390f0664d907d023e1fb4647806900ce01bc0d9819f09f22f4c3008dfe86631ffc3d7806f0e86075c40b811f0a261fb4647894d00d2018463690f7204209141988c9906aa2c3c5e58bc91636186c64f8d95087a25b41368c9d0aca3e2c0d986011db50d563a1806900c21bf47548eb31d421d6c64e826d190a069c2b2832a86631d0c6368fc516322f4462983278c361bf20ebc06f01ae002c7428c9881bf047c3f98c830fda323c3ff894d00c201bc6368c690582037c06b800b1932442c7e28e8512163a5477886a50d25037e030894d0fda323c3f98c83023e0b0463987ff00de1f0c41281d701be413c83e8197102e326c64e8485146228bc53a8a6b14e23cc483b8a95110e294c437829d11f9037e030894d0fda323c3f98c83023e0b040eb8c7301f61fe43ff806700a601bc1938281050a3d6c6998141193a321401186910d1e025c3bf88950661008e3f980530ff2185c00087ed191e320c63980fb00ce0a140a08149089a01841408d33190a046c34d811f0ffe1f9c3fb806f18de234c43d8c6710fa31ac6368c6918e2192c31c864908fa203440b8c9b0f9631ec69880df050e091425089631ca635e46b88d6b1ac6006c0118bfa850f1f04143432780c225343f68c8f0fe6320c08f82c103ae31cc07d85130ff21ffc034806700a61f0c3e083270282053c26b8f5b1a6632141aa864b0c72188c7a08c9510ca21a443c4355993a01bc348868f012e1dfc44a8a350ebe278c6198c9f0902326a193c061129a1fb464787f31906047c16081d718e6144c3fc87ff00de0d54348868f012e1dfc44a83c11d2e0c9c0d98c9d066328d43af8c3320da326c006863b10190c9e3308c8f18e603ec7ec8327033a064428f8331193a28d43af89e313d241b464f881306390f06030894d0fda323c3f98c83023e0b046398513190a068c69985590781144e0898351093742e464c43c1990a1a6c08f87f319061fb464787ff00de0cac1aa86910d1e025c307877f111627cc62a8a3486ab01a403087c10c9618e4311880d1e82326c143c28719290cae64e8f8b1b6d0b0663987b30f4a06d464e8c8506aa3e2c0cb8f5d1eb5075e6368c691de231cc08f87ed191e1fe43f9806f03ae0cac00686490c760b047fd869111263a52195c06f023e31cc0eb8c6d18d23bc43f98c830fda323c3ff87f700c2207c69d87cd0d561a3c642862308fa28f469981132029075e3f68c8f0ffe1fdc4a68c6d18d2413c83e81971a76326c64e8693090a025c72d877e823f1ffc3fb806f192e047c64e82c70e020f0464c892101ae035472d87b3027a31cc0eb907d12de326a0ebc06f0fee1ffc08f8c9d0782325c3f6870112420b1c64c80d701aa31b43d9813d18d23bc44928c95191e1fe43f982c11a76075c23e868e8583320c63980fb00c201bc32487470d1e326c32c8cd5201e32120ebc06f0fee1ffc08f8c9d0782325c3f6870112420b1c64c80d701aa31b43d9813d18e6396c6348ef10fe6320c647806900c21d1440f8d3b0f9a1a3c642883b147a34cc1408f62827b31b463487430c420b0208fcc970fe6320c3f68c8f0ff21ffc3fb894d00ce014c030806f18da31a441287c103ae0dcc33c83c1027a1d0c1958621115622bc45287af1932324434b80d71a76205c34d89211636183c44b8c9f1d261d6c3e88a0109f20e2c3008c7b0dfa10e409080fb036616c42ac855d02921634098811e8657075c1e0813d0fda325c33c8373191e1ffc030806f104a1f0406a80d3036e326448788a3114e225c6488a0114e2104c649832b12aa003c64d842b1eda0f0a195cc91192608dc06a8c9901a61d0c3ff806900c2016c03781cf072e327c1958e1d190a))) ((.seq (ReplayFast.packedGroup 6 0x1bc6718f471032327c5498a9b12ce327426181b309f22ee204bc29b00460184037887b10fa320c1aa833b193e025c0ff8ce31e8e047e4c08ca2812f0a6c04b811f192d0d56011806f15261bac40c80d7043e326404b82c6867731cc64e8f5b036617fc27c8f6485373244011806900ce01bc3a190330016338c40c8ee31f7a327c54c8a9b193a259c27c8c9909860e2c2d782558b1a08fe0f887d118f1047e648802300de21ec43e87c10f7e22bc7fa883d21ee075c07bce131301025e6488023012e03dc54988c922be1bac0058f3681ef320c63980fb00ce014c03087c30f82327428f8f5b036615640a7854719aa05043058c95092a459464c40979922008c034806700de1d0c819800b19c620647de8c9f15322a6c64e89671932147c26185710f45008e03787f70fda1fcc3ff87f9191e320c08f802301aa034c1ab8c9901ee326c04b83550e8608fc248825505361ebc40b833b0546324464f8b13090232742b885ff1b710cee08f823f048a1ffc3f68c8f0046034c1ab80d5193203dc04b87f30ff2326c1aa8c830922095414d87430fee2534033806f102e0a8c64f84811a9a135c41b88391b5e3fe2151cc9918da31a42178f5285371d0c64d806900ce014c030805b00de1914415886d10e225248508fef19220adc16f84df046e09143d782cf0992205c14d8f2484ab1fcc3fc87ed191e008c07b8c9b06aa1d0c06a8c99129a155c19d82550c961ebc7fc425581ee326c011809701aa326412088c31939090621584bf192108fe3f987f90fda323c01180f719360d543a1809701aa326408f809306ae1ffc4a6806900ce01bc3e187c1192a295c4158915030226cc4328413039e18e464f83bf21c208fc26484c70aae0cec21f8ff90f62327211fcc93190601a4033805300b631bc0018c6718d61f0427084d709ce0a8415181410286090411f82370212042c2298c9104aa39bc453852886ab035464c8c8300ce014c63980fb067637ec0a78cd50282125452b433b8aae10c421691211939025e07b8c9b0046035464c87f319061fb464787f900ce01bc71c8c950922025c639907d05b5025e04b80f70046035464c811f06ae034c3ff87f700c2016c0378c6d18d21f0c41287430f6238f4589881710da3244649823709260efc1cb83319ea61f6451d909d1e61025e07b8c9b0fe6320c01180d5193201bc71c8c95092231a400080531b22047c3f68c8f0ff21ffc3f387f700ce31b464e908b1f1606dc16d8743012e18944388ec10c9d0b6e6418c731fd637ea07bc02301aa326406987f300021ffc3f387f700a601bc6368c690e8e003c07b8e791c763b046c886890c9d03de01180d5193240743a3811f0fe6320c4a6868d01521a2c46188bf0c9a32746488f8b012e10dc7594097993a035464c835701a601a40308f410aca0f0a011c11f0fda323c3ff87f7129a01a4030806f012e0d6421e83310e8e008c31087af20661a5c44283c105b603dc37e8ea106963d04122856506aa0cec1158ee2869740841a5433b993a3e2c037832b0a8e32141188eaa81ef047c4a687ff012e0cc401187f70fda10f4310806f0f5e1a5c16d8c9d1f160f0444290330e8e0d643f98c83191e1fe407d81b301ee36544b8833b0a8e14341188c9f1636205a19dc359191e01a403085610aca06441368f4106760d2e80e88d081ef32740d98f8b01ee0d2c2ac832b0a8e3214118875b20d90b6e44287af0e8e01bc461896d19320b6c6ca43c1910a40cc3d7874700de25d475984371b2a32744618c9905b7035c40b82878d4603663ad860e80470cc43a38097023e1fb464787f90ffe1fcc033805318e60f0406c864b08fa008c24284371c56275464e8c95135636bc16d844c8047025c06c86870c4618e432583c10fda323c3f98c8318e603ec1988747023e0d643fc87ff0fee01a4030806f18da31a43d388c31932035c40b87a91a6632147c8828700463d023d4cc8300d2019c02980610f861f040a7828102823d044d5907e8f4f192c6418c7301f6019c0298061193a43d47ad8f2b13a903666398331023e025c1ac87f319061fb4647806101b21ecc3d287b5193a321421d8f5b0ab20caa21dc4850f4d03661e087ed191e1fcc6418c7301f60cc43fb811f012e10f43fc806700a601bc34b80d902820b6c21d84851c56113464e87a7886e14ee64888732325113664a88c31182326480f8f8488771fcc02987f90fda323c6418c7301f6019c06c8141029e025c44283310e8e047c1ac87ff0fee01840378c6d18d2172c7ad88171a76327458d88c31192327c29d8c9881b3025c44283c10fda323c3f98c8318e603ec1988747023e0d643fc87ff0fce1fdc033805300c201bc6368c6913560ff464c80d7102e34ec3518b1b0c1e327c3e5900b090a10ec464853b029203642268d6307ee35ac7298d791ae114ee0348061050a135c7a08c951246417221dcc73193a3e2c70643fd90f621f446188bf152a10ec4be40d9910a320c63980fb0e8e019c0298c6d18d631a46338011199a31bc43d887d18e21a8c58d860f0f9631ec80580d9090a35747018d491a863c9c64c88c3117e25f21fbc8d310f621f40048e5707ee0ff44b143c18fda323c3f98c8318e603ec19887470fee047c04b843d06b21fe43ff806700a601840378c6d18d21f0c3e083c10a761a5c3d3814119aa) ((.seq (ReplayFast.packedGroup 6 0x15648488fd918f6320c4d487370e761c3c39541b5904a1f0428f8523192e440c33f88968353025c64d8a970e8e008c03780f71932035c3b680810f5e039c6398c851036327408381bb00c231b463481a9020a3ec428f8601192e3e8464f41a998e6326464d81070e8e15642b790911fb231ec6418ea31d32406c64f83a90c020e2c1e740f7812e326c64e8107010206ec3a38a97004601a4033805300c231bc0018c6718d61f0c80e800f01ee243c48a891d192e147c08285590aca15a42b687af1e8231cc01287a5117e261c6428f85048a3a4413a834505a20a4c11b82f30895041e089837321ed03de04b8c9b010232740dd8747152e008c07b81051cda147c4558c96820b327403785490a8e13fc118876d190903de04b8c9b001e40740408c9d03762a5c011806900c221f400485590aca03dc64b87af1e82147c7ec8c8313521e5c45f8987140e3f146258a8081ef020464e81bb020a15942ac806105d6025c64d800f0e8e2a5c011806100de229c07b81d72316256c1ce876d103631cc7ec86ab190a320c4c39091135230fc6258c3918f63e5c80988fe820b156404b8c9b001e020464e81bb0e8e2a5c011806100de324c08288a703ae462c3b68c731fb232146419091135231ec4c789d6820b156404b8c9b010232740dd874700c221ec43e87af12fa3f648208c82812f02043d781050352003c80e8a99012e32440898081004601a4033806118e606d408385590502134c79f8f411926106464b82c7121e327414d8547099a3de428c84b315010a6e03785ff078e3b9a083c08118e606d408281a9001e1d1c54c80970046019c030806f10f621f46368c691fb245bc08c8c83020e26a439b873b0c6a18b43d28c8501ce036c63d87031d32327c283829b10361c3c3e989df0d3e25f450a890b144e1ef46328fc4853704140d4901d012e3244089808100d20184118835503ae1ecc64b8c9d067615120d4c08100ce01840d4873f0d9a1d0c63d8c8318e610fc07d81b51eb106a600581051532008c79b8081020a2a64005802300de1db464281a91036025c6488113193a13fc0988c7b082607b43d7818798f6018402d8c73212204ec4724131993a1f543eb8c9f077e0dbc2ff858d0b621512082c0971922044c040806900ce0184637887b0006319c43e8c6b19321ecc3d287af0f6a32744be8c8518e613fc30585451ece15642b2856f0ae203ec081810521223a447fe8f3f04da320c0098c7b192604c42628445051626d42de82c5095504c654b89a910de263c4ef40978102008c030806f012e2a5c3a381311932035c3b6881b190a1ecc3d787b5193a31cc27f83650c1615142d88559212231ec3ea87d7193e259c7c14131812e0204011806f026205163a38a970f2e1e9431188bf21ee2fac6208c471036442c7e286ab0c1e1a547428e94826322fc54b8747004601bc069876d190a206c06a887300ce31b4634918b1f8a2544639891b121636743558c9f0d3e141c0f887c71bba036c63d40f790e23a0a04bc0970226002c040806900ce0184037887b10fa1ecc3d287af0c461ed464e8c8518e6260427f8a2b1932182c2a28f670ab215c407d90911ffa130c6418c7b12ce0b3464f4097810201a443d887d0f661ebc23e87b5193a26048048a2b2326241446688af193220a46498c970712182c7a48c950ade09da040c02300de02040898c91012e326c14d88cd001621ec43e8ff501ee4022040c02300d2014c030806f18da31a40408c9b152e1d1c7a3882301ae08c41138c99203a003c04b8c9106aa075c73c8fc52216325c48d891d121636747a08f91193e168416f8c8507363e1428389ab0b1a400c4eb4097804601bc7a380d301ae326445f862321ee075c7e2869117b23a52040c02300d2019c029806100de025c1ac8f4701020f0463d84810b5e134c26b84df085e0034324863b0d9a1d0c6418c731bf603ec4068f5b1fb203d408d8141028a3274642818702622a4c464842d103a1a3c34882370f9a1f143af827510ae28d412289f31d2a3fea217cce310323b8c64f8a9315322a6c4b381f5193a3d3464c43c18102008c03783591e8e01a4033873f0862338c40c8571193e2a6c4b384c28103008c03783591e8e025c034806707823264217848118f61cfc2188ce3103215bc64f8a9b0716130c1e790d301024382240c02300de3d1c034843f19c6206464f8a9b1b8110fe0348067001a18ec32186cd1906203424084c9193e11ac1ba442f878232641ac80970046018403787c30f7e16bc2b884df1e7e324c217843118f6119c2378c9f19c600347f244318e7e338c40c8ee3193e2a4c54d87cb193a321427c8cea885f10c439f8ce310323b8c64f8a9315361f5c21744319e8e31ec2168ce310323b8c64f8a93153607d4217cf4d193910b664988d310f61f0c3df800d0c8622b21e0c02300de0d647a3806900ce21ec43e8a9910321cfc36687430d7631ec641897f0922104c1e084c8882711ac20c43c198e601a403084d309be3d6c7a08c9d1e5e325a1acc097004601bc6368c6901ae034c005823117fa2f6c5f58c99152e1d1c80e882306aa075c8858fc50d56246c4858e951f22183c349435581ae32640348061118622ac64e8c971e3a0cee2b28f40812f324404b80d70016326445f90f6812f025c366829b18e63244011806900ce) (ReplayFast.packedGroup 6 0x321464f846f08d61f3c6498851103a23ec19dc8e71de10a6e64c82f1193a182c04b873f1dc61f2c3ea8c85193e39cc8ab4231812e2a6454b8a9b15262a3464c8c9b193a327c1788e2d0ade13a46d88dad1b82321463986d118f5054634686c5209e008c0a88231129e2a5c3ff8a9b15262a3464d800b193a327c1788ee3085638b464885ab12ce10bc8688f4c84630b1c0a8904f0d1a1a2c34180af0d8a08c414d882310322d740058b6b1c563254171833b193a07c46398ff91fd240cc5ab88d106aa21bc14e8c930db208dc1f78359073a2d2c08689a913b640a43899044873b323c4ff878a86b300246368c710e962d1c3a9875086ab0cec362904f0d1a0b1c14d881916ba08c4057800b0d1632740f88c7320662d5c4688fe9163a3fe45b588230d0621ec30b8c7113a6275438989a90db604343a989ff16961e2a19dc151058e1b14827868d053620640058b6b1c563254171916d0462008c05788c11162232464b901f048a0c8c83b89ab1352320c025894107e216b450e815700820b5a191c86f053a324c11b8322858f12142ab8c9a85371fcc64187ed191e25343fc823102a21b14346904f00461a2c0578ff9005a07c421a80fb02aa327472d8c9b1182232464b8e2b203e0bb464a824500961bcc721886f053a3ccc649423182a2413c346868b0d8a230c5cd8b65193a20640f8894d1ff10546827868d0d161a1434180af0d8a21ec30b8c7119322a6476588c31922327480c81f108563fe47f48c9b152a41044a68f47001e043441181cd163a274c5a581f916ce1c4c36d87530f9e1e2c64f8b6f14de13e430189550a960e6c7be402381a60354011881915323262083c6c71f2501be04b806f1922041c11588cd201101be0008097209e008c0378c6d18d2054454987b3030e208c06b800b081632647188d45090a230c355890f1236242c7c8821f0d1e1a4c310861318e619d421b8a90843f185c44f8c8482a3185c04b904f0046019c029805b00de21ec64e9019085610dc64d8c73152e1ebc310881910463acc7f480d7044e087c2688c99152a410400789ab190626fc0a0871302a231ec63a86d70f9e45dc099422b812e413c011806900de188c0838a2b1932035c0c38c9d03e231cc3d7881919c63b8c7a38a9b193e326c1c584bf12ce422c4148c9504ee16ac11f8f4c83e310d421d8c9a830f2a4c79b410792f2406204bc02300d20184037861718da31a40408c8f012e32740eb818719362a5c08381f119324074007829b01a608c411582c7193e1e5c27c88230a8a15941758f410c4622fc75290b90d1e254c4a8866717ca2c444858f911d8d0bae64b88ab22290b3664d887b10fa32444be8f3f0d82324a14dc081191e061c8b98c9a830f0204647818722e60a6c0c38081191e07c464c901d012e327408381d700d2019c0308231044e08ac1638c9f09f215142d885590ae216342668c07072612447f78c830c6a464464042c783ae008c54b806f0102323c3cb8823046207c464c800f203a025c64e810700d201846368c690f9e36741518c851f8a19c458a88bf06750a6e0408c8f030e07c464c8a9703ae008c03781ed193e104c63d87971f1d07c606b917283db438c87089c71fa9061e0eb80970102323c011806f0c2e002c0c38e4703da327c0f8846921c2119485f896706de194c3258c911932044c06a86770f2e220434b866b11a107c604b8c9d00de020464781d70016061c0f68c9f0bfe008c7238c8500d2019c26185af0f2e20647718a9903e23e0c64c41ed951a362a0c3c00b03ae0204647802300de31ec0c38467193e1e5c671418798f6002c0eb8097193a0204647806900ce01bc0c38a8d15322a6c64f8c99098613e41c583650b5e15c42a2858d0f4207d4771418798f6075c0408c8f004601bc40c87950f221db43cd8c8503da061a0ebc097193a01a4030887b10fa0034324863b0c861d1c39f8743193631ec4c0843f0376328c27084e909be10b408982371e7e09d43df87c1108a08dc034805b145622bc64c8c97143a182c12282a1079e03de61b8ffa812f0204647802300d2018402d806f001231b46388a930f3227d404b80f71932035c7a38f370f2a20747008c9b001a1924321873f0dd61bb450e8c7b02261e34240874b09c2137c0dd842d046e3cfc79288c917ae1a3c3aa8750837711ac23384a081ef020464789f50f322a4c011806900a601840378c6d18d21f043df82c71186144c85c80f719361d1c7a3901d001e208c06b8231044e091483d8e311a8a38e47a086ab10ea246c48e8d9d0b420b7c7c8869f193e0b2c64287b70a0e0e6c2c889ab0b722a1a07bc0971186020464789f50f322a4c011805b00de03dc06b8f370f2a207470086490e7e31cc376868f18f61e343aa84810826321426a81a983da239207bc8c3191e27d43cc8a93004601bc43d800918da31a407b800b17fa102c613874722163f1451a882310ea246c6ce8c23020b3e444f540f79186323c4fa879915263cdc3ca881d1c02003432486ed1c621a3c3c686ab11121d5430740978102323c3cc802300d2018403780d501a632647a3912b058e326c39f86eb0d760d5c63d82450902104c26f842d046e09d2040c0810f66025c64d8747152e0204011806100de32740dd810701ee326406b876d103632143cb87af0aa631cc0d481b5020a))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x7c421084270b8a17042a590c1089213cc27f8195080e2d1c0ec816c806f1a3434180af0d8a054404b831500162dac3a3916d152e0c4c64e803703fe26a41028c97115622bc64c8c910c22028479f8c9301ba21bc2b789d7087e262464f4205862a002c362868d03fe10043f989a9006e2d2c1898c9d152e1d1c5b58b7716ba02bc469887d00122d7c28f8a0715022a1c3db8b73000e29148178a4b1236275c43988d083ff0c5401b8b4b062632740e6800b22da054404b8c8303fe08146398fd901f606741108c970126147c0c84221839a45b46418fd905020f840ff8157015e22ac45790211932324417082db0c22393a102c3151906055c01b8b4b021a0c4c64e81cd001645b45ae8151012e1a3434180af0d8a2c8c8198ea106960b84025809911562d7c64c861101423cfc649886f01ba15bc13c86d90082287206ecc93193a07340058a970e8e31b463488250f822c546c08f79190a327c44b87cf239223ec4908ef281430c541898c9d115632643088b5f039a054404b8683015e20943e0856507da3de41bb8b63112d02661708c9d192e09147a080930a3e09f42b2834d067e3ae41848548806f323c05080dd228a0024346831500161d1c54b86c5191e1fb441180af02a2025c8b68313014240cc5ab8b5d06960b840fe8c9f0f9e21ec64e8c8509fe27b44af8d2b199634943458cbb0d0a01ec65b8cc919b61f5463d81f9039a31b463487c30f821efc0ab804b19ce33bc01b82210c2233d464c800f05d6343c6ce82451e8232ac67f8d0304f6324c14c8cf6806f012c0ab807b05c232740e68db10ac615542b28279046602ac7df8f41006e081404c41fd993a07343018d810aca15bc7a082eb1c5a326206ec31501422c8c346800b0e8e2a5c3628c8f0fda208c34586830f1e0d6437e40a1862a1a340058747152e1b1464787ed104607e41898c9d039a45b45ae8151012e1a0c0578c6f00060004633887d18d600246368c7118e605841b08c8302021e3c3c3874b168e2dbc4ff8751192e1f2c3e78c7b193e180c27c8d811ece158c2d8856b0ab215b406280fd046645bc0fe820501ba030417983851b561644050837b06810d86346831500161d1c54b86c5191e1fb44118b6b0d06234c6348c7113522cf41b0878f0e6e1cec3a5872b166a1c3c3844361862a0c4c64e800b0e8e2dac4d483fd1932184463981610d1a2a5c36287ed104607e40e6916d02a202bc58f8e4d1ece08d427c84ff1e8a327c77c8c8486270c540058a9722da1d1c0a880970d1a1a0c05786c5001231b463888c3116223245b88c99192e32441768313191e27d43f6878b0f0e208c3a58b470ea21d5c3e78a37193e25b430486ed1caa406a189c0af02a2025c18a800b22da232464888b1192e0c8c4618c99203e2a5c3a38b6b16ee2d2c1898c8313521fcc80d89d51f2a2d6c5098553126a18b439b4313815e054404b83150016230c46488b1192e0c4c0d68b4b22da1a343458b3d1fb204345918ea8862706b46488c9905da45b409283e105023ae4833831304d50c560a880970d1a1a2c34180af0d8a08c42258c83062a230c45888c91932325c64882ed005e0d84049839d021a0e943a18ee30926327c1c5840b09d20f4422c901f0c0a326a205cc99012e08c42258c83192200bc04983a50e863b8c2498c9f071620641768c6d18d2418c1e883ed1e823cfc64a905d1926248c4138ef10d4e102a249c711190a01ec0d280ab024a10ba205c3a50e863b8c648802f0462112c64180970816120464f8711085e069464244819932287464882ed012e31b463487c30f7e418c1e883ed1e823cfc82e8c930e8a2152205cc99143a324417683e105020f4479f906310ed0e96648802f19320bb4118844b1906025c3e187c118e606c4743812507c20a042698eb91eaa3d041358f3f190a32541898c93104e0f4483183a5193e18ec388439d8d8a08c42258c8322e61e548958c9b18e60034038863b0c861cfc0d88e87101a31ec26981bb09910d862258c8f13ea1fb43ca91ca862b1b1434681510462112c641868b0d0a1a0c057887b10fa0e7476588ab1922325c017840b1936260c1778159062a323c3f68819001a18ec39f86bb101a31ec7a0841309be132218acc91005e3274118844b1906025c0db851f01260c547ec879506c1112e36687f310310d8664e81b708963f6218ac51f036e00bc092855905020d842a4831504d5112e64e81b704621d0c1e188190ac21fe44a690f088171a14341868b0d1a0e747658c91005e22ac64b8c9d02a202bc3628f47203a39c48b98f8b05c23d046418c8f0aca0a040db83c31fb10e7664e86c502a208c404b868d0d161a0c0578c99073a3d1c3a3916d1ce245cc4a68ee31906323c0db840b086210fc64f87cf0fba10bc64281250ab2061427f9025195110fe64e81b722da32643008db91c5a156417182ed211e3242218cc9d036e15bc1f0842f193e18046c0442f9fb221ec30b87d50f9e31ec6428c7502a6368437e440b9932327430583c70ade36c46dc8c850f9e327a1e3cc9905e2182c8cd8e2d071e0e241e0d1c9193d0e7664c8c9d012e20943e08c9b0c160bc414d8c7b02be0d541e5919b1c5a0e3c1c48c9f1a3a324c4288ed30752414464b88970ae227fc7bc81b7191d0d5664d815f193a08c46368c690ade13a46d88dc10986) ((.seq (ReplayFast.packedGroup 6 0x31bc0018c6718d620943e085450a960b1c0f88421084e2dbc2878c871fd23fe4639909b112e324c58f8c8316c60e2411b8157040e129c1bb8efd07ca01e403d8b2f2046321205dc8b1193a07344558c99115e32441768037194217bc06a8013191e1a343458683015e13e47168d810a960fac16381f116de3fa4639909b108e465a050cc97115632644578c9105da00bc4588c9d006e32842f780d5114a004c6478683015e31bc0018c6b104a1f040508c9f09f20e2c71685ab07e60fb405d8d811e7e09ac136854f014e324c11d8a03083a143c18e886f112e038c4c881f58b2a15dc2ba8e7a8177325c4558c99115e324417680d51162327401b8ca10bde028464f8e2d07c616ac00488a510f613e44f78747005e004c647868d0d161a1434180af0d8a0b1c0f8842b0842109c6398fe91ff21b8464180bb190a450c36b8c7b02a607ac3e281f50f9a291c7a68de70e2a08866418c99193e0e2c65088d310fa1f0c41287c10f7e324c437899113b2214442980e3135e26e448080410c6a2be44f841eba31e20820ecc5b30b6a0502071cc931932327c1c587c30f7e214442988750c52240205dcc9905da035464e85ef193e38b41f985ab071613e464b8c6f000631ac41287c100f6071c653831d09ea152c11b8a031926225c05d8c7b03d613ec6f3845d1cf502ee437800118d2038c544804d195d02863a388b1193a00dc65088ab193217bc4578c910d1a1a2c362887b0c2e399c75e87cf190a31d46d8843900ef07c46394013806e32843468683015e1b140508013193a06dc28c8077192e22ac4578c99192217bc17680bb0ade151c2a5842b09f213fc0ec8c9a817732746508c990bde035464b887d001220943e083791c5a0f247f98c9f071e0e2444b8bdf10a247246498da9132e10b43c08ce280ef00dc6508013193a14640db868d0d161a1434180af017632647658c91005e01dc2f682ef0856151c2b2857121423cfc7a08419042639a42654213a086406c81584cc80ef1a14341868b0d1a02ec64c8ecb192200bc4558093006e32840098c9d0a3206dc05080af0d8a326c3a38fd11566085440b8f3500ee084c2f28c9f0f9e321465485651e7e05460a88c928427326464d800f1566324464e8ca118da31a42a3856504263cfc1d983b7192632544aa8ffb11be23c4318869e80ef326c3a382c703e23e6c7fc872f00ed084e64d800f0e8e324465087c30f8217842b2856d0b820cf44d782451f363254242886710c63cfc49c82058c6a3fba05dc0371942004c64e8519036e0284346868b015e1b1406a85ef074602ec64d811f05da08141bc83d5129608361c4838b078108168b68c9d036e0f742b78eb90a9601ec27c81d9990a43f464f411f993a324481988bf18e607c42a38ed70ade46a41c783ce817700dc65083a3002632742f780d5012614640db868d0d1602bc17880bb1922047c45788bf06ba3ee476b8c730ade0fbc1fa82c70a960d0448284ff06060bfc6498deb191502ee17880d5012606dc346868b0d0a1a0c057802f0856151c76b85550aca15b476588ab1d7209ac18283408027028401b8ca10d1a1a2c05786c5118622c44648c99192e324417683a3012614bc0178013036206946398c850e861c4464f838b1f0217a42ee83ef07ea13a482b8c950176326c8008ded190618cc06e88271df639a463d817182be131a06ecc73192232641768c931e3608dc1638deb191502ee6398f5f1d52406c03bc77b0219004e4648c91005e00dc65088b1192e230c64c83a305da0354050868d015e1b1400985e90bea327c64d8ebd0f9e321403d8eb907ba0f441c783892391004e4648c91005e00dc65088b1192e14bc04988c319320e8c17680d501421a3434580af0d8a31bc0018c6718d641bc1e5824b049a09142ee83dd07d20fb41fa8eb9068201e403b807b060a0bcc17a8013190a09ac8278711193e05c42e285c101ba11242bc8b4f1cde030421280bb07be011c256417198de000c6338c6b041a084c06040dd858e32840018c670b8a17040c98191089243042148074814300dc65080af18de000c6338c6b01a62d2c0d682010142327446188b11192326464b8c9105da17ec1d180930a5e00bc83783cb049a17741ee83e90b8a3ae40c981d909e201e403d8b4702e205b2050c037194208040d68b4b01a61a3434580af16e214642f880a116be024c06e88bf16ae32641d1811f040a0b1c0f89193218201cc0c883e90911081604981ad01a6151c76b85550ada15bc0328eb906820c041e7411f90f621f43a38743209e047a06ec0a1012600dc6508519035a2d2c648802f01ba1b343a1904f190607fe6f08c7281bb32440178b7116ba02845af80af11a2024c01b8ca10be2146410081ad1696034c346868b0d0a03742a385630aaa15642b085651d7239840c98f3f00f62c7c5a38c85032a0584591811704662c740fc876a832b324c43d887d1ff215f44c18c7b1d3a079464f8151931225ca06ecb7116ba02845af80af11a232440498037194217c428c8201035a2d2c346868b000221f463882c703e210ac8608ff919361ba40c88f9b203617445b490b08143002401b8ca110fa2d2c5b88da90be2146410081ad01a61a343458683015e31bc0018c6b104a1f0464b88ab115e225c64c8c9116c60bb41e58ed70bba15bc1f4904f058e) (ReplayFast.packedGroup 6 0x326406a832305da00dc65083a3021e1d1c637800318ce31ac1e585ab07da023c4d7907720aa121478d8e551c6609ac1368c93203608f411d824b131226446418c9f09320e2c6fa8e6e811f232464888c319320bb401b8ca100f20e8c06a80af07960fd41f683f10bba16ac05d916d06462ab445d88b1021e1d1c0098c8f0d1a1a2c3628c6f0006319c635808f1906406c3f48e011caa09144118b7116b60b1c1388fbb05a625044e98313047a103402280c7084639bc51b844f0a621722047c8c91922230c64c82ed006e328403c83a301aa02bc1e583ed0bba02ec8b68323155a043c3a38013191e1a343418c6f00060004633887d18d631b46348c71028e170c2e089fd0a4a023c2958f1b1caa38cc1358c93203608f411d8e6f0aea327c1ba91c9190e18a4473896d1e4231cc0808786811f004c64780371942232464888c319320bb403c83a301aa02bc1e585dd0176051c2e089fd1b3e16ac8b68323155a22ec08787470d1a0b1c4e9808f146e055c0638c32828f081c10b8f5e811f043c05d80791192324401b8ca1118632641d182ed01aa02bc1e583f11fda1d1c55682c7191a45b419189d307ca17742d588bb0026323c346868b0d8a14f420b89fd146e031c61988230432170c0a38429011d031e43d800914a2327c1c590030a1216343e889ea811f232464888c319320bb401b8ca100f20e8c06a80af07960fac05d916d0026323c346868318de000c0008c6710fa31ac0048c6d18e22c8c0e4810104661e1c3c487eb0fc62d1c3a889e3193e079c7ce808f1d6a011c06341478e8e1b1443d861718e63fe47f484d102820134327871718ea278c3ae89e9193e30cc1c59003108e1632087c0bb22da1d1c03c8013191e00dc650868d0d1602bc43d861700122dac86d8b8f021e320c0ac8147118623245d58aad18663d7c64c80a10fde0e8c2fa82f10bba0fb427485c303b638544fe852506120b1c21a8a371fd22ea43ae91ad13d50c266488c6f0006319c63584cd1c6609ac2238f28828f2e3c86d8b9522da02bc64e85170bda11040a38c9911a203541d182f11dae2dfc0e8903318e5051e2f6868d0d161a1434180af1d960c0464885650ae20bbc79f84190999043e05d8b8f00f22e545b587470026323c346868b015e1b143e087bf0fd238047e88f5f139a27444688b7f107d02ee03c8013191e00dc650868d0d1602bc3628c6f0006319c6358c9b0176327446188c91932028464883a30bea0bc42ee83e107da13a401781470a62284450981db0612320c3668e0102ca0c4c21a8b23039238cc135826d2322046411e824b021d0c4e63986e11ff10c2664d8ca11a52123482785c1040e20620edcca10fde1fa44214147817632744648c91005e02bc01b8ca100f2326c46180a109d20f941f885dd19320bc42fa83a301aa22c40098c8f0d1a1a2c34186c518de234c001887d0626413c1638425086a107c18487ef0fd21fac641848d02b23c647f689bb0692170480084470a4a16240a384d11ff1051e6418159194212343e187c119aa051c43381db126602fc0038584862713a41f68c9b19320bc42fa83a31922323c3e187c11caa3d8c6948c951926320c31988270d9a426c327886318e60104247816300aa0f6a184c0130d06323c346878b015e00dc6508079193602ec64e88c3014213a41f88c9905e20e8c4648c910d161b1482782c7086a31cc7f4909b228e320c0ac8f191fda400464f8aa119c60d6441140bb993601e40098c8f006e3284346868b0d0602bc36285ed060602ec82781f10856090413c8c7309a2324403988711052426c0508c9519060f942748cd509160564103821712d20bfe6718c9e817700dc03c8303193632842f68013191e1a3434180af01760c0464c80a105e213a46948c830fd2426c3c38c73005a0bfa181cca10a2e21f40048a19111e282a180c68d0d161a143418ecb118632441af8d87039a456464f40bb993600dc65085ed00f2145c0098c8f0d1a1a2c3428683015e21f400485650ade15c40508ecb1156230c6488a0b005e0bbc79f8d290832320c261909b02c631ca050cc9901aa0bc47dc4079806e32840578c97116222ac4578c9d1932324406a85ef05da01e42b785711c5a0f247e78c9f071e0e2464a885117be324c8e48827132e31ec64d824102be130a03ccc97115632644578c9105da22c464e8037194217bc06a80130d1a1a2c34180af0d8a21ec43e8079193610ac4c180bb001a190c3668a1d190602841e440bb993a326c2158c9905da00bc2f780d5192e323c41287c101760bac17f83791c5a3fcc64f889719c6146c81b42ff99360f842748d2919061b843738c7302c63822175cc9b1932325c41287c10fde1fa43bc8c830dda225c694848d02b21b947f984d700aa050205dcc9d193610ac64c82ed0bde035464b8c8f104a1f047fc81d10a8e280c44b87871fe61fa41bb8c83014313a46944079992e22bc648802f1162327401b8ca1115632642f780d50026323c346868b0d0a1a0c05786c518da31a441287c10e8e028405d8c9f154a01e45b684ff190a1f3c41187670ede1dcc44b8b6306ee0fb413c8f3f0533324c8e488e711f63c8213cc2c703e23fe203ccc970e8e028405d8c9f154a2dac4588c9d039a22ac64c88af19220bb401b8ca10bde03544528013191e1a343458683015e))))) ((.seq (ReplayFast.packedGroup 6 0x152c0cb8779164101e68b690f7190a13fc03d83710c2e157c2b28dc901b631cc31084390d3202c43288f3f239101de01b8c97002620943e0866b113243ec1b891230f2e1b1427c85e500ee01e42a7854b032e07348944079802643dc11f866b0f2e1b146368c690b6217842b78079011e3264885800f1b120e6c3a28a5d0d56087c2c6869916ce43d44e9408f81aa0bb47f98f0080f31e5c3628b6b172e076c40c40778bca448c3cb86c51936422c8498d850ae234a46418e0102ca446201bc013224600dc64d908b212617b403b8c9900f2327c1df84f91b0e0dbc2d8825480f3326c3ea87cf18f632140af841309fe071c6ff4077993617b41b880d507460d8464f87d50f9e31ec642815f09fe071c6ff84131dad00de00991230f2e1b1487b8037193203541d185ef06ee17742b78077058e10dc0cb8c730dc2320c25385c1040e085c40c407786be361c1bd8c9e806f004c89187970d8a31b4634800f00ee00dc5a58b4d1c7501de007801321ee0dc43628c6d18d20dec0a887cf046e321403d84ff00ee38ec7408eb70be2388c18b4077802643dc0a88237001e0dc406a83a3173a17bc5c68359071212147894037802643dc1b887970d8a327c2f2803701aa0e8c1768b6507160d84700881907aa0b1c64187ef0bba3baa01bcc9f0bca13e4007801321ee0dc489187970d8a31bc43d8c6710fa31ac0048c6d18d21f0c3df8c71221638ec4a9910f07361aac5ae8b6b16be2d5c0e681f910ea282c2a588ff0b622d646f385910b1a15d44c883f713a6275c4298e53090a26bc3158ef512fa31ec1038209018a320c57b86b12135004e3628c6d18d21a0c34680371942004c647807901761d1c087808f193a0c0c08f8c991566003c051807707660edc64a8ffb12aa18c405786ab0256237c790869f0e961e2a095cc9f0bca003c8b6868d0d16234c43d8c9303d60b1c0f889d31fd2400c389899c815f00dc65080bb0f8201e403b83b707661f0c64a8867135e047c64c800f1ff6013480d8c83076a0ec40478c9d0146327c2f284f91566145c3a38013191e1a3405786c518de319c6358823102e1fbc06981cd02ae152c2b185e10aba08cc0678349028607940f3812d0aea2cd409540778012047c64c88b510f6028c0478c9d193e13e44f780371942179405d8ab30d0a1a0c345868d1d9601e428b87470026323c05786c510fa01dc41188170fde1fa406981cd1906152c0ab85630bc208cc2e081e9094e12144be4077806e32840478c9d0146327c2f284f9023e326403c83030a2e02ec8b687470026323c346868b0d0602bc362800918da31c41808fd10f0e1e2c06981cd03f21d2c5a3854b0ea2158c2ac87cb18f6057411982071906426c03b9190860300dc650808f193a028c64f85e509f21a14341868b0d1a047c64c8ecb192202ec0078ab3116a01e428b8013191e02bc36287ef0fd21fac641830112720e6c3559181225a161c46f85db0bc2324c2a58237014e0c5a180cc9f193231b46348955234e1d247c887d30d4e1f6c6428c7b1fde01ec23b82370726169a051c6850d061a2c346811f19323b2c64880bb001e2acc4558079006e32840478c9d0a2e1d1c0098c8f015e1b141e08301073a2c842f880a30fd21fac3f18ebd1906074c8178db5192a128c1a743c199320ecc1db8c9512aa3fec47088f50c6244b48d0439d8d0a1a0c345868d023e32647658c91017605441738ab3011e32743a380790026323c01b8ca10d8a0c0459085f10fd21fac3f18ebd1cce320c81781d318f636d40a9803f192a012c25182d6860302ec08f8c9902a21b14346808f193a0dec34286830d163b2c648800f156601e401b8ca10a2e043c8b687470026323c057887b0c2e07ac16381f104f2235c7318fe9135e31d43e78ed91df2208c5a485c10ede17843b385010a9507ae34286830d161a347658c91015e3db4180411f80f200dc650808f193a145c05d916d0d1a02bc36280d5074617bc0f58485023e0bb441b8361193e0dec1af8ed70aca252c7b191c886f707340e390fe86c317bc1d1838b1e16361a08fc0d5193a1a2c05790332282047a0f5c0bb0d1614ec06a80bb22da01e405781eb06bb21cc19141eb85da023c64e8037194217bc03c83a301aa0c0c28b8cb91a56332c087868b017645b465d87470026323c34686850d0602bc3628c6f10f6000c000861718ce31ac3e18359193e13e41c583d50bba0fcc2b783e31d5e361c2a58c731ff23fa426883130842109c0e681c7014a029c8268c751906330463d86d702a6052c66785750ae615dc66e840319d233c40f5829106ba08f412c8e6f00860f621aec38b0f861efc63e8cfb1102341c66f8d0a83d708dc38a8c7d110607aa1acc2ed0e8e2a9464389d3192626344c58389046e31ec1ea834b807e0fbc150408f821e02ec8b6874700f2004c647803719421a3434580af0d8a21ec30b88c311922ab464c8c9101aa0e8c1768323011e17a42fd8c9f1866380473387110fba320c63d8c8518ea054c0e18aa713a63fa4649898d01b60e2401f83d107c604ca0e1cc8500f6324464c82ed01aa45b4242896d18e637cc0e180db07c20614140817907a20cfe188826a862b1d1c3888c851cce31ec6488aad22da31b463484a7230212144b6874518e64724169d0151be5023e05780bb22da232464880791186) ((.seq (ReplayFast.packedGroup 6 0x8fc0b885af09c2137c2c68deb0a122de451785571e7d05c664d87c30f8238bc2638fb5213104b600980911936424c01b8c9d13f20d5c06a83a30bea04b464f823f07160f542d584e9062a11947c18fb5219632146418c730f961b343f48c7b228e05c218ac091193617d406a8013212600dc64e89f906ae0e8c0968c9f07160f5427483ed07e216ac11f87970f861efc64990bd005e081463d873f0f9618ac6428a5b1f06214c4b390010c9632541228f411bae0b1c21a83131905081664d87c30f82057c2338e2f1f6a131c64a8c83091e18cc89d412d8122326c2fa8013006e32744fc83a301aa424c1ab879715421f543e78c7b190a01ec09685570602324c85e8013006e32744fc83570122326c84980d5074617d43ea8c7b0f2e2a843e78c8500f604b42ab83011926057c3628205146a385c4fa8315132e414421685df09d2076c0508b6510310c566498c9b0faa31ec0af85f501aa1f0c3e0897310a20ddc47384e9205e34a47e484c519063254247913c8603057c23583892222130a102cc9b02be27845298a5113ca214411b846b07120c5c27284c2825b32744608a2f11f2294c52889e510a208dc1c4831707e60f52048c013006e32744fc83570f2e1b143e087bf21ee1d1c5568091025a083483d829d193e1f743ea87cf18f608141d1822f05a7470c517422f990a45b4242896d038631cc1698150840b1b140098797006e32745568091053a327c3ea8c7b0fb21f244fc90f7041a45b43a3835718da31a464c910b221e3f140878d9d02a2374c529887501a608bc11b803f192a28bc242909504090a763a385e90bd6043a106d16d06ae003c339835c825b1d1c00986c516d617d40874091806e32745568747002643dc4fc83570f2e1b14637887b0006319c635800918da31a40968c992216443c7e2810f001e2d84355887516ba2ddc5b58b5f03f208341638e1b1f3628bc4e989af16da294c5b389eb193e16343e287cb1f221d7c2cc85a50b52178c6e98c7b0d621a642e48c950c4215cc2ba8f85012231cc02784231b79083600990f70d8a1e5c01b8c9d155a1d1c096810f16ae07e45b58b5d22161aac5b08c99001e3f148b689f906ae21ec0048c6d18d2083451789d316da294c5b389eb193e16343e285a11ba60a72106c01321ee1b143cb8037193a2ab43a3812d021e2d5c0fc8b7701a6442c64c8fc510ea1aac4fc910f22da0d5c4b68c7302c207241028147046608d4144820d053b32541708f40841b31cc6368c69122e374c7c887c7190a37cc63d420592da31cc0e48161002643dc5ab880313f22d7c5a5916d0e8e0d5c3cb88d3001231b46348c711906406c12282e116b639444978b1f0d3a1ac435b878f0e7a2d1c59a87510f961c22096d16d002643dc01b8c9d13f20d5c06a835d025a07e406a801321ee0bb401b8c9d13f20d5c1d181eb07aa16ac1f5916d0f2e1f043df907b025a2d745b58b6503a212144b68e5518e6406c0b081c91906051c11941d1993a2ab43a38a2f018e274a096c7bf0f82004c83d80d521ee0bb44fc8357074607ac1ea85dd155a45b43cb86c522e63d7c70087ef0fd6320c09681d1058e02ba0f5c38f041907463a38f3507460bb463780010c2e319c6358c6d18d21f0c3e08c710bba0fb479f8e331e8209ac1368c95047a08ec1258bfb183e35846b48d6f023e26bc8c088630e8a0812096c747155a3cd41d182ed01aa45b41ab8c6f0002185c6338c6b18da31a43e187c10f7e31c41bb85dd07da02bc2428f1b1caa38cc135826d1926325411e823b04962fec60f8d611ad235bc08f812b935e460443187452375047e6498c6f10f6000c633887d18d600242e085c30a4a25847378cd30aea16047298c9f1aee02ee47391c8815f386c77640378f2e004c3628371006e27e45a98b71011e02bc87b916d155a3d7c5c08e010fde320c08780d50bde0bb419180ba821f31b46348e8d1931031600990f717022ab48b6808f16e20dc43628c6d18d2031405d82ed1c763262062c00f053a1b2c64c40bb955a023c5b880130d8a31b463480bb174638ea05dc01321ee2e045568bab011e2dc45d783710d8a326406a84890b5617746cf89af062a275c64f8ba71e9902be0478b71002627e41b887970d8a326c84990890bda028c6948c830fd238047108ce3144632640508c9f11820e2c2d583ed09f200bc5c088b68147004c8449093011e2dc41b886c518da31a427484df014242e45d18aaf005e428471d408f86e2004c00680710c861b343a3873f209e3fd46418c9b18f600bc5c0848d212617b40dd84c500f310b403bc4df1e7d00de1b88013224600dc36687470e86413c6418c9b18e6424c2f681d11c4d00de1b8801322461e5c3628c6d18d200dc25a88110fc2327c27c823f00ee01e487b916d1566326406a82ed071638b42d5856f1bce3d342c8854b0242153c801857b038e31cc84482c7032e321431086e10f9a1f143e58fe9190631ec3ad815307221a6464988510442199c4714079993e13e464d8ab921160dbc1df8f7d0a9d01de00986c522e608c48448c9a806f1e5c362803716ee3ab201bc3710026448c3cb86c510f6185c41287c1006e325c335889900ee327c3ee87d50f9e31ec63a8c8509fe071c047855f00f2372464d80db2116424c2f68c731c4e18845f88c82811f448c3cb86c50a92) (ReplayFast.packedGroup 6 0x71c05280a70c4210e44108c850dae1b4c3f787eb0fc61ddc63d8a470d32054c32f865918fa3c8411e8237017e08846fa85951bd22cbc7ce85b7008e0f7a08fc09100f217f41b380370f2e004c362811f082e15bc27484851906124c5528aad193e327427c91230a9d124e64d9093081912163668cc6882f024403c85fd06ce0354009840b1936424c1bc8aaf1552251c64e8c9f06c243ea205d0f71566102a08fc09100f217f41b380d500262d9408f8379193643dc205c1eb05da0f221bcd0930815047e03c8815101202442fe80130ade0f84274811f1936059473b8c952126103426283791906123c8a390090c6631cc017862f0e6d0de664d8e77192a21ec43e87c30f82103464184c5091e451c4bf86331052218a08fcaa5155a0e7464f407981220d9c06a80370f2e004c3628079082e320c08f8073001a205c5bb85fb040e0de41d183cb0bba13a421f82c7081a083487b440d9a52326a1bcc0910d8a00dc3cb811f001a205c2fd882300e601e41b38013104a1f0464b89f921f619ac64e8ff31132448c1bc81cd0ef215bc242411f80f202441b380d5006e1e5c00986c5104a1f044c382ed081a1d1c0f58817104617ec1e4856f023e325c4fc866b193a226489181cd0ef212160cb8546823f024406a8013130e0bb403c8367081a07ac36280370f2e1d1c40b85fb07920fb42ee85ab10461f8c3f584171906081c5b58b5716ee00bc63780030002185c6338c6b18da31a463883a3087e12147198f1b04d609b4649823d0476092c5fd8c1f1ac235a46b7811f135e12644eb8e6f13122d9c232cdf5193d10fe1d184a7015e367c64e440d8122004c4c382ed0d8a1e5c01b8417190601e464d85f508161774274840d0746056478c8d2921c2413c163908b193e208c70d8bbd03b5105e36687e910451036009809100f2102c2ee85f506ce035401b87970d8a325c4fc911521f632748458ff32246076c76b81cd1039102e2fa836701aa02848b883ca87fb326c0388643209e130c50e8ed480f302441b380370f2e004c36290b916ca41cc01782ed102e003432187470e861cfc8278c9b18e631ec0dd80792195024601b879700261b1464c90b906da0244649886d06f6327c0e48c9b06de0ff455780b90e7e10b21fecc9b0bce424c64e908b224636141d8c5711cd2132a05ccc9910da31b463480b8839332644368c6d18d21d1c55980b992a2208c4788d988123004c64c90b9006e1e5c3628c6f11a6000c43e87c305ce08dc0488c9f072602e464d87471f8a2acc007810f053a2d8c4a8882316ee2d6443a87ef0fd244b464186a903920b1c7cd89d3094e26e442e84791bf22d6c05a8c970c4231cc21b84230852327451780af0a12178c2eb85951bea00d415441c98f2e1d1c01b86c510461fa43f183b11906055c3f78b5716ee034c009829d06da00bc79f82890baa1594140839d13f202bc4b68c73039208cc8b78b1d03ca1c8c63d43b191a631a46388b350e0d0e7664e81cd1b0102e60488c9f0026326485c82e7006e1e5c36285e706de0d3c05c8357073a208440e80710e862abc0b88c73193a15c46d6439d86de179c1c98013217208dc173836d16ae2d640b28fa702e10d5e827908b155e208a1a7cc9900261b143a38ab316d6043a05cc7e9190612340ac87ef193e0dbc1c98013217208dc173836d005e00dc3cb88d310f63ed427084d709be02e418a8f3f16f2268c6f582a118f60104027873f0e3a2cdc0a14315a09e1b2484540b989c2139464f8393046e0b9c1b688d310f62d745ab8b59100a38747d389a31bd60a84642843518f6010483a8c728123004c64c90b905ce0db401b87970d8a02445ab812d193617dc18a8b7501710c5664d8c9906f62aa411b82e710463e3c00686430d9a413c63d8eb70376320c7d38d2881731b140098797006e02440968c9b02ca17dc5bb8c99155242e41b688250f821fbc3f487eb0fc6320c0e9848d12ae25445b1864510560c5405c869b0d6624bc33d865916be226464289f916de06fc64e908b1de90c563f48c83192a012c3f58c990fc6074c64d8aa918da31a47908cad1baa298464b84091f0a138c263412d99322aa43cb86c518da31a43a3910b0d8637dc411409199322aa440b881d001a1fac3f181d312a100de3cb80130d8a21ec30b8037193a27e41ab80911936424c0968c9921722abc01783150bee179c2588e01193e320c3ee87d50f9e056463d8c8518ea104c1bd8c93046e0d3c86584c918e60b1c31080b286f721b46e84315825a004c01b8c9d13f21b1464c8aaf221e42e40488c9b21261e5c469887b10fa31b463487c30f7e0c54649841910da25446e888f3193e08fc1bd8c7b085a26840af82051c76214c2d784d500162d5c020863f0b1a04cc2848b1d145e385c2ab897f20722c8c3cf8c8286f7327c11f8c99193631b4634873f0f9638ec64281650a0e42bc0b843158026326485c8c9b21260d5c11b831518f61f2c3ea87d7190a327c1df807b06de141c2c685a70b4616bc5c2817100ba3c9218ac013193242e411b802f193a2abc64d909306ae21ec30b8c6d18d2057c23583150fba1f243ec87d50f9e321463a834f1c5e131c64a8dd31fe10d3e01f846b1932138426a84df0d7e2394718864b001a42841638fe8862b326c235815f002642e411b802f193a2abc8498c9f077e))))))))))) ((.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x2f0c80b818d8ade466a046c5fd06ce035401b8c8f00264024176919b0ade023464f8aa103132f0c64e408d81aa0d9c2fe801320120bb48cd85ab0bba0fcc2b783ed095613a40468c7302c603247d490db09990326870900113a23b82046c0d506ce17f4009900905da466c2d585dd07e615bc1f684ab09d21b34310808d1fd2058c59591172195023631085fd0026402417680d506ce466c27485ab0bba0fcc2b783ed0956037463d83e707ba0fac01786cd006e323c3628c6f10f6000c30b8c6718d620943e086d30daa321403d81a50a0e3ffc0be8eb9015605e41188189192e02340c6866f047e07bc34c889b104219447f990bf044217142438f9d04760322255c5fd06ce00dc6478c9b06ee2ab45e140dd9b82057c86d850480f3320c01b8c8f00260b1c804802f06da01e4849908b084a10d420f8c730c4202cc05280dd0bf22abc5508a931932327c06a838b233616ac2ee83dd07de0f9c27481df0da631ec250c205192608dc6f541df993e0e2c06a8c6f0006319c6358c8500f60694077850702fa02ac0bc8d670312059c046818d03de077c7ce839f0b89037664180a5058e01e421a8c730c4202cc36686f90026422c8448037191e1b1443d8617146214cc06e8c9909420efc1bd8eb70f5a23dc6498645105631d44ab8c951c4a1f547c78b6314ee122c10085f702ca2ce439385c10e3a177c2368e2e8943037464c8037191e0b1c0098c8300f2422c8448a310a6628bc052843518e6188436686f90dc602cc84986c50942327c2f3836f0a1212ac3b1875d0ec2322c40b869902be06b4100809d02e2136c0c844ab993e321403d81a501de42b486444a1993200dc64782c7002601e48459089146214cc517843518e61884059900906da1b1443d861710fa00241bd87ad11f227946498c8518ea08dc03d8e251f1e0c5c5bb82010bee1fc43f285db140a074c6fc8957192a2d8c78340dd8026320c03c908921160b1c517843518e6188405986cd0d8a21ec30b8009082e03745c68b65173e205c3ae8c751c4a27aa20bc87b0c2e0e3c1c4838b1926214464f89950f5a31d206ecc8300f217d406a8037191e0b1c009908b211228c42998a2f086a31cc31086cd0df2424c804836d005e1b1443e800918da31a43e187c123360fac1f983ef06f23254319840b0fe61cbc3f88a0510be218c48f8891104e20a434c8c93010e34ec11b8b630bea31cc3108c830d9a088486780dd0cb6142c18b440b8bea0354411881903f206b4100816504650de62fa80d50d9a1b1424583a70442208c40c81f916ee06b41008fcc84431fcc10a8e6a814b004c03c908b21120b1c01b8c8f069e2e7480d8b6b0982436c5d68aad01aa07ac1d38ca51ebe28c42ee8b551e0501e600982c720120db401b8c8f1936406c03c8ab515662a945568c99193e327406a81eb194a13e428c81b7220901e601b8c8f058e01e463986210d9a1be437180b30026402464d901b05c20db401786c518de000c6338c6b014a03540f583a704420f442d585dd07e60fbc1f383ed06ee14642f78421084e06dc1bc89d513ba21bc4398c93046e11e413890290552092401f8039051a31ec6458e6f0da61b5403d84ff02ce05f21bcd01b074e07ac3668c8f000231c44d489af0d5a39ac10088188443326c362800118e22d947cd86ad1fa1029664d86cd0d8a00046348c711932442c7cd800f0d5a1ccc4e988230c9e0104425861880f3326c00982c720121b3401b8c8f10fa002421b8423085232745568a31145e14cc03c80a50b5617741f983ed06ee3264110904114090dde01b8c8f193632745568013146214cc804901b05c20db401780d503d60e9c1898b7704022d5c2fd85c1135e12944ee886f16ce324c11b8d1904e10c4e64d901b074e07ac01b8c8f193a2ab40098a310a6628bc804836d0d9a1b1440b844b1ebe085408f89d313ba21bc4d78c930b0e08dc64f871111f227946e58c84823f07ac5288c9f0bd2400c2848254814b004c8048c9b20360b841b686cd0d8a047c08780a501aa07ac1d389d3001e0f4208fc037191e14cc80d887d0012034c5bb8a0504420e9c08f42218d9a004c362861718da31a464c8fc52216241c4488699010e1a943288fd31b12208a03cc037191e14cc64d8aad0026402480d82e106da1b343628c6f0006319c43e8c6b001220943e0864b0cfa274c252907714d2281403c85e30bba0294069820116da2d9c5af889b16c6071c64c910b12222d845278c9f053a16342ca81e71f3a023402484ce838f034c08fc5fb16ca0dda052c817021e294406a81eb074e327c2f483d480f32ab480d86cd006e323c00986c500f2205c7af810f14a208541d38587193d01e601b8c8f002620943e0820116be226c5b18a7d0b0e17ec64f8a4f221500de009879700f2047c82782c7201200dc641809120fa10dc64d8aad193902466398621062500de04880370f2e1b140528b3d0909024608f809100f217f41b380d50026102c64d8379155e422a052c0910026047c163900905da01e41f884e9014a326c0ac848d1e32422c4fc8aa107463fb48008c9e814b0f941f1856f07e616ac0488013023e0b1c80482ed005e413c03c85fd06ce035401b87970d8a31bc0018c6718d631b46348ab3154a07ac5568a97193e327484584f9224610842138437032e152c63986e5039a) (ReplayFast.packedGroup 6 0x205a110c5e70bee3b4464f41c3955e2adc0c44167802632647e28c9b1fe242e41b68037191e1b144a98d4515522adc64e8c9f17860dbc7e5408d806e323c00986c501aa0d9c046816703860c04112838905d20ddc1e883eb07da0fec4c3802f046e3d8c13a8379192a18cc11043798026261c5c18037191e0c041b3887d001220943e087bf06f2091464d8c97113a41ec6d443fb81aa08941c4836702ce0ba40e1837707a20fb41f58013006e323c180808d0d8a18f41108379193643dc8b688731ec508861b380d50d9a1f0c3e08c952036217c64d89b70bea0884205437785d20e243e187c107760e9c8cd8c9520360fb4274863310ce326c7fd89b7098a20a40318f63192108960e18c93044a0e9c64a863320b50896649808d0d8a31b46348505044a17a42fd8c9f11ce1b3a112c0d506ce059c00990bd05da0c4c1e883ed0bba16ac01b8c8f03860c0404686cd0d8a0ddc7f88c9b203621bc4d7822509f6275c40b8a59132211921bbc0d50d9a1b14110881916ee4202180c8250f8214bc2999100844b03541b382ed00260c4c1e883ed07d217740178037191e20943e08b77035a08045ab8e55192e227444d8533013a1714735819309e213ea0e1c167011a0d9c06a86cd006e323c00986c518da31a441287c1075a0c4c0e1874510ea2d745bb82010bf60f3c2ee8225192642f401782ed16ae0c0464d901b10de2d6c72a8931126e195433489011132216c2998a7d13ad0c060098167038631b4634808d0d8a1b343a28225192642f417683ad06ce035418985fb079e13a41f58b7710ea00dc64787c30f7e102c5b581650fe23f4c26189310c522d9c4138852844b0eb41b3801301aa0c4c2fd83cf09d20fb45bb8b5d10ea1f0c3e082e916b20c044818c9b0caa059449884c51cee18cc4db8863105232440178f628387004c06a836702ce0eb4189808d0d9a00dc64786c50a0a0ba41e883eb07da070c23c8225193643dc8b68377053a3cfc2f78c9f10e62a7464e4377a2da43dc06a836706261f043df8f1b10e6449483d84aa844b11e43668037191e1b144698009081642fc23587f30fca327c63d87d5102e29845b980071485070e06a836702ce004c18982e907a213a404686cd0d8a089464f81c318f61f5440b85fb06020fec64d430186ce004c87b916d16ae3c6a0e1c225193e03541b3816700260c4c17483d107da0fcc2ee85ab011a1b3436283010bde17d42fd8c9d06ee326c40b871112d61f740e14301807e0ba41b380d50a260c0464d451381aa0d9c17483d107de43dc8b682371e362de4150422581aa0d9c0b3801306260ba41e884e907da0fbc2d583eb011a1b342f482250a2631ec06e803f0a52326c5c391d121ed144e362852b0faa2dd440b42258bd203541b3816700260c4c17483d109d215bc04686cd0d8a08fc40b839d16e208942898b6b0985144e06a836702ce004c18982e907a20fb41f985dd0b56326c1bb90f722da144a295c5e905d2035401b8c8f00261b147a6858d1f0632742848c85145e1f2c40b81ad04023eac1198c9b00c643dc4b58f628a5317a406a836702ce004c18982e907a213a41f683f30bba16ac04686cd0d8a03740f28c9b1e9a43dc8b68c9d06ee144e4b58f1a8a0b004c06a836702ce0c4c04686cd0d8a31bc0018c6718d6324c51e8851217a405c01783d10b5617741f983ed09d2130464f85e909ea326c80d90e7200631ec6fa81e51e9a16342c78c9d06ee140c2ba896b04d609b47df823d048e39ba0f2c23f03ca205a27dcc9b005e0d9c637800318ce31ac24e8497094a12ac4b5826b1f7e3ca227ac4c1193e214464987c30f7e42fc06e8c7b0c56263c42a84cb104e40f2260c85117be47242048c7b1936057c7d44313871e0e241c581eb192628f44288c9f1936405c4ca84090bea31ec1e5815f1e19059e04686cd006e323c00986c5171a2d9440b88190fe2059c1c783890716324c51e8c9f10da40bc58d895b120e3a5434c4167806e323c36286cd011a2d9440c82150fe2205c5a88f35002642e4176802f20e62e941b38c6d18d203cc5d18167127a0eb41898f3f08d23fbc64a86a71ba50c4e176836701aa1b142d085d506520fb41ea85f50bd2326c1898c9f1cce1f3c25fc22f18f511a66368c691e7e3d047f78c970d4e3a2a0b3d0b9005e41cc5d2836701aa03e42348167174214bc88144698bea17a464d8c9f001e074c4ad4167874e0bb4637800318ce31ac1ea85dd07da170479f826b1f7e127424b8c93047a08ec737886d153e3c3c64f40f9992a20ac3198ffa81e70d9c06a8c8f10fa002464e8da90bde2f0c2b783d5077a0e8c881408d86ce035401b8c8f002621f400480f3011a42e45d28aaf1552251c1768c9d1b52327c1b0910281e717f41b3838f07120e2c0f58c93147a214464f8c9b202e26542048aa118f632740af8f6b178502362fe836701aa1b3401b8c8f0026023425589851fbe2a8464d919b193e16ac2ee83dd07ce0fb427480f31922259c4bb90cb18e503ce7ef89850bfa326c5508c9f1b8231ec549836718de21ec0018c6710fa31ac01784bf08c24384234900108ae259c0648645192a09ac136897f02c63efc11e824720ea03e47378c8503be03cc0b384f700f606940be44bf9936432c2658c73091639a44bb8c951e7e12c64138c9289570d9c06a8c9d21ea))) ((.seq (ReplayFast.packedGroup 6 0x84404786c5021e3d7c79a80a50ffa2e0c5d28a7914fe28c4881896d0749029603c8f5f014200dc647802d04221ae435a9181014a25b4639815505b64662052c02d00f23d7c35c91810d6a2ab43d980a1006e323c1088013145e28c4054810918e6192c0aa82db1ff5028603c8747006e323c016821100261b14469887d00120b1c050810b193a1ecc55680d5014a129c518800f1f3614cc53489b9140a37e45b28b931ebe3cd4053410b802601e487b8037086e065c639810d0f5e029206ac0a1058e01e43a38037191e00b410880130d8a234c43e80090f662ab405284a7021a065c5178a310a6602a463980d51ebe3cd40848a790ffa192c31c8a050d720fe483b8ffb171226e206ac037191e06c4299801300f243dc64c82ed03d603540168211011e21f400488250f822ddc2fd8a05079239ac5af83e9075a3444337889a821300dc647853300f22ab43d98747005a084400986c510fa00247af8c331e6a29e43fe8a050caa19a41fc869917161d7c30740a9806e323c299810d00f22ab43d98747005a084400986c510fa00243108ff916662c8c5028f5f1e6a2ca4053c3f90ff9028603c802d006e004c59f908b20fa04343d9809da2f631ca03cc02d006e323c009808f0d8a326c849815900f2413c163908b20fa40243d98c73005e109420f86210dee3fe40868b43167a1cc440c8ce3168a2abc64f8c9901aa0e2c1e485ab0bba0f741f384e903be3c6459d84671915023e1b3836d093501e60098c9b212600b403c90b9217a326464980d5071217d41e484e9081901e60168c9b02b2004c84986c5005e01e464e87b3011e137c24984431f5217d42f38c99193e104c7128c7a811f00bc03c8c9d0f6600b464d81590026424c362808f156217d42f385f71932327c1bd8e25192631ec79f846b10e23ea471884e11c21023e0178079193a1ecc0e1802d193612340ac8013212600dc647821111a621f43e187c1081a134c26b808f1bf603ec5998daf164a3bdc4dd8c951e7e01342588862811f004c64d9093005a10342748037005e01e464e87b30386043464786c511a621ec6368c6918e618843a186fd1ff225dc4bd8f3f04d6324c11e823b011e06b40d280a7015232142be871118f6327c23389a110a20e6c8cd8aaf0d9223a446f861b1c6e1a62047c4d709a6177c01b810d193a00b464780130216010c04e833501420c02021c48d02b208446f685c30a4e14bc296808f0212010c0ec408f98de000c6338c6b0f82023a085cc730e8632743d986210dfa00b401b8c8f00261b1443d800917222ddc1188fbd1dc629e42178a35193e028e2848d52813b02741db80a1875a153464c409d89d2177c016848d02b200dc6478211002620943e080a1192e227404e89f30b8d02860099093074602848508166813b135c26d8c8f18de000c6338c6b104a1f0419c889b013a06440c98109021613c4047c2571cde094c228804b028501e60168c9b091a004c8498037191e084441287c10a3206dc2f6840d1c4e177c26987b3011e2d040518baf0b823f640868c97173218845988e9f1ff100b601b8c8f002621ec43e87c30f82320c03c81b90d121ecc3d287af193a321463983710a3213fc01681f10a9215942b881891936260484985ed02c640242628dcf091e32543198863044b209c4148f3f1925062603c87af18e600b401b8c8f03721e9464287b3193a1a240f883710a3213fc2a48559212231ec2b785650ad6320c00990f720360b840c48c9901aa397a0c4c01321ee13fc1b88ab3001e078c11b8f3f16fa2dec6ab910a80f3320c3668037191e004c3628c6f0006319c6358079011a326485c802f06da0624649886d06f6327c0e1901b1566043c7e2910b053a0b841dc80d316ee06b41008b5710ea2d844788fd3104607e40f18c7b1d3a0a242cf85d304d609b47df8f0f047a08ec1238e6f08ba15d42c741e399261f0c3df898f12c9070e009808d19320624649837b193e21b485c836d0d9a00dc64786c518da31a464d90930832179c0b381c312a238ec43a88f101a606b410081651fa63ea441184dd03f23eaa0e1c93b038615c427a41898026023464c90b906da00bc36686c518da31a4173822503122adc0f18c9b0bce17dc1108c9f102e206479a8e3b0e8a31ec48487f110e2104c0af8c9508d2137c7d441e399322adc00990b906da1b34362901b021e442c14e83b90be208a45ab8875193e32743618fd310463e3c3e78a5318f608bc5174189844a004c0468c99217208dc173836d005e1b3401b8c8f0d8a0ba464d8ab3001e043c885820116ae2d641cb88751e7e0a242b2828103c601740b08f6118e611e4555818883c7323c0d680d3002642e401786cd0d8a08cc0fc88230fe21f947e981d30d4a327c0f18c85069e1dac58e884722dd0d3e0048c6d18e23962174c2250026023464c90b905ce0db401786cd006e323c36287c30f820d3c1748b5702ca3cfc26f84c51cee123c84b42e985ce0db40178c9918da31a41748c7b0826057c261857109be070c7d68f3e85d30b9c1b68c991da2327c1b782e90386250c1d842e999323b4464f8c6d18d2205c71d823f0f9621c437a8fa4844b004c0468c99217208dc173836d005e1b3401b8c8f0d8a3f1407c8c9b02ce21c44368f3f0aca0adc26f81c312b20e5c6f58c7b04423f2402e81651e4a) ((.seq (ReplayFast.packedGroup 6 0x41ec3a28f410e01034e0f59021203a325c80f83d0814b0a040a78c83005e00b46508013011e326c8498cd5192a089464d84d318f6025c0528c930152119c2378c9f10a2239c81740a99926326c469887b0f861efc264880d0c0e18d445440a59936134c235803f0992048c026880c813331ec0168ca1012e055400987c30f82003431d86430e8e326c849880d037610b4264806d0096417a03cc6c5006e00b4650844b190600bc009808f10f621f403c8099001a01c431d86430e8e1d0c39f8c9b18f6424c40681bb085a132411b84df04d644945c08980813301e43628037005a32842258c83005e205c40c87ed129a323c0db80990f9e1f5406287dd190a31ec03d84ff02a60294310842f0dfa061472440a5990a3c7c6394099805a3284362803710321fb464781b700f2025c2258c83005e004c0478c9f09f20294053809905da18046398fd902aa03ec1f08f67174638b2052cc9f09f200b465086c5006e20643f68c8f036e205c03c8013011e326c84985ff014a36fc63d81310535029664f8c9b0bfe004c84984f90d8a00dc40b823f005a328403c80970896320c0478c6d18d22e047d28c93014a32644368e3a814b327c64d85ff02b20e2c5d184590b5613a47a684c520023e2204cc621005a32843628037103225340178013014e0bb404c8b311d51026664f86c5002600dc053860103d6205c11f802d194220643f68c8f129a01e404b844b1906023c6dc84310b620f541e48f4d203e24740078b9d2006440c53889d680f300dc0168ca100261b148278197129a206201bc02d1942004c04786c501a6002c5b590f70e8e45b454b8b57006e07ac1768b6500f2026431080a5193a184436c85ab0ade0fb405482c704f210e44a6882303f2031464f8f4d2006274c4ed835d222a0432062c87b0c2e3052054cc9d00162a5c8b6874718da31a41ce8b151e7e327c6428c9318264722052c0991646188403c802d1942002c54b801321ee2dac000887d18e22dc44b68ea91cb628c425b8c9713ea1ba410689a920ed026603c803716ca004c0168ca1001643dc17681eb16ae2a5c3a38b6b01a6023c3628099015218241148c9f018a0b1c0798c9721461c045b1892107a240bc1f080a481e70b1c176800b03d6034c80f906707c202943e787d5097d031601b80a90c12327c009808f005a32840058b6b21ee1d1c54b8b5716ca02645b882ed03d645b40698e5b1c56321c64b8c951926419c1228237057d02a6009808f005a32840058b6b21ee1d1c54b8b57006e2d9404c8b7100f20bb40f5916d16ba034c36284590b5602a41638e5b01420d7464b40a9805a32840698013011e002c5b590f70e8e2a5c5ab803716ca026417681eb08b213a41f683e118e601e48b686c518da31a479f8c9310de078c63d8df3190a02943e787cd0f8a327c42b8e55192a4174491892b1f2102966398a970e8e208c20087ed190637ec64740a1952e1d1c51881d11e5a41da04ccc7305da07ac8b6887b10fa327430886d9086e15bc1f6897d1b5a023679f8c9f190e324a03cc03716ca004c0168ca1001643dc17681eb22da023c34087b30f4a1ebc3cb88a1193a32146398c8f0c22024c8294037802600b4650800b21ee2d5c8b680d3011e1b1464c901d1d0a00dc05686890f661ebc3cb8c9d18e6323c0f88098806f00b4650800b00261b1464c8e85192e43dc80e82e11f8a246c5b18a97221621d473c800f0e8e2dac069800118da31a401b82c720823e6c64184a914f6055c0258fed104618dc16b82dd205e3e443558041193e321486e864f00f6141c0df8c7b0c423f9c6394037805a32840058c99203a004c87b86c51d0a325c12282e11f8a246c5b18a97221621d45ab916d01a6023c6368c691e8209f4140834d006e01e464781ad01263ae419e807b0a6a32144b68f911fb21004641407996e200b46508c990016004c7e2891b152e442c43a874716ba1b1443d800918da31a44fa87ed146a208c5b6902f020900de009802d1942002c87b8c99203a0b847e2891b152e442c43a86c51d0a2d5c8b6874701a6023c64e81cd0132323c3f681fd104640bc64f402d8026023c362887b0c2e00dc647802d00f243dc3a3916d0142029464e8519036e02a4046810d018a035431081091ff23a8437e810b1786158c2b28f3f192621bc0f18c7501e6326405380d3032903ce87b8c8f03d60bb42558ba501e5029e3a380a682171d1c2f785f30be2043a084c037005a01e48b680a1191e029464e8519036e004c06280d5011e2c8c688856117860f0c2f78c9881ab07fc64740c5991e21f400488250f82024c3098c97114236a444c40a9806e323c0528c9d036e028403c916d005a1e943d78c851fb2156429b408d805a2cf405080790e8e004c362808d014f3264559810e814b028403c8747005a004c36287b3155a029459e808d021d029603c8aad0f6602843a38037191e00b410880130d8a029c0878f5f18663cd40528b530bde2ebc06290ed0ff9029e01b810d0f6601e43a380a70c4225b45918ff8814f004c03c90f716ae00b40ab8037191e06b40698aad0f6602848b68211011e1b147ec823507c20a0479f8c9310de078c63d80a716c6071c64c837b193e0a7479d40a798e6055c0d6916d0422460416d8ddf009a3fea052c079155a1ecc0508747002643dc01b8c8f005a) (ReplayFast.packedGroup 6 0x328414f8ff1075a0a2a03ecc9d1f6215bc64c802f1c5a0e2423f407399320bc40308031136203a46484065993631cc3e187c1190634bc7438495092232840308c951c1e219a016cc990f6632743d78c7300461a1c0f883730f4a321427f8797191e1ed443d887d0e8e00b4641815501f600dc64b88af192225f40188e871ece0a0425a860b0c02023201bcc9903d631cc64e851f203e15242ac856f1d0e018403283d0805b32640f587470f6632743d78c7300461a1c0f883730f4a321427f8797191e1ed400986c520360b8c0168ca100de2a5c3f9802f0c161844300881b193e1f5463d8037192222bc64b851f0b5a15bc2a4403793522a5c3a38c9d06e631cc0188037190e27544ed8c931066102411b803f1ec100de43d887d106e25f2017cc9d031a3ec2016c5190bde0e9c2a4856f079d008e3d787970aa6323c63987a501ce32143d98c9d0f6a1b140cb802300620dac039802d005e15642b2856f1d0e4244641901b05c200dc03e8c9903d6466c1e7808121c901f63d987af0f2e154c64e8197004601cc3da8c730062323c01785591d0e320c80d82e10f4a32148488c7b0aca15ac016874706d613fc00986c510fa0024559800f1cda0b340f18623046e09d41228c97010e07ac5f48c3f062e2c5c03e86950cd2023c8818a090fe626a439d881b0e1e275a047cc6d18d224f44838f9f0d3e1f1c6f2408780e61ed43d78c730f661e5c2a98c9d032e008c0188c8f005e15647438c83203615941b582e10f4a32148488c7b001e078c11b8275048a325c12482471cda2acc36280e7005a00dc2b385e10b6213fc637887b0006319c6358c6d18d2442c7e28e8510ea0e5c48889131942202c0438c9f011e400c4c982390b2a37d48328d3e811f1d1c4eb871b14fa1ca4100881a810f31ec0e9898b0e061c6a01bcc8320360b8463d8747193a0dac639803118da31a425a82cd10e6078c11b8275048a325c01b8c991d0a32842f285f11aaa327a01bcc7b19061d1c30885ef0c02328464f8ea31d3100be03987b3193a1ebc3cb8553032e008c1b58c7300621e9464284ff191e1ed400985450a9212d473685190a4606d428f8c991942325c85181eb05da1844300806f1252248464f83d1205a0f847438c82805b1ecc64e87af0f2e154c0cb802306d61e9464284ff191e1ed4016802f0a8900b63da87b30f5e1e5c6478c9d0f4a321427f8553032e31cc011803106d600dc6418163212601cc07386c50ab215942b89091005a32842f68086805b1ebc63987b30f2e154c64e8197004600c43da87a5190a15648488c7b0ade1594039836b191e004c362806f005a0f1c0a2800f1e7e078a043c747191e21f40048ca11b52436c2668087019207b2043cc7b20361d1c64e836b190a13fc43d800918da31a441287c1193e2a943ea8e991e2e189c64982371e7e09d45f58c41048a206c6f289ed192e227403dccad00f321d453140738f6632743d787970aa6065c011836b18e600c43d28c8509fe323c3da8c6f0006319c63587c30f82326c8498163006e320c0398ca10a3217b42a48f670ab215942b8810320ca45bc84884c5088a130c69a845501ca31ec247899b192a18cc800886308fe20a479f40738f6a1ecc3d78797191e32743d28c8509fe154c0cb8c73004600c41b58c9b006e320c366909300261b14037800b005a01cc744881b193e2a6454d8d9b1ce63262039cc9b18e632740398c990c163ec42ac856f212238b463d87d5193d01ce64d8c9d09fe31cc73681310a92378c63d403798e6058c64e80fb1d0e3d9c2ac802f8c1615247368c98805b1ebc63981630f6632743cb8553032e008c1b580310f4a321427f8c8f0f6a1b143f98c83058203ec64b88a11ece3ac4305819e804721ec43e900921ee2602009c87b10fa004c01186890f661ebc0178c9d18e6402487b81f11301008e3628013005a328401b8079011e008c2258c91201242e487b8987217a3fd4641822b058e326464d80731052324c40c838902b232543f687f90922323c16d8977193a0a6c3058c7b06aa466a03cc231152e2a4c8458c9a805f00bc0168ca10026023c05686810f661e943d78797114232746428c73191e147c049807b086e32a404b908c804700bc01b802d1942004c04786c5000231b403c8c9d013218843a18fbd0f2a008c40b8f35129a1fdc64780870dfa031464f823f014a215c04980ab0eb61d7434c8a35112a19d2055cc8500f603bc0d28507030602aa052c87b0c2e1f343e98c74810f32740168ca10e861b1401b8fbd129a1e5464780a512da326c3fb87f91e6a205c011844b002621ec0048b27010e325c42b89f30fb21f3451a8b2d13d5021e6418c8f01f606c45938621193a023c000861718da2ca404986750d32021c35180ab0cc605343af8cd5210e28d2052c7430c421be40cd8d94813301e464e8037005a328400986c518e6026482782c7086a20648958f2f1462326c6478c9720c2083483b409998e601e464e86c5006e00b4650844b190600bc009808f012e026439f88171e6a44ac3e587d3191e321442b81b11fb201ec0498125015502660168ca1012e1b1401b844b190631cc0aa8079193a00bc009808f18da31a43e187c10f7e31ec04c8817103244ac3fc87f7191e06c47ec80fb07c20a0405280a705da034c0258123008200fc649886f10aa))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x3cc64881230bbe13a40ed8489079e323c0338389042a3b3c0908c928247326c64c82f1194231cc3a18373081a320c3fa812300ce057c7dc8c8b0bba20c47348d9e8247326c2628e77181639a2079c09919421b140118c9b00aa31cc310807306e604246d38c990746145c17880f30bbe13a426f81db09120d6c647806100ce0e2418882151d9e324c135812190d639a2079c09919421b140118c9b00aa31cc310807306e604246d384ff190a326417887430026103464187e90fe210f434b86650cb203cc41988371cd2348c64540f3993632641788c730e8621ec43e898311a2322c8678d2281b3328464c83a30a2e0bc41b984f90f463e042a88a250bba205c41181db14a902de04c8ca10d8a008c64d805518e61884039874306e6004c43d887d016e325c0798103020a042445f88b513060362082c5171b0a369c64f84ff22b5040e63987430c42008c00986c5117628a406cc6f90166187c05280d881e702646508055016e325c28b86c50046326c639862100e61d0c1b981030f9e1f2c3e88c9f18f613e423380f30a9e230c0828c990b563d32081c0991942015405b8c970a2e1b140118c9b18e61884039874306e621ec30b887d190a13fc081856f020a042445f89830166031463a87d701e504262b8856f1936326417883a305160e241e7410580461b144618a251452230464c881905de035c24441038aa2153c0e08a251e6d03ce64f8c9b0b6215bc0748c9905e23e02074cc9f19360efc1b7858c81931994351860e816f31cc310802300261b14452867901be1a5c14380b281331b140118c9b00aa31cc31080730e860dcc009806f00163b8c03e8c9f09f208fc04c88191f7a2a6464c82f10716025c2d5856f09d216342a2854f1b8242fc4b3819918f622043558c8f0da2234410f8f568133008c362800b00aa31cc3a18ee30c42004c43d887d129a1fdc3f68ff90dfa037c51480a5192e260c21e88b901b21a5a03ecc730e863b8c0628ce3129a1bf2039cc730e8612d42f685ff0c1a205c40c8ca1193e253406286fc80ab0dcc64d80230d8a21ec43e8055117e22ac4618073192e260c3a1802d096a17b42ff860d102e20646508c9f129a03146ca402d99363244177803102c600b40e581c5190a3b6464f83bf09f20dbc26185af0ae216346d387d11dc6328202ac37319363264178860b00fa026465080ab0ae213a426f80ad00aa3b0c45888c9192e3244018833f06b5015664d8c990c1601f404c8ca106e602ac2b880ad09fe13e427482f100461b1441287c10a2e146c28c8c97191e19e402a889701ae0eb41e540ad86e615142a888b10a2e325a055cc9b19320bc40b187c30f8213142068e771fe2123c6418c95075a18cc43188271052324c64880311e35026603e8c9b1932182c178816306e6008c00986c500de002c0478ee3012e15bc27484c3012631ec3ea87cb193e321427c8d9b0aa222c45128f371f16325a04bcee3193231b463487c3104a38b41e483cb193e0e3c1c48ce30fb234743fb8eef14760ea479840939dc631b4634846708de11ac64f8c9310a21f644738eee811f326c64c82f1001a190c39f83fd037631ea043c0fb1936058c3ee87d50f9e31ec64280db1ed20474248813b1c16181a03ec37300461b140e581b3038a323c6428087193e0154546807c80ab321464f87cf090a320c64d8c990c160bc40b18c6f11a6000c633887d18d63284246840d1376177c27484d709aa02341e7805507960e3c1c48381071a016c066885117be102463d842d041e338c05b87ef03b607dc2df81430a2a143c0948dbc811b1f0c3e083a7075a429a043c1c5190a06cc64781cb1936326430582f106e6008c00986c5104a1f0427c838b010e1f3c2428c83011a28945468ca1081a15c427481211b0e0f3c28d8c97075a19ac44b408d99061f3c64c838b19360bc4469887d0f82387c6f7879118f61fb4006863b1b82328440684e913760f3c43083a71929021e64c838b09f2326c30582f106e6021c70f8c7b1b82119c2d784e90b1a38b41e781e503ae003431d8ca1074e467a043cc990716326c30582f106e6289455c87ff00de391c1e48c7b010313a46e040739936058c1b980230d8a22fc45588c31922325c01882ef00e6072c0d981c5191e32140408087193e0efc27c836f098616bc2b8858d0242369c3e88f8b19422a6440e4087993632441778aa91db23804006863b0c86320c406837500ee1312040c4b50bda17fc6508c9f00fb1fb46f7407399363244177803102c600b425a85ed0bfe18346508c9f0896320c039828109a63cfc7a090a1192610641ba862b015101ce2258c830062058c08c915d0fda019607d8c8e805b326c64882ef005a130c6ff857109be13e427f85471c963d0464f8c851f16328435d8ee8805b3244209836f083231ec64f8f3f1f1e159423140238d8a1f0c3df87b50f661e943d78797193a32146398c8f09fe008c1b9868703e200b445f88ab1922325c018851f0a9215642b285711d0e424479f8c8318f6324c366862b10da213c32781e310a6327c3198c9b133617fc64a82e5207d00b63d98c9d0f5e31cc011868703e20dcc3cb8c8f0f4a32143da8c6f0006319c6358c99005a326c17881630c163ec42ac85650ade15c48328025098a1114261845500ca01cc848916f18f603944cd807d0102) ((.seq (ReplayFast.packedGroup 6 0x7ac64e8ca10bde0f3c1f785dd0a2e004c362861f0cca017c0418d9f0b8a11244d7809909f213fc64f8c85154a1b4c6438c7b192608dc01f9028813326bc64e84270842326480f836903d617bc1e783f318de000c0008c6718d60c5c18e823d04ca096413382f511a22234199918107fe39bc256804507b1020e10b87f51905017e04186611909015664d805500be22fc461809880bf326c02a80a9192e008c21a904f058e31cc3108ff900261b1464c836905e2017c037800b1dc601f44a68819193e061c54d838b047e32748cd842b09f216ac64889670b1902a645888af013332742158c9080bf328464c83691936015421a8c730c420b1c82780230d8a017c45d88c1015213a404c80de8153015464d82c70d8a008c21a8c730c42017c460842b117622c464c8ca107460da48278ff90dee004c09480990c3e02a42ee808102ca056425d881719062a843f487f5193e323c297858682530b1c4608c9b086a413c0118c730c421bdc36281291542050e062882282531b140118c9b1942413c06f83f107de16ac1f58c99074617d41788435058e31cc31086f7193e0e2c0438c7b0da63214283812910423ffc7cc8c8f0972400404881319fda320a094cc9f19420e8c64d85f5209e234c43e823f0e1a3e0c25c90e1200218f44de8fed0e72320a054c8c1193232841d18c9b0bea0bc463986210046004c362887b0c2e026430f83f307de02a464f8aa1024a28dc7d989e518ea183c32a869b0d4a24cc0948bdf1fe211b42634129990a020c30b865304163e32092cca110fa00243bc81098a622812054cc99193632842fa82f10716021c63d86d30c1e195434d86a5126642fc7f884c6810f128464d40818eb6032202fcc9919420e8c64d85f505e20da463982c7209e234c43e8c9d0856090428b8c91120a13ac31e8829192632544de838904ee17742b784e900be057c0ac8c831822322c64784ff1ce9017e64d8ca1091632744b48e2f193e11ac2048c7b0c8e321427f854b034e070464781db19c5015664d802300261b1402a8c9d118622c446488cf1932325c64882f100be3284037800b15260f142258c83010231cc01880870c0a327c7128c7b0152003431d8643101a0dd40dd8f6e8153017c650800b0d8a015464e80231186326464d88c9119e22c464b801300de0f1404080870c0a327c7128c7b18e62a4c2258c8305e222ec771912b030e1c440498b1b0fba323c3fc87f7190a03ec08e843d01b604ec0a784d30d2e382c66a864b0151021e6488c730062002c549844b1906326c64c82f1011e3954771912b192a323c0438c9f07164004407408180aa327402f8ca11526002c009806f1936230c64c82f11162325c45d80230d8a18843a187951dc6061c3fb843d0d2e2c6c0648c9f0f9618141c58c7b0102116202fcc9b00aa32744618c9905e2232464888b1192e233c2fa810918e602ac02f84e9001a190c50e835a8213015464e88c31932326c2fa82f11162325c46780130e86017c084806f0016061c1e28a7f1f723fc4762405f80aa32744618c991162325c1d18c9b0bea0bc44648c91119e008c36280ab006213a426a8f1b00be0d6c7dc8f81071e035c64f885117be1c44550840918f632140d4881682131d0c3108055193a230c64c8c9b0bea0bc44648c911162325c46788bb00461b1405b80df0b5613a406c806300ce05940af8e551032338c4108c7b192a288464f87d7191640047c140df99320bc47dc8f8101ae0bfa06cc743193639dc7d48123192a400463d8c9f0faa2a8441140b78e86188464c8c9b0bea0bc46488c970d8a0264274840d00e6320c031806702be322472a8c7b1926325431588271b8502663a18621193217d4178802300261b1443d861706b63ee47c0838f0712035c64f8bdf0e222a8463a88170dfa2c6c30f40739932325c1d18c9b0bea0bc420684c51cee3ea40918c831fe232548008c7b0fe224cc64f899b10ea001c3ea8aa114c1015664d802300261b1443d887d06e6015463986210e8601cc04c8ca1016e036445f88ab118632444c18c9705de1be4059851701be04942b88d85193e2aa441181090c3d049664d84c5099605941b78ebb193d042665085170e86326c01188d310f631b463485df0ae236146d38c9f0a0213fc75d8aa9190a086478e86d30cb20d246478999147e3c8206fce69127e3fc206cc0b701323284362802319360154639862100e61d0c1b98c9905e2036464b88b1114a22bc33c80df19221be4084882102ca035c09283cb0ade13a458a81231915049664b8ca11936234c43e8009104a1f041d6808d1fe2225c4dd851b0dc22822091cc9b098a39dc7d48e69192a11ac258410998e618843a180230df21b140098697192e326c64c82f1194201cc1758c8f21d6043410a8519011a1cb40798ef51d9e069c0af8c8a81e71b1424590cf192a196432e8fc1190a324c27f8389046e3c4a06ccc9b19320bc405b809919421b14011805518e61884039874306e6145c08483a301b2327c07988b1144a287c40b882302ca40e410c8ecf19063fc43f8893310ea001c53140f38132328464c83a306e61b140118c9b00aa31cc31080730212145c17880b70e86151c079882102ca3c7410e8ecf0243451c64740f381323284362802319360154639862100e60dcc0848da709fe32641d1851705e2) (ReplayFast.packedGroup 6 0x24445888c1192e0bb480f801900de38ac1e88c9507e20fd4122803b008a00c41ae9077135204c2022c01300de015464c88b1192e407c46082ed155a22ec1b4874700461b1443d800918e6188437b8ff9129a3d7c4118081018a1a5c64f86130c1241bc4fb80a3146d00ee4588c97058e230402a8aad06d21d1c01180130d8a14f404c905718e6184c31086f70d2e3fe40408bdc8033015464c80911162325c80f82c711820bb455681eb06d21d1c01186c51942040c21b8423085200ec03f864b0c7e274c00c835b1f020f442fd8c9f00b6019c7d18817190e1c441ba840918f61f74642823701b60aca00cc0550e8e2ab44e98ca111820bb40f580230d8a0fbc00c85fb0bd2205c64f8725190e0dd42048c7b046e346a00cc3e507e217742d58ca100aa41dc4d78747155a274c04188c1006222c464b901f05da22ec0f5836900461b14637800318ce31ac1a485c102ce13b42978a37191e047c3f48c331906058406b85bf06b2327c28481530aea04242c68e6f03ce00647ce804707b500ee16380911182040c0188429084610dc6508055193222c464b901f05da2ab445d81eb06d21d1c01186c518de000c6338c6b1ebe208c2fd80d703f2419c1ae85ab0bba0fc41f1907706b2274c4d78c9f2006031c7c18df50b1e28dc64285750a621f2c2e08c7b028e08246418f9d135a406c01d844d008a36f203fc2c7012223040818437160a10a42118ca11616015464c88b1192e407c57882ed155a2c344648ae111762ba457581eb15de0da45768af315fe1d1c57a802315aa004c56086c50f862b8c4128ae70f822b7c3df8add11a621ec30b8c6918e2020c56c807f06b63e041e885fb1612327c7d18adb102e3cd43a08c870e222b2c63a87dd16362b945688ac315ae2af430f8697158a365430986af158e2afc3bf843d15a61dc43f4877d159e2b34641870b160628dc2538ac91492279457e8b0716022aea03fc8c10062328417688b1192e015455688c9117607ac1b4874700461b14637800318ce31ac1f983e307da01fc2fd85e9102e327c3ee87d50f9e321c63d8c851926056c01f80db046e04cc1eb808904e2117c462407f87da0fcc2ee8ca10106230401880551162325c80f82ed155a232445d81eb06d21d1c0118c6f0006319c6358167146e05ac64389e313ca324c6428237062e0c84138807f05ea09341978e6f0b8211242e2416b87da0f941f985dd1942020c0188055203e0bb40f583690046004c3628c6f0006319c6358c9f0a12042402f86970d5e10f43f48c8302aa129c2df83490b0e15d42b98e6f047a0c84197827082cf32840418c9710fa00242988a050b821fa42538c828213327c1f985ab0e8e0c5c11b8c9310de1b044e98c7b132207942c6410399423264163809111820bb44588c9700aa2ab40f583690e8e008c00986c510fa002463986210dee3fe408181251ebe208c2fd80d703f2419c06280810b560fc464f869702a616342848a370f0604220a9c8b1192e230446490031faa274c4d7882d0646014422641259932230417688b1192e015455688bb03d60da401180130d8a21ec30b861f024a020402f8a3718661d8406b9067190a31d432883f30a163e34873410380aa1d1c01182c718e6188437b8c99012222c464b901f11820bb455681eb06d2004c362853d0a820f4c2d585dd07e60fd40818f5f104607e40628081193e1a5c7a686132006415c7fb41038a8214f429f802300aa1d1c1638c730c423fe465088b1192e407c4608aad117607ac1b480130d8a040c30f80831866017c2e080d7062e26bc132814d86ba2752048c2c719320da402a87470046004c3628c9d013231cc31086f720663fe425b8091192e229433c86970102017c0a68a9717b90536213842119320bb40f58747194217bc0a6882310422a9409c86d8829b326465085ef084e108417682c703d61d1c637800318d62094041814b07a617741f98139154a3af464380d719260d6411b882d062e0c7c64a853909e617042e2849706fa39ea09ccc9f09f204e20a5cc97000220943e08c71075a023444b87790d5904e664f8c6f000631ac41285ab07e60c5c18e8237192621bc0f18c7b029604e422e85911bce15cc73d414b993e31bc0018c6b104a37d40fa40919932015464e809918e640cc17680230e8e0b1c3108ff90dee07ac1b480130d8a407c048806f152e38ac1e8894d0b560fc47a388230c2207e40628c9f1e9a400c7ea89db026326ac0984099886e11f421d4091858e01543a380230d8a31cc31086f70132024464f8145954a050a048c0550e8e008c1638c730c421bdc64c901f06d207ac64e8ca10bde0f3c1fa856f0bba145c18180130d8a13e42a58091028a19e434b8081104207040d78c85236a323a0a2c0552066188464c901f06d207ac64e85ef079e0fd41f985170046004c36288d104ce098418b833d00be184c34b4091993a13e402a8c732066109c21082ed00461d1c16386211ff232842f785170606407c0f5836900261b14637800318d61f0c3df8883110a2294440895d0d2e1e146c18613191e32f482b8341067a02443ba8cd7192a0c1c17a830b04be320c4168cbb0296342465b85750af200d46828cc5080e05ac67c8cd919da3394670806719b6332204ccc73004601543a382c70c423fe425b8c9920660bb437b901f06d2))))) ((.seq (ReplayFast.packedGroup 6 0x17742d58ca100aa407c0f5874718de000c6338c6b193e052c01886cb1e8209b4135901b049608f411d8c83028e04aa0a5cc9f0046015401b8aad0e8e1b140a58823047e32647af80d700760fc42d58ca11162325c0f5836900260024639862112da02cc75481530102163434b8509146e14c446c414b993e00ec01b88b1192e32644648c9105da0da400c83ed1c6617742d58ca100aa407c0f5874718de000c6338c6b0106032401886cb1e8209b4135901b049608f411d8c83025704ac4d7849920aa39bc8018df482573284637800318ce31ac2e083490a4a34fa092d01b1906324c64a874718da31a43e187c10f7e04aa064c055004631cc310896d01660494754403b87da328464c80371192324417680551162325c80f8aad00320da43a38a290bde00ec6438c93046e3d8c1398061048a10cc1ac403b994232642f78037145217742d588b1192e01545568747193e00ec7af8c33010608fc6cf91851e9900ee00c8c990bde15bc64f84f9015a00dc51483f10b56015455683690e8e035c11181531e9900de00c8c9906d201543a3802300261b146368c690f86209464e803b00de00bc06386110c0245cc7a38ee31ce2327c64787f70fb240bc64187cf1476321406484ff034e00dc64b867912421a5c798864b21ea29647664037991e32641b480550046004c362843d006e040e3108696818f32640f583cf2336407c1719021192d00be64e8c9906d201543a380230d8a20943e0856f005e184430091731e8e3b8c64f8c8f0fee40bc3e78c8509fe069c2a4832b0a46325c33c8102805f0fb42b78055152e327464c83690e8e008c3628c6d18d200bc64b88a5115e19e48108c911f7e052c7d88031190a3cfc649886f018e1f3c1ba91c9104618a419d40c7992621bc0f18c7b0b562a5c009806f193a32643a380230d8a1f0c3df8c9f018e079402f8f4d18ee46320a5cc970ade2a5c009806f193a1d1c01186c518da31a441287c118e6188434b805f018e01f458d8b1510462ef46428c8f0cb206bc7788f790207248444b40c79932325c81082e30ade0fcc2d58c9d03d631bc0018c6718d620943e08c9f09f231fc2a7831d047a08dc2778a0105f2324c44b82f710de038c1be91aa805f15bc64e8c9906d201543a380230d8a00bc8198c731f62052a017c56f002601bc64e8055193207ac1b4874700461b1417680c7020600bc0a5cc85026213e464f87cf1dc62ef40354131993a153c1a38f8b03963d1a081c56f193a32641b480550e8e008c3628c730c42040c03e8b151e3a321464787cf1779040e2b785ab152e327464c81eb06d21d1c64f84f90a9e0d1c7c585211e8e208c58a8223190a3d342c890110f9a400c63d91b11926214443788811202038c5208a84818f15bc02a8a97193a0da43a380230d8a01fc6c3835f18e6327c8db862100fa1fb4035cf1d191d00ee64e801900aa32640f583690e8e008c00986c5104a1f0465085ef007601fc1e7806b203e0e7c1d383ab075a023464b8c95203626bc45288af0cf220b46418c91112e3fec176851b0c720f2436c869701a2017c0678c9f09f2031c2a785bb042e16c42c8823f1041033e58d8ebc818f320c6508c9d18de000c6338c6b09f2153c78985e10aba08f406785bf018101fe64e85ef00aa07ac1b4802300261b14637800318d61f0c3df85ab0ade0fb47d88091192e2294457867919220bb40188f3f04d6324c11e823b10de078c63d80c718ee0dd44298c9f00fe11ec27c8f4d1bea16542a781f30aea14540fd40c799260bb43628023193a17bc2b780911f623214274874700be196403f8aa50f9e1304836882311ce072c8968547013314646474091993a3ec464285171b0e151c64f81cb21f900ee64e8c99194217bc02a81eb06d21d1c01180130d8a21f400488250f8231cc310903305da00ec1ad83cf0db2325c1d6808d0cf2225c34b851b141202443bc8821103202044e18fe8812331cc31080550e8e008c36286f90dfa270c04088168077326402a8c7320660bb43108c9d194217bc00c81eb06d21d1c01180130d8a31b463485dd07e615bc274803b12e2024464b88a50cf21a5c02f807f154a2c6c411881701062c5464286590132028c280807b0a8e01e40d7808d191e27044d78f2114ca28fc2e3407b992e31b463488250f82146428d8c8f112e01ec79040799942020c5528c9d18da31a42a385c50b8206bc64787e91e42320c51f80792301028e64b8c9d18da31a441287c10a9e0c5c28c851b046e323c44b84c110ea3c8204cc2ed193a17bc6368c6909f231f42a782370a32324c2608c8f11ce3c82048cc9d193232842f7805503d60da43a3802300261b1480f85171b4e361c28084ff193e321455287cf20da208c06b8f1d043239ac64787e91966320c3329181111a234201dc3ed07de326402a8c7320660bb43108c9d194217bc00c81eb06d21d1c01180130d8a1bdc7fc84b70076325c45288af0cf21a5c02f808100fe2a946438ebd1926035c11b8f6304e60164153902910463284469887d02960d644168c9505761cbc4dc407f8ade0fcc64e85ef03d6327c27c8c7d0a9e08ec28a813880770fbc2b785dd20660bb464e8ca10bde07ac3a3901f0a2e369c6c3835f09fe327c6428aa5190e46dc3698c93010631ec11b803f230e170200cc055193207ac1b48013058e) ((.seq (ReplayFast.packedGroup 6 0x8c3628c9f0bca13e40448d870b6217842b585650ada00ec7e88823047e027c17082e72036320c103814b0305027e64f84f91942179464b8517001e2acc3a380130d8a026c80d8c83040e052c2c6900313a605ac4eb409b992e32447198ca118de000c6338c6b048a3d041d98185067a00ac10082090c26027c04d416b9942406c36e816a807700644618ca11156325c64f8c9d0112361c2f085b109f2179445f8c9100aa003c559874700461b14041803b05c20b9c0a581e318f607940c1c58d2006214405a8939234900ee65080830032230c4558c97193e32740448d870ada15942f085b109f2179428b88bf192201540078ab3118e1d1c01186c518de000c6338c6b1c6606140a5803b00623cfc136826b03c6092c11e823b18f607942c68591088e36320a5cc951942179428b800f0f861f041c9839b1fde45a431a89af10c500ee01d8c730032231c45f88ab192e230c64e8ca10a2e327c0448d870bc215942b68083030a324471985b100aa2acc3a380230d8a060c0a54185992e32447198ca118de000c6338c6b048a3d041d982731f7600ac2c3823b092e12747374183918632844558c97193e32746c385650ad617842d8800910f622d427c89ef0bca145c45f8c91001e231c3e187c1192a05ac43389d710c624e480186350b1a3fbc0f4823700be3c4a0b5cca1192226bc4e085c1076e3fec31a80b5046e09cc1968320816b1f0c3df916a807731cc310803b193e015400c800f15661d1c01186c51f36274c05986f9006e12dc05a414b9942020c64f84f90bca145c648800f15661d1c63780010c2e319c6358c6d18d231c479a8817047e16342c89003088e275c1fb89af1ca617048b48d79076e0ecc3558d711ff635ac35a8d630d3e006c46f8bfb192600ac79f4089807600644618c9d193e13e465085e51156325c28b88bf192201540078ab3118e1d1c01186c518de21ec001861718ce31ac16384370842109c7cd89d318e626bc801862108721be401b84b7016a3f44411871318ea1f1436b814b0b1a164c1cc80891f3a32541da80490412091417085d8829731ec0ae8c9d09f232842f2851718de000c6338c6b0b3216c42f18de90a9608742e08349076a3e7205ac055193e400c65089af1186327427c85e51156325c28b88bf1922003c55988b5118e1d1c01180130d8a234c000887d18e2020c39786ad0c3e320c4dc87e300be020440b8157011216342d3859b0bc608dc0a091691926013442580b4811331b463483930736324c7f789550c52374a01dcca10032230c64e8c9f0bca22ac64b8517117e324402a800f1566231c3a380230d8a252c176803b1b0e0d842f0856500c2035c7a08f3f1032049404191688077407c17681eb1942327c2f28517001e2acc3a380230d8a0b1c21b8f9b13a631cc4d790030c4210e401b8f4d0b56178c1ea916901ae020c40c4037847e211c40b401980aa004c3e187c119320da40f58019006e22c44648aad192e324480f82ed007601bc1e883ed0112327c0a98a29029600c41ae8f411e7e060a044c089193200dc4648c9105da0da402a81eb1162325c80f8013007601bc1e884e907da2ab400c874700461b143e187c10c0218240a5803106ba3d04240816b1929022664c803711923244176836900aa07ac4588c97203e004c01d806f07a20fb455680190f861f0404481531452052c0188f1b1caa0d740c1cc9506ea05ae4d391be82a732443a38e2b190e038e64a8c93048a08dc1394089993200dc4648c9105da0da402a81eb1162325c80f8013007601bc1e884e90b562ab445d80190e8e008c3628c6d18d2327c0448101104608fc0a580311e3639541ae8c9520ba24ac49180e31f22400c7c18c84829700ec01b88c9192222c464b805518e625b47158a1b0089040664c8c9105da07ac80f83d109d20f8455687470f861f043f9894d0fda320c64780ff1caa0d7464a8e2b134e218c4b6863518e6172c24040ff806600c47548c728113327c64c803711923244176836900aa07ac4588c97203e004c01d806f07a20fd41f68aad1176006401186c5145213e47158109192a017c72a8245006609cc34b83050c260d0a01dcc99006e232464882ed00aa22c464b901f155a22ec00c81eb06d21d1c01180130d8a328401d8f8107a60f4464f85ef0bf6016c030805300ce03440668fa302861c440678f5f186631ec64287dd01b6040434b8c770c9618841ba82371ec60ca41408283002a022484880f502660bd40d1845f08ea323c07f9126820331ec06d87dd01063244176805503d60da4637800318ce31ac357843d205e1fa405f8c83017608dc7b18329050a0a0c00a8089026604dc17a845f08ea049c07f8405093e050207fcc6f0006319c63580fe817702ec649403b9942326401b88c919220bb44588c9700aa2ab400c83690e8e008c3628c6d18d20fb401d81010bf617a47af8c9f019200c47a08f3f192a47244168745234a0dd2080c03b07da0f846508c99006e232464882ed00aa22c464b901f155a00640f583690e8e008c362800110fa31b46348c710296050c01886cb1e823c6c80d8c9323920dd46418c8711ce18d44b68a131ff604043a289330b961ae43588787191d050e02a8aad0e8e008c3628c73019218844b681430165052e01b88b1192e32644648c9105da0da400c83ed1c66) (ReplayFast.packedGroup 6 0x22fc45588c31566003c6488c97193a005c80e82e1048a006c0a88237020609cc2b2809f1fa246dc41187cf190a13fc58a85491642184429082a31b3a38d435e409f803222fc6488055002e4074170801b02a208dc46388ab192e09143a38ab31186327408182730aca003c01186c50fda073c7c5809f191e04540988803045a18442a489550a0229b45314131839e1fdc6368c690f8620941988eba822b32742a78f1d09fe3b64642410380461b14044803b018a2f7200dc0191156325c45f8c9100aa005c80e824505c2230c64e800f1566231c3a380230d8a31b46348c9f09f2027c7e888230c0608fc08181110b42159416f854f02622c54288851d18e632148088c7b00360e2c1c9839b0d7a3fbc3208f908037327c63780031e8616442c69003088e11cc4eb84031352452c00d4111993e08fc64e860309f2324480e824505c2003c559874718de000c6338c6b0f863d047df827300b20144031802b047608dc14981e318f6044400285b10ab615a400d838b07360e140c0885112aa400c48e8593026a0b4422882908037327c0018c670f8616442c69003088e275c4d389ab05960b3c1d78290800b31a4000861718da31ac6338bfb193a327c30184f918de234c43d800310fa0024638854f162a1444290851d190a258473787cd0f8a334c7298d791ae235ac6b1801b000a246c542857f1489044664e8c9f0c0613e412282e10006319c3e183b31b4e2fdc2d885691bce3e1416a84970521040e64f802300aa006455987470d8a027c411823f1fa222ac64b88bf1922005c80e824505c2230c64e800f0026234c43d80010c2e31b463482c7086e022401d8f9b1c56274c8208c7301021c4c05286ef021a26ac8018c8318f631d434b899d0096055c3e286d70cce18dc34f864f1216237c020895502660b644a0409f8032015400b901d118632744558c97117e324445a88c70e8e008c00986c5129a1fdc3f68f8b191e10f401d809f0c063b8c08185650a1a06cc63986210dfa020434b410399220914170802300261b146368f41215200c434b8c7300be0c9a04fc02300aa1d1c00c88bf1922230c64e8017129a00ec4558c970fee1fb421e8c8f1f161fe427c901d048a0b84009806f1566231c362854f0ac615947a090a900c600c434b8c730dfa00dc0408ee3035e08ca01dc437217609e200bc019118632744558c97117e324402a8ab3118e1d1c01186c51942145c01d815105ce08dc00b8fd1164246dc4118f8f0fba03143e78c7b190a057427f854b0ac615940448f7504e608cc122917881130b1c21b91bc802f006445f8c9100aa00ec0a8823705ce22ac64b88c3193a328428b800f156622d446387470046004c3628089002e17bc2f88ed9019e321427f8035048a0ecc1398565069a152419e81c50c26040c63940359e6a31b46348c9512123fec4aa86b501e1005e02a8019118e22fc64888ab192e230c64e803b011232840418151046e0b9c0078ab3116a1d1c01186c518de234c0018c6718d600246368c69002e01ac64a809f071223dc1ca838312aa36d448c8917121240bc01a85d50bc238cc13582731b4e3c74015824b0a0213f42798c8f14c639bc3f18582806b406c6418c91046e0b9c64e8ca10a2e31bc00187c30b8217144d78499093e275c1fb8409131626247298c7b1aee00fc6b78d691ac2044408a8565056e369c15284fd09e600d208acc91046e0b9c000861718ce31ac6368c691c6632c4135411198de31c46ad8e031a92350c60f86571a7101ae6508083193a145c6488245076609cc2ea85650b82369c25184ff190632143f4806b1db1027e02a8019118e22fc64888ab192e230c64e803b011232840418151046e0b9c3a380230d8a31bc0018c6718d6406c641809f0b9e17542f08e3304d609cc6d3809100a2018c015824b09fe13f427981151cde321424c8ed902823c742688110813f015480d8c83192a006446388bf192222ac64b88c3193a00ec0448ca10106054411b82e70a2e003c55988b50046004c3628c6d18d2027c87a814b100605ac2b28da7162a3c742808c85191e1fac3f18cb301e219648b48dd3230105ae02a8019116a22ac64b88c3193a00ec3628023118e22fc648815105ce08dc65080830112406c641809f21ea052c28b800f15661d1c0098c6d1c6609ac13980590056092c0b589d7135e367c8b485c112720f0419683371ff6323c30e8f1d0d2e15ac02f831e82d7406c6418c9502a232746508517001e31bc0018c6718d61f0c3e089c10812262443382a11272159c8b48da7093213f42798e6e8297406c6418c951942020c28b800f15661d1c01180130d8a31b46348f35019e242434b91810d5e37f204fc151193a328428b800f15661d1c64389d31cc6129c2048c7b1b3e45a42e0803f14b20f041508ebd191e159c78e4017992208dc1738c97193a328428b8c6f0006319c63587c309f20e4c6c38f130bc215ac2b285670ada005c1908e3304d609cc0c2829305e60cb402c901b0b0e171464184990b160a3c15540899942003c55987470046004c36288d310f6000430b887d18da31a463882c711ae10dc73189af18e6188421c86f9018a31d425b861f0e5e1ab475e865913721fac3f185f11e4203c46da901f01ae0d6201dcca10032230c64e88ab192e22fc6488055001e2acc45a88c70e8e))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x328464c85e9010607ac00b90f706c61d1c01180130d8a31bc0018c6b193a00ec21b80890842109c27c84d118e61bbc348868f0c261ddc647810d21d6146480d808d079e17742b783e90b823c3c2e2854b031e125c2038579034e05b43ac8c84802f008c3628c6d18d201543a3801700322a5c01788c7117e22ac461800f203a324464b8c9d05c2091422080451fa2208c60b800502a23e3c6ce823718f6255413982b71c2100160fc8c2d02ca305c64e860d0882324480e82e1001e2a5c3a38c6d18d2327c1b784f900ee13342598491190600142c683930736324c35e8fef0c6a18a43208d4a800b324412282e10b4216c4002407799220914170857109be00167df8273047a08ec00240459922407412282e1193a2a5c3a387f30fda3e2c6418c8f02b2124402285ff0c1a04c464f4045993a11046488747006a327c0a88115046e15941394035993a0dbc8238d84805f015400c8a97002601bc00b874700461b1464c836905e201dc1f684e9006a3d1c411861502ca01ec01788b11192309c64b8c9101021f243ec809f099a12cc05182451e8200c4639896d0089028e3e187c1192a01fc433409f8046015400c8a970e8e1b1400b801300de01dc01a882301021f5463d8f4717fa2c6c03d802f119232444588c97185a0fd464c83690f861efc241914d08d6293464980bb10de214c817863518ee184c3588ffb150a27dc82b40818032015400b801300de01dc03d802f119232444588c970d8a008c01a8f47184e2a5c3a3882303f230b40b28c990c2a13a41f685ab03d60bc41b48c9f03da13347c1858f0966321461487cd0f8a2a1c5418a1300fe32541228f410062011203fcc6d18d2248c495869e80f7015436280230032005c009806f00ee00d47a38a970e8e208c0fc8c990c2a16ac0f582c7088210d425e80a9003632746398045192e230431086f7048a031480d8c9f0b1a0434284914880ef32640f582f106d20f1c0698c9d0b5a232a01ac055003200d464f806b00461d1c00b894d003632641b483ed005e232464880ff1e7d01ae6368c691926472405d8a2c806b008c02a8747002e00644a6801b0fe6320c0ac87ed0fee32640f582f106d22a5c009806f0d8a31b463487c30f821efc30281ed233613a401784cd116223242598491192e324464a905d203e10f407f882d10c6248c78d86390c6a3bc464986970d4a215200dc2c7086a42ec7fc4019802e01543a380230d8a328486d8019118e22fc45588c31566324464b8c9d05de11042f6801b1fa2208c0b281050ae21334209836f18f63e3c64f401b9942005c00c88c3193a17b402a84411156325c28b88bf19220bbc0078ab3118e436c3a380230d8a020c00d8c9f02a208dc035901b1906056401a807711ee45a42ef85e1099a01ec2098c7a80ef005c02a8019118e22fc45588c31942020c00d8c9f02a21b14011874721b62acc0078c97193a110464882ef0bda08dc035803517e6200c28b88b500ee120c2098c7b00f617842b58565069217041398c29065a2994280832080f7200c64e85170e8e008c3628091162a369c08a8c73190a140464786210da6450c8dc876880ef324411b82ef1f4e084a01acca1010632742f68ebb006a04142f08d9e8037328464e85ed0882325c28b8c9105de0dbc6c285e10aca15b42b881850425006600b80551942436c3a3802300261b143e187bf19320da417881eb0bea006400d8077154a338c4118bfd02ca035c3ee87d516361f3c8cd8c7b190a0fac27484cd090611ac64980bb10de214c8178c770cce323c0d08e9c80ef005c64c85f505e20da402a90db0e8e008c3628c9f00ee32744588aad1ebe325c0f681650296037a03bcc9f002e32642fa805503d60da486d874700461b140ae84f9138a274404690e1079e027c2b7858d015a08fc1118820803700646508017193217d402a81eb06d21d1c01180130d8a00241638441086a12f40548c9d18e6050c64b8aad1ebe188475480b3193e037c4118081006e16ac34b858d0a1228dc61288d88033328400b8c990bea01540f582f106d2436c0418019003601dc64e8143116223240b18c971922407c1ad80310bba0fb427483491c2a1704292830880ef006c00c8ca10106005c64c85f500aa07ac178836921b6032464b80770db222c402a8017194217d417890db06d2325c03b816509d21334241856f07e6177440186c5004607ac457816b192219e44528aa50106004c03f8b1518e63214310869700be1964051850100f6299461485c680ef22bc6488679114a005c02a802300261b1473380cf18f61a5c63b815f0c9600cc0dd837500ee13320b5cc91154a1d1c61581ed102e399c52e8c7b2392037411b8c511f4d032664c81eb1942407c6cf85dd079d006e00c8ca1002e32642fa805503d60bc41b490db0e8e327c00d8c9d11622ab40648c9703da058c0a588d48037327c00c8ca1002e32642fa836900aa436c01186c502ba289400d415d993e13e464c81eb05e21d1c0f6809f0b1a08fc40b81650db2052e27484cc813f0bc42d585af1cca1332031c8d50ade361a00dc0191942020c00b8c990bea01540f582f106d2436c4e289d1011a43841e785dd09d201fc6cf84cd01ba31cc64b806318f640cc4578f1b03c5006600b8055088210d40648c9c802f01543a380230d8a31b46348019118e) (ReplayFast.packedGroup 6 0x3d40d18137191e1fa48968c83017e02ec07e8127018208dc00a4081993630cc5528747002e008c00986c511f20b4c06780808153005c87b82ed06c6008c00986c502861ae43f887eb0d6a1abc086869101fe192c8ca409f993600640228091154a3284041801721ee326417681eb06c61d1c01186c5013e325c4fc83f9022a326c00c80450122005c04f89f9191e325c1fc80a921ee32641b18ca107c20fb408283a70286035c0a5896d12d631cc0188f3f0b96324c8e480bb190623ec7e9414b99362a9400b90f719320bb40f583630e8e008c00986c5145e321c47c835913ca324c32582370d1e017c77e4143954a005c87b82ed06c6008c00986c5186640bc05d82371d1e1a3c06789e111f219b44b690c71ec504161f683e1002e27e46478c9707f2326c5528ca101061d1c87b80230d8a1f043df8c95203620b464187fd021a41ec79a80ff1e7e324c643896d0b9631ca04fc0a9193600640228091154a005c87b8c9905da07ac1b18ca10046004c362901f06b617741f6809f048a02cc8548a310d2222540b3409f802e326c87b8ca1193207ac176835b07da177480f8019008a0244552808306c61d1c0118c6d18d21f043df8c95203620b4641907b013e10fc4d7896d0b8231cc2978031191e3c6c14c40a9993600640228091154a3284041801721ee326417681eb06c61d1c01186c50152325c4fc83f902861b6408283d28287328400b802f19362a9404190f705da07ac1b187470bba0fbc1f083ed0256406c1d385c1135e027c4378873192608dc7b1827300b20aec153412b991e32840418747002e43dc01186c519061ff40868f3501fe06bc7ec8621178e3aa2054cc9b21ee326417681eb06c632841ad80c907da26bc054809f993643dc17687c10f7e269483d905512da26246398c9300623d8a048caa51942020c00b90f719320bb40f583630e8e008c3628c9d021600bc0488c9707f202742b786d907a63cd41d383ad203643ec3fe409d993a005c01180130d8a153c2a384ff190a1f3c75e81af0396323c73f8c728123328400b8c9d005e1b14011810b21ee32641b181eb05da018c009901f06b617742b780910a9e31cc28084ff0c42321434787cf0cb21eac03c80ce808b00646508083002e326c87b8c9905da07ac1b1874700461b1464f85e900c62ab404f8045192e27e41fc809d022b0f241e980d7020b0e9c79a80bda0361ff204ecc8f19362ab46508c9f0bd2020c00b90f705da0d8c0118c6f0006319c63585dd07da02741d38f0f018626bc24e8497017a038e64d8aad193e07ac00b90f706c6008c00986c5145e41dc2848076818732842f483a71e1e0bb41b18c6f0006319c63585c10b8614cc2968575146202f64b6896b18e63efc0188f2904d502761f683eb191e2ab465085e90106005c87b83630e8e008c36287c10f7e325480d882d0ffa043483d8f3501fe035c79f81e318f6079474e81ab0139011604f8c9b002e43dc64c836303d60bb400c8c9f00c62ab465085e90106008c1ad85ab0bba0fb405780b3008a28c2059c2ed06c625b44b590b518e502be64d901f155a328464f85e9002e43dc17681eb06c61d1c0118c6f0006319c63587c10f7e325480d882d190641ec0578e3312da31cc018826b04da08f411d824b0255027e64d801721ee32641b181eb05da006464f8063155a32842f480830e8e008c36284f9005e027c64b89f907f2323c0568c331e6a08fc3fe901b074e0f3c2d585dd0ade3d342e08551200626bc0d990df13b902b636c81af0ade154204fcca1002e00bc64f84f9193643dc64c836303d60bb400c80630bd2020c1ad80c90b5615bc1f689af0aa2027c054c86f10e620b4071409f993e13e464d8aad0e8e275482a896d200631cc2c681cb047e30ca031cca1193217a443e8009193a018c27c802f0a9e15bc1e98099875a01ee87d80559412440a017d1230131006664c8c9b0e8e328400b802300261b141638019154a00bc64e8a2f11f201542fd8c33019e2944802868e80ab00646508c9b005e327455282c7002e008c51789e511f228c487b8747190e324c11b808319320bb40f5836300261b1402a8c9713f20fe44fd807b074e0f3c2ee83f30b820c5c252805f0103192c347407b99362a943a38c87192632840418c9903d6325480d882d0ffa274c79a84091316035c63d834b2335015600b90f719320bb40f583631942008c00986c5203e0d6c2ee83f302ce0c5c44a805f0d2500be00b90f719320bb40f583630e8e008c00986c5007610dc04484d118e603143778ebd0d221b64309877707d2323c0d78e6080330b1c6508083193632640f5801721ee0d8c01180130d8a327c2f48019155a00bc5178a310a12011464b89f907f227ec02a83a7079e17742e084a500ef192c347805f1116042202acc9f0a12326c5568ca1193217a4041801721ee0bb40f583630e8e008c00986c518ce31ac64a901b105a320c3fe89d3094e02f479a900301ae3e648cd8e6b190a16ac1cf83ab075a279c2c68ffb0212079c31c908500be030c042404599362ab46508c990bd2020c00b90f705da07ac1b1802300261b1470d901f11aa17742e08167135e22547a59076805f020c64c81eb002e43dc1b187470046004c362803b0a7a150c21b808909a231cc37786910c261ddc64790eb032202341f483ce8033))) ((.seq (ReplayFast.packedGroup 6 0x17842b285c1135e39f482a8c73200600c42c68f3f03ca078c63d40798e8e008c00981cb035e31cc647862112da1be43bb879c8067005c64d90f706d6015400c8ab30e8e328401180130d8a0bb407a8c1b18b23d7c79a8083017a01e40a88ed91da2033c11b8c8518f61a3c01986211d1e31cc14081c5212102f6650901f074e27e487680bc80f3327c27c8ca100aa326c00c8c1b1ebe020c07a8017005e43dc1b586c50046042c0078ab30e8e01e42a885b10bc215942b385c101fa470203ccc9b00aa328400c86c5002e008c085802f18363d7c0418c3317c2327c03c896d18e613e40078ab30e8e43dc6368c69036607146478c850fd227e43e58793190631ec8d3895b2302237c2e08c930bc60e4203cc00f15661d1c7cd89d318be31742e085e31e99015664d801915661d1c00b90f71942008c00986c5193a042c1b5805502a20b9c11b8079014e442c7e28eff0d862384044810500f6049e4118b1b205e0456358869280f7328400b8c9d005e008c00986c518da31a40418fd31e42320c64781af0a8e3bd42b284a31d1e3254348890d1d2901e600b8c9b21ee006402a815105ce32741b586c51942008c0858ab30e8e07ac07a807b00f23f4405f80d71e1501e600b8c9b003201ec64e80f503d643dc02a8151046e0b9c650802f06d61b14011810b001e2acc3a380130106045487a86910d1e184c357805f024e2fe460e8f130a0213fc03c81378cb2321203dcca1193a00bc43e8009203e0ef403d40799006035c0f583d50bba15bc03c4127993a0dac6368c691d763b6469d86a3190a087c27f895b0a9e2424483856d117a325208ac019193a03d464d81eb002e43dc02a8151046e0b9c650802f06d61b14011810b001e2acc3a38f9b1546398c4e989af18f6102401f82a10bae159c6cf809d192d01566508017193a00bc64d90f706d61b14011810b0032003c55987470026327c27c8055014e442c7e2839b10ea02242a785b10bc2041408a89af0b820804103821b191e320c2c689ad2006274c87a8691180636ea08acc9f0736327427c8c9b001e2acc3a380170046004c3628f9b13ae43d4801868f0b1a1a9444481e511fe263c63d4105a21e1532044cc9b15661d1c00b90f70046004c3628c6d058e00ec21b80891f36134463986ef0d221a3c054805f1112186c4114055993a327c27c8ca1002e00bc64d90f706d61b14011810b00321d1c0f582ed01ea153c2d885e10aca159c2b780fd00aa020c7e880d7040e3cf483540fd85da07ac64f800f15661d1c801858d047e079440b8c7b17d2078c4c782371ec6016415040559942005c64e802f0d8a326c011810b0032003c5598747002621f400489d313ae43d44d78d9f0b82325c1de8c0300a903d664d8ab30e8e005c87b802300261b1463682c7007610dc0448f9b09a231cc37786910d1e017c0548fd110462fe430d40a9800231c43bb86ac8033326c3a3801721ee328401180130d8a32641b181eb05da00640228aad1ebe208c06b85fb233615bc1f0807701521f543e78c7b190a02fc061862112da1a3c47c8b1a818731cc0188d26817f008c36288230f9e321400b802f236e34da054c017193643dc64c82ed194200640228f5f0bf60d8c0f580d723360fac01187470d8a2ab441181f9193e02fc4fc8c8f040202a44b68c7302c206ac76e40a98032326c0228f5f1942005c05f89f9191e08040548c9f1932008c3a386c5155a208c87b82ed0bf60d8c0f580d7233601dc1f685dd0b56038c51789af023e030c7fb40bf8152328464c8c9b003201147af80230e8e1b145568823002e43dc17685fb06c607ac06b919b00ee0fb42ee85ab017e02cc80d80af028e320a05fcc9b203e0fc42d58aad002e43dc1b187470046038c51789af023e274c416835d192a01447c240a9993e328464c8c9b003201147af80230e8e1b145568823002e43dc17685fb06c607ac06b919b00ee0fd41f6856f0bba16ac0178bed09f202b42a88c8f043a27e40578c05030901de64d8aad0e8e005c87b802300261b141638077018a022404fc2d311f2192c58d868e80ef0b1c2d585fb19362ab40f5801721ee0d8c3a3802300261b1464f809f145e142408f807713a5027e1638c9b155a1d1c00b90f70046004c3628bff007614fc21b8089021231cc377805f0d1d011600b90f719320bb40f583630e8e328401186c5193a042c017804500c6327c5528ce3236e3b2436c4045993a1d1c00b90f700461b14044814500261b1400b802321ee327421b8c730e8e00ec04486ef0d1e017c2138421194200bc0858c9903d60d8c43e8009104a1f0464f84f9008a325c6018c8f141222741d683cf0ade04e484f854a808b327464f84f900261b1400b802321ee10dc639874700760224377868f00be1a443098427084200bc0858c9905da07ac1b1901f06b616ac2b783e70a96011441080d7035e07046478c851cfe3a5c83782591df9011664f84f918de21ec001861718d631b43ad86a30c3608fc6428c75043e427c7a6859101de1c4c4288c8f08b615e42b9817b0eea390200ccc9919361d1c00b90f71942008c3628019008a024404f810b0bf60eec61987111cce1f743ec8c85010225b400ac015028602a4876401598f631cc06d8c9905da07ac1b18c6f0006319c63583ed05020a0c1e8805b00c2019c06880cd2122) ((.seq (ReplayFast.packedGroup 6 0x27ac7a180e102ea31ec3b58ddb02d20aa4150859506fe0af402d84cf0079007e36280170046326c02980a70032015405781611566442c7e28875193e0e6c401807919420a7487b803100661efc3e0800f20f61d1c02b89af1cfa41548018085003e16cc0658f3f0b420a042c78595027242b411185090d4a321408b8a35176a1d92065cc9f0736003c55987471926078c4788c7b027207942cb858e810b005c7e2800f21ee008c00986c50f861f0417082e7192a324c4868863039218e44208c8e803f326c64f80550e8e00640078ca100ae26bc82a90031cfa005c0298fc50d722acc88588750d8a04141cd8023014e01e414e90f7015e00c404187bf0f8241ec0098c6b18da319c6348011199a371c6378c71003e175414085c5027215d42bc85770cae23c435283f719261a4c72982370c2635dc7b08d6f009e016c6b4827f1ac230c200fcfc510ea327c1cd80a710062acc14e803118de000c6338c6b1e7e09ac1368c93047a08ec20d81c911e2323c7e981390356320c2cb819d1a2212646fa801e80af1b1400b80231936014c053801900aa02bc0b08fc50d722acc8858875194204144018079193e0a7487b803100661efc3e0800f20f6030409280471e7e04ac649805705c2072480d8c8f010a320a023c01721ee00c465080830046004c3628c6b18da319c6348011199a371c6378c710baa0a042e185750af215dc1fb8e531aee35bc6b48d610272195c3528d590d2635443098df11a8235fc065827f008e01248354139a25a3f4c459412b814e05847e28875100600c4041800f18de000c6338c6b1e7e09ac1368c9303c608f411d841d039223c463d8c8f1fa6149c64180fb0b96053c597412592da2f1451840c1814e05847e2887519422acc0828803053a00c4041800f0e8e17042e785d51e7e324c0f181c911e231ec6478fd303ca06ac641903b01f63dca057cc9b001e1d1c00b802300261b14639862112da39f437c869109a202a2029c0790d8a005c64d80191566008c6508c9f053a020c02a800f21ee0d8c0f582ed021625b4639803100a6035c0b0806507aa407c1de83a7011a27e480d8ffb135e323c641804d010b06ac6ef4065993601544b68c7302c2005c87b803106c6327c3df87c10032003c83d8ab30e8e008c36283eb0b5617741f68f3f03c631ec0f28edd0356323c4fc80b3015d014e00b8c9b21ee015436280191566008c6508c9f053a042c4b68c7300620bb40f5836300f2020c01987bf0f82003c83d874718663cd411f80bd00ca021449e86b900a626bc2d990552006163c2d08f3f08d20492042cc9f047e0bb400b80230d8a21ec004895b06021aac64789f9225a385c46e88df0a1227ac64987cb0109014e64f893d00a61f3437a80c080a73cd4176836318da31a481a8dd30116241c64a82df07da325c7c2805307a9030664f823f05da1a9c3e98fef010b31ec1c885a11ec5019664f823f0062326c0f58ab319420a74041800f0e8e234c43d887d001231b463480850a0e14246428a350f961f3403289af20aa400c4ce80c1206a362464b8a05234e449a060c00f156631b4634895b2302237c3678c8280cb1f2c63d815b0f9a3cd401882ed06c632840418c6d18d2047c2e080530b9e175479f8c930116256c46f86cf0f26320c032814081170bb41b18c6d18d224f435c8dd308d23252042c2ed193607ac1b18c9f0e8e3284637800318ce31ac04289af20aa400c2c685a10b56178c79f826b07aa1714092823d01a203342bc85771f7e0302042c2ed03d60d8c64f8ca118de000c6338c6b023e170406880cd0bc617542c68de70b223cfc135826d204e15e42b9823d0476093c06040798d8a005c64d80191566008c6508c9f053a020c01987bf0f82003c02a907b0e8e43dc00982c71f3628bc51889d3135e1424801810b014e442c7e2839b110e041443a80790bc6175c042858d04b6098c1a9826903ca325c63d8df913f6078c4c78c951fc2176203ccca1010601e2042cc9f0736400c3a38c6f0006319c63587c3104a178c2ea85d70bb616342ca8df5215a07940f385750aee31ec0f1898f05ce08dc47f82a905420c5c19086a500b200e4042827105f60a5404582f704a20a3a085cca1193600643a38f9b135e01540118033002e2acc5188083001e43dc41287c106c607ac176810b01ae306408f901f077a0e9c64b89f91136406c7fd8c8f021a184c6418639009a3fe40ab81ab1c7d047e6d183d48217328464d80190e8e3e6c4d7800f1566274c02a80230066005c5188a2f01061b146198f35023e02f42f1807982ce27ec2e0403380aa326c00c8ab30e8e005c01180130d8a00cc053910b1f8a2ffc43a8079024e006400b8033193601e436181511566442c7e28875011243dc1b587bf0f82003c02a907b004631b463486b91e423f4c086812b01fe405203ccc9b00322acc00b803322163f1443a80890d8a008c053805518122ffc650802f21ee0dac085800f0e8e004c6368c690f861efc64f84f900f2208c0fc86ab11fe2fd40f18c7b027215442d885590b1a400c5558853018618fc6428dcd0d2104e60098c6d18d2072c0d781c118e6323c642879d0cce3e4203ccc9f09f21b1400b8023193600cc053805500323f146078ab3221602246048ca1005e43dc1b5810b0f7e1f04007907b0e8e020c03c85510b62) (ReplayFast.packedGroup 6 0x1efc64d90f70e8e0064559800f00aa41ec019801f1fa2208c01281511f1e1f243e782d305ce08dc63d8c85058e25b40618c73050200c41358f6306a6381464b40258046326c00c8ab30e8e1b1400f88231fa200cc02a801721ee32840098c6d18d2327c14e8025008e442c7e286ab10ea014c02b803d146a01a40328353192e3624448821f0d2501a60b081f9002e43dc6368c6900d20b8464a901b122e01e46418f91046a051c64281bd0465019664d8019156600cc00b805500461d1c362801f1046011c8858fc5007a28d402b805310ea328408286ab1fa2009464f829d21ee004c6368c6900ca175415b82df05020a0c03b80790102321410f80c30d2631ec3588dc48103325411b8161006221d41cd81f91936003c5598747194221f40048c6d18d21f2c6c48f9118f6325c35b803f08ee14c412282a1026a28146eb884d17aa320c4eb873d14fa0874726407998da31a448b8dd31f221f1c64280c318f501de032834d05020b7c2ea85a11936006455980550066005c01187470d8a007c411804722163f1401e8a2f146a015c7e8805302c243dc0188875194204143558c9f0736009414e81f9001e004c6358c6d18ce31a40088ccd18de234c43d887d001231c40f18c7b018632143e28d891f22347c6e98c970d6e1ac46af8c950a621a446b28245140a18fc6b68fbb068a375c05a896105e6320c80189c11ae616342c787370a0615d47268d7b043a35f424e85c0807b21d4443803c80cb005c64d90f700322acc02a803300461d1c362801f1046011c885805300621aac7e28ca11fa200943df87c1001e41ec6368c6900ca087c3e28d891ba6297a032cc9b00322acc02a8033002e008c3a386c5003e208c0238fc5221621d43df87c1001e41ec87b8ca11fa2009402980311e7e324c083803d145e28d408280130f861a3c34986390c7e1ac444880b5192e24bc4e08f4110c500f664f80170046004c362887b001231b463485090079015e35580170046004c362862112da1a3c517875f043d014e3558747002e008c00986c518e618844b686f70d1e28bc3ae821e808f328400c80550066008c3628c9b0e8e007c7e88ab31046009400b8c9f053a003c87b80130c2e31b441287c106c607ac1768bf901ae011c1ea901f077a0e9c64b89f92206256c80d8ffb113627ec6478c83021a18e430980ff0d1e017c763875f145e25b463981ab01a9011e00c80230d8a326c3a3801f1fa22fe400b90f705da0d8c650805500662acc4118025193e0a743df87c1001e41ec2d583ed03a225b40328c73028e08040188c83191e09b480d824513f1009664f8c9b1566005c01180130d8a21ec0048c6d18d20b1c5178509004a442c7e2888710ea00f64f58f910ebe0452012cc9f0a121b1400b8c9b1566008c14e800f21ee004c43d800906c607ac1768bf901ae01dc4f583d50ebe0ef41d391830d1d007e3df87c11936005c00c800f00aa41ec55990f719421b1404180af0062007c0a88025100600f4163896d008e442c361812d11c2323c7e9813919060a0479f8353192e37e464a84a30109011e01e82c7004a200c00b8c9b21ee006400f815105ce015405780311942020c3df87c1001e41ec559836303d6035c2fd8c1d1ec60fb41ea901f077a023405e910313821eec5068a64807b009400f803300aa326c00c800f15661d1c6508017004628bc4e98a4f221617ec08540259936006400f8151002e43dc02a80af006200cc3df87c1001e41ec55987471942008c36288d310fa31b4634810f1866020479a8ed91da20d8c3ee82c712da321463d8f3f02b600fc06d8281050604cc08b898d0346275c64789af0fd21fac4dc80f11ea1007e00b8c9b21ee006402a80af0062328404180330f7e1f04007907b15661d1c01180130d8a31bc0018c6718d6327c14e807900a6029c8858fc50736041443a86b902c2007c1a98243192e27e46fc8c8f192a06ac1708047135e128c73e90551906400c7e988f10d4a324c3498613112228d4284805704de168415b8281070e163415482a1004a077411382c304fe00f202bcc9305c2327c637800318ce31ac15d824905920aa42d1858d0b2a07741138577055a0abc01e4047802e326c87b86170002006436280531566007c1a98c971bf23254170805513f2323c1218fc50d72442c43a8ca1020a327c1cd8023014e200c03c829d015e00c404180330f7e1f04007907b0e8e31bc6388c6b18da319c6348011199a371c69e8d471a9e234c43d887d0012015c09289fb0a4e14b40238a3512c209bc284888713d60924042865711e21a9435487fd1926032c2e682b10b8615d42bc857707ee35f47038e531abe35dc6b28d6f1ada35a46b98d611af6307c238903117f5032e647852d0a4e06ac0b08c9f006231bc469800318ce31ac0048c6d18e2046408b818b01c21d3c3b5817701863a440728c7b1cde376c391828d0aea16343828414810b05847e98feb0271015e00b8c9b21ee006436280531566007c1a98c971bf232541708023014e015405789f9191e06ac12181611f8a1ae488588751942041464f839b100601e414e8031010600cc3df87c1001e41ec3a3801318de21ec0018c6718d600246368c690b82178c2e685cf0ba217542eb8daf04de3f4c476824911e21a943548c930d1e1a4c31086131122045c0c98a350a12))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x31b46348c730c42420c348868f00be012402e8e6912a638c471d810511121a94763887502ca3b3c8968fd3005e323c086853304050176415886d192a324c24582371f4e132a024c3bf193e0dbc65085e711a621f401e84cb09d2012436480d707aa016e1de83a7011a015607c89ba8093327c1b78ca10bce31cc01e84cb0b5e020c557823f01d23d347c18509190a28d43e5875b0efa31ec37d8c8f02be43ac299808d1d9d00f673489451fe1007e64f80170046004c362887b0012413c1639089086a007a01bc033193e0064008836f1942179c00b909300461b1464e908b005e13e46c285b10ae203a40b884cb047e01c40b28e691fe2250c40b4033993e0064008836f002e42e465085e72126008c362887b00121d1c86d8025156600cc1b1835306d6029c8858fc5193a2ff40b28c07181a21d44fc84cd191e16bc2ef84d3040217046128a31146a25b44e5850913d600f4639858d104600c40d581e502723e1c63d86a9176636ca019c011156600640128ca121b61d1c64f836f002e42e42f390930046004c3628c6d18d200cc7e88823182e05945f581f922163f142668c070d5600f443a85af0bbe134c26f84e70b1a13e42838c9d00ae28d46428079184a362404d8c94806700440078ab30032009465090db0e8e327c1b780172172179c84980230d8a1f043df8083006600dc83d81630062133426f8f3f03c631ec0f28049014e442c5e0812b0181012600c80251942327c2f38017212600441b790db006e058c26685df0b5e020c559874700461b14631838b182e163479a8509017a318451a40378022003c5598019004a1d1c64f836f1942179c00b90930046004c362887b0c2e31cc310869112da3aa437b84d10eee043401b80a90e5a277c32780410e2e31ec63a815f01ba1b5c78a403380222acc00c80251942436c3a38c9f06de179c00b909300461b1464e802f1b0a00d42f0857102ca161c10983a7021d00466508019193e179c00b909300461b143df8c99071600cc02e801106c60d941a88c9108fa42f47fa8c9712ce20bc74d8c93192a432c1d385af09c213a41e6805b01ae0a84410830d04a9004600b80192126327c0088055006632641c58ca10bce234c43e8081009200c405584e909be0f4c1d383ad011a32547f889bb0c6601a2024c0171942006464f85e719320e2c019801121260154040805d0046004c3628c730c421a44347805f0092059406b813f01b101266398743193e32641c585e70c2e2064410804912ee283c03184e901ba019463d87cb0ca1012664f823f18e61d0c43d861718da1be437b875b0092186c63a865109f2310c3898fa510a1017600b80192126327c0088055006632641c58ca10bce31bc0018c6718d6020c02e836306ca0d44648847d130e42f44fc89671d3620a46498c8f219632542ef84e109d2122c1d38ca50b82170c02d80d1019a14b47bd82a080bb005c00c9093193e004402a803319320e2c65085e70046004c362808100ee31cc3a1862100ce1a44347816501ae017c8cd805d09d225dc03284c50d4a4312040cc99192240244c38977105231cc64a80ab074e13a41e740679942020c00b80192126327c0088055006632641c585e70046004c362861718da31a403b8c7300ce188440b8f350d221a3c11f86a3148e1abc02f8d3b00ba25dc04080870ca2222486287cb0ebe1d6c05b8c7b146a1bec0af89fb09a23b3c054808c810f32641c585e70f8620940328f3109d243ba040c977193e179c30b84f9142e3e940318c9309d208140328c7b1d26194203bcc991942234c43e8031015613a426f83d3074e0eb40468c951fe226ec39a80699ff620a44138f631925019e40080170032424c64f801100aa00cc64c838b1942179c01180130d8a185c63986210d221a3c02f805d12ee283c03184e9092603746418c7b00ca194444486d30afa23f43158bee80cb32642f390bf09ea3224261405d98e632641c585e70002185c6388ff90dee13443bb86ad011a0f3c1f784e901ba31ec64586d30ca242fc27a84c3046e01740338c89194e30d4150406399320e2c41287c11f020f4c8798c9680ab32641c58c9d06ca018a008c033193e32641c58ca10032179c00b90930046004c362904f058e422c8448435003640246398363084a107c31086f70d221a3c309805f0022012441080d723360fac1f784e90252021c4fc8c8f1ffe322a024cc9f18da08fc052875b0c36087c642888b217e03bc2838a33219216743c1816f191d004663986f719320d8c30b84d1193e0e2c65085e718de31c46358c6d18ce31a40088ccd1b8e34f46a38d4f11a621ec001800110fa00243e187c1010602a43bb86af011a323c0868675079e1f9439685ab0bba0fbc2748f0f010e258463d8c8b0da6141c3288d67217e35f42c685951af607540f785771c0e3e746af80cd07be35940248d6d192a217c48f8d728067327c64c838b194200642f38017212643dc3a390db06c600940318aad03da011c0198f5e808f32640b280d7027e1332019cca10106327c00c8747002e424c64c90f706c60e2c0128063155a07b42f380230d8a30cc79a823f017a0f3c2d584e91f0603748ed40258e8e327c00b802300261b1443d8009058e422c8448435155a007e6398a2f0c421bdc284868f111641c200cc01700461b146368c690f82) ((.seq (ReplayFast.packedGroup 6 0x4c348868f005e01245e380d70106301473f8c8f00aa00dc18990cf015a196427f8c8480ab323c607808d220643ac50b8ff880932a8443d86170e22389440b8c8518f631d458d84ff02be048c5e785710df615443bb81a7191d00560218ca1003232642fa8011002e424c87b81eb009231cc0188055002a035c5f5919b07c20fb479f8c93239202ec47d8138802b005c87b8ca10106010c00880331542326401186c518661c447338f350fba1f6464280bd0029015600b90f7009231cc0188ca10032436c0418043002200cc5508c990bea008c3628c27189a03246198f3521da40bc05e8f1b0175012664c81eb1942006486d8083002200cc55085f5002e008c00986c50c4225b434780490f5a28c447c860f019e195c06b8c25017a39aa024cc2718b6033a021c01100662a846508019193217d400b90930046004c362887b0002185c636904f058e422421a801b201228bc51888f918e613441b189e30c421bdc64286910d1e031420b8c75100e184c3c1805f1d8e208c40b86550cea323c5ef808302ca035c4fd823702e500ce6508019193217d4008801710f621f464e908b06ca00cc0228043001a190c3a18ff5011e0dd44c08061224a3c6a021c017193201146508c9d005e0d9400c908b0bea004484980230d8a010c67180d71dae0c4c0e581af043a39ac0908c728087005c64c80450066328464e802f06ca006484590930046004c36287c30f82020c01b848d09163fc42478c83192a1fa43198c8f10c6192c41486911922010c74a404599423274017887d00120e8c04c404380261b1400b80230d1e328464e802f06ca006484585f5219e196c07940378bea170476785dd226500ce00c80172116004404880448023005c00c909319421b1464f85e7002242e41b78033006e0d8c1a9836b192e327455789f9003e37e46478c950916132c26b80430d9a1d0c6418d0118e5010e00c8017002242e401b836b193a2abc00f8c9f06de32842f3909300661b141b18353192e37e464a848b099613842d78243004621ec43e8c6d18d2010c024882303f203a42838509190a28bc6c48d4500aa365a024c0191942327c2f38011006600dc00b90b906d63274557801f06de424c362836306a6325c6fc8c950916132c2d784e10086059426b84d313f2323c121802310f621f4041804918e600c4032810500c63864311853312fe28c2032c019002e004485c803706d63274557801f193e0dbc65085e7212600cc362836306a6325c6fc8c950916132c26f84e113f2323c12183bf1a8a0c0443688711c32324c15482b904dd018e00986c5002e008c3478691217231cc0188c9d155e327c43d80091122241c51a81390a12222c32c89ea809305943628017193a2abc6fc8c95191e327c011801310f6002431086910d1e01544488907009228d46d78bbb0a1227ac32c8fd280ab004c362801700461884347805f155e0efc64f836f2126234c43d86171a8a255c322886d0ca2324c4d18deb20ea31ea024c0130d8a005c01186210d1e1a4464e8aaf193e21ec0048891120e28d4284888b13d61d8432c86fb1fa60432021c01721720dac64e8aaf04860d8c1df8c9f2126008c00986c518da31a471d86c90c9621b411f868f192637ac07486a318f60c3c3e5860e806f004401983bf193e00641b78017217232842f390930046004c36288d310f631b463487c30f7e00dc557801f00ba010c024864900e2190c3a1873f085a1a440b88c7318f6268411b803f09c2135426f80311bd636941358859190a2f8c61c88df103a37344a940498086328400c80172126327c2f3801121720dbc01983bf006e2abc00f805d0046004c3628c6d18d22064411816503f205c42d785df09d2137c27380e909f2141c2848c85146a1f343e2804912a638c470281051ba621d464b8c95125e14c404d86b10c463a92024cca111a621f406b83d5007a016a021cca10032005c8498c9f0bce004485c836f00660efc01b8aaf003e017401180130d8a020c021864900e21b343a1873f085a1a3c0b88c8318e631ec11b805f09ca138426f848d006209ac6f58c3d187230d44a98317020a14247678c3b1469010e6508019002e424c64f85e7002242e41b78033077e00dc557801f00ba008c00986c518da31a40248055008600c486589531c6238ec26984df10ea04e447886a519261a3c3118f3e80bb21c402e404380aa005c00c90930066327c008836f1942012486584df09ae177c85c8031006e2abc00f83bf0bce008c00986c518da31a431090830d1e01741358f3f04da254c7188e3b047a08ec64981050d4a21d440180b91fa6323c0218c8280ab005c00c90930066327c008836f1942012486584e90bbe16bc01b83bf0bce234c43e806300ca035c1ea83bd074e02347f8805480cb3284041801900222abc00f8033193e0dbc00b90b90bce008c00986c510f621f40048c6d18d21b2479a823f01d23d347c18509190a28bc51a87cd12fe188c7528c490d5e38dc3be8a050ffa241c8678faf01f1018e00b8019212600cc64f801106de328402490cb09be42e40188037155e007c01180130d8a31b463487c3104a18845df90830d221a3c3648f351e7e1abc3518a470d3e324c04588df1e6101266508083003200dc0088aaf003e00cc1df8c9f06de005c85c85e72126008c00986c50c2e) (ReplayFast.packedGroup 6 0x3aec76c899f0c961f64347860f043e23ac4458f38800f00dc00b801521720044016837b192608dc0198ca1003200bc55490930046004c36288d310f600f40b284c50ae2137c74786910d1e009c7c78823017e267c3ec87cf1636327410f8c0111d6222c53386b1000e40ba013c03d006e328400c8015005e009c015402f8f861f0489a402b802e005485c8c7300623284041801902ca0044016837b192600cc5549093098a010426984df1e7e21c471888e111ea04e2013c01500323284013848b221a39a2013c6c50026005c01186210d221abc01e88031942020c00c8165006e005485c8011005a0dec649823700662aa48498c6f0006319c6358c6d18d2131427084df0082420c135827300b200ac01382f9005e35144ab8645072e03c435f8deb0f72102438e8c7a805f006400b90930066131427285df00261b14011868f00be1a4400a90b9002200b41bd8c93046e2aa4650800318d620940828ecf0b8600bc276804313c2279418b831b07060cbc17b40439c2e28d44488c968083006400b909302ca00cc2628571005a004400a8aa919421b1464e802f1d9e151c887854d035e43ec647403d806e005c0088015005a0dec6498033155242e400c90931942008c00986c511a621ec6368c6919c638ec75d8ed91da2192c3ec8c7b133e1a4434784130d5e087c307805d1a7625644458393209100de0168011002a2aa400b802300261b148858fc51dfe238409380190d8a005c011802d014e00547e28c0d002242e45f58ca10bee0594554910b11c21b0c86d837b192608dc019909318da31a404188030d7244b47e9807b01e2320c0868c270f7203fc79f85d5056e137c2e08e111c52309463d8483146228d4390896d13c6039a016c033002e005485c80110032424c65085f5008600b400680710c861d1c3a1873f06ea28742628c7318f608dc27084df006237ac61c826a805b328400c8015008617d401980111552005c85c90930046004c36287bf006e01040b28be9007a31cc01884c509a6137c79f8c9310da213c4778c7b147a256c061868f077a321477c80450059010e3e187c1091a401a016c03d18e6005400b90b9006600dc0208be90032059465085f500461b1464e8043005a122c7f88c97121a325201ec015006600dc0208bf9003205940088aa9002e424c650802300261b14469887d0c4200f43478b1b1046020c021805b008b306c0b28ca10bea131427480d717f22aa476783d518320e3c1c48a351fde278c350860e808732842fa9093193a01140178ece8083328400c85f5002a004400b909300463aec76c8ed10fba321463d815f0826130c26a804318e6036c4728e0b0082324c43683748087006400a802300223b4463d815f1d761f640628ca10d8a338c04185f5002e42e4849801310f621f4310803d0d221a3c58d8c3f179a1bf47f484d101521ddc4c1808d191e3b3c8598300806f00cc00b80152172004400c90930046004c3628c57182e07ac0a88ed1019e08dc6278c7b0d1e37ac15b8e8e8067004400a8aa9002e00648498ca10046004c362887b0c2e31b482782c72116422421a801b145e28c447c8c7313c61884348868f0dee184c3c1805f16363b1c63a8c8f062a0d5c110877f0a660804875889112ae3fc420b80d7011a047a00ac0170032424c65088d310fa32642fa8043002a003432186cd0e8e3fd450e8c8306c634a424684e9137602341e74015808600cc6508019193217d400880172126008c362801506c60c941b28351192211f480490f7130e3a6c4fc89771052058c6478c95074e39dc27484d3079a018406b87111c4a32147bf8c7a802b010c00880331542328400c8c990bea005c01186c5002a338c411816503f21f543e78c7b190a00dc0238c730156036c0de84d309aa382c7c390bd1925011e00886c50046005467180331542208c01b80c51932035c00c8165008632842fa80172126004c469887d0f82188406c86910d1e13a458d80df23360f2c7e78bbb192e0e241d6808d192a1bec3348c931fe226ec3998849205d00de00887cf190a1f5463d8c9901ae010c0198aa1194200642fa8017212643dc86d81eb184e0f2402383e1229a015c06140158086328400c8c990bea005c8498015006e31cc05584e90092035c02a90cd079501266508019193217d40218015006e31cc05584d509a6058c00880331542005c84980230d8a1c447128817190a31ec3ee80db1c16324c85e803100ee3e1c1c781a3147a21446478a511e9d00de00a80431942006464c85f5002e424c01180130d8a000463686210d22184c35780370092035c02a848d0916121c7f88e69190632541d68829104e1fa41e58c930cea0fb44498c91193231bc0018c6718d61f0411b8f1b04e600ac0138f7680ab326406b8165194217d4469887d098a13a48cd83cb1f9e0e241d6808d192a324c4dd873520b5012600986c5002e008c310868f00be1a4435786170c2632840418043002200cc5508019193217d4849800118da1f0c41287111c4a205c09e865118f61f6458d815f024627842ef8a350efa323c33a8533219e22442e38a3f1e6100de00986c5002e008c310868f0d22005402180331942006464c85f50022424c017804902ca035c01b8c9700e613a4244403780661b140118ca10032005c8498011193217d402180150c42))))) ((.seq (ReplayFast.packedGroup 6 0x4dc7784011800e253400b8c9b21ee008c008803b01fe3272010cc99002e326c87b82ed000e044c54b81eb002601bc01186c518de000c6338c6b193e00ac4d580271e8e208c016860903f231cc06380310b5615bc1f083ed005e00cc01080e312d63cfc135826d192608f411d841b10de4154801858d0b1e13dc2dc844907fe39bc7df84ae805f005c64d90f7058e10dc0718c9c804f326c003802b1356327c64c801721ee0bb408981eb002601bc01186c50fe61f9c3f680091906323c63980310022006401786091dc6009c00b8c9b21ee31cc0188007152e0f841f68d33190a1f2c3e6900b006f028c0598856805f001c009806f1936005c87b8113193e1fb4647800918e600c400880190fe6320c3f3802b1356326401186c5018e0f846998f5b0b9632140718ee30f9a25ac08088568057327c0038017193643dc0898a97193207ac009806f00461b140158f47104618240fc80c70b5615bc1f083ed005a31cc018802f0066008401b8c8f0aa6172c64189a920361cec75f80e30e9a18e4059868f0d46215a01bcc99002e326c87b81eb000e044c362802300563d1c54b882303f2004c0378c9f0c12031c2d5856f07c20fb40168c73005e0084019803105da27d44fc8a351e460d7472a8509192a16344d3900320a9008664f860918e600cc0b0803105da31bc0018c6718d62fb427c8f4d039641e4135826d0b22111c08c8551081e08f420e80211e1100ce64e84f91e2100be1f28c9f0c12001c64d8a97002e43dc01182c7086e327451880e313ea26a46479059003900b664d8013000e01bc00b90f70226326464f86c500463d1c30480c707ea0f9c54b882303d61884348868f0c26017c016803312da38ac64a802f193e326c5ff84f9021100ce00986c5002e008c310868f00be001c03790f70226326464f8609018e0fb42b785ab03f20bb40f58c6f0006319c6358c9d00322c5427c8f4d191e32142a785450b22111c88a87cb0f561d6c288851d039631ec63f80b108e608f47198e6e805b004c362801700461884347805f0d22184c0038c9b21ee044c54b82c71c5632540168c9d005f28c479789f7117900b60fc8c6d087213e430d875b176232140e081788057327c64c8017193643dc1768007022607ac009806f0fe61fe43f68c8f001231cc0188011003200741f2802781a60f442d683a90e01007664180fb02aa1f0c3e08daf02823254026882d2311004600387ed191e253400b8c9b21ee044c54b801300de008c163803b002232745188c9720c20532004c0070fda323c3fb894d193e005c87b8113152e004c03780230d8a21ec000800918da1884348868f0c2619d4008801912da3aa44f98edf0dfe2f3c51c84f920e1006664c8c9d0c0213e4063856f0a9e00560cc85448023001c54b801721ee008c163803b1e5e3272003c0170d8a328400c90930022005485c8aa9005e001c1b1835306d6090c1bd8c97193a324c6fc89f9192a323c00e800d00e21b343a1873f1d6e320c6398c7b1bd6084415a8dae803b004400a8aa9002e42e4003836306a6325c6ea80230d8a31b4634801d10461f248178e05122218f404a401d804e005c00a90b9000e0d4c1b58c9d13f2323c362836300222aa464b8df9192a37546508019005e008c009887b10fa020c876902f1d7600ac00e8c730062021447a895112b2192c438869112fe2244518401d8032005c849802719420054017802300222aa485c800706c60d4c64b8dd521da40bc75d85f702ca00ac26284d709c2234c43e86c51bf226f46178d2d198632f4690808306d632744fc8c8f0c2e32541bd8c930486004c63686210d221a3c02f801d12ae23ac1cb88f51d8e37ac7e98c7b021a36bc5f3401d86d6327484184df09b2135427184e10bbe3284554836306a6325c6ea90ed205e3aec2fb81650106323c30b80011bf232541bd8c93048600bc637887b18ce21f4635800918da31a441287bf18e2041444885c10b8628c451a85270a5a27844f289e312c232143078ec70342195c35089510ffa18f4016803304de092400e82fd0706344c6868cfd19e633a401b803f197e010438c803d08da010c6698e531aee35bc6b48d61183e2fec01c8d16808703942084041990a068437880ef02f205f4113818b19a2332201fccb5009e308201ec71f0e4e1bf201bcc851926000c6338413007e0784152817902fe113c07580ed00e9007627084e51926000c63588251bd60c6400e837d05ed00ce028825d0595007626f84e1192631bc001861718ce31ac137824905f200e4150801d08121b5438c402d990a059464a8c930006319c63d8413007e37ac0f08e0b054a0a5c09a817f01d603b4229824900e900ae00b80152172001c1a990ed06d632744fc8c9706c6004455480190046004c3628c6d18d20b1c21a801b146231cc08686210fca1a4407890a4804f005c00a90b9000e0d4c1b58c9d13f2323c362836300222aa464b8df9192a37546508019005e008c6368c690d86442c0538fc50402244481780f110461f94086801b01fe009c0428c72804f18845e08ea8800f005c00a90b9002200648498ca1006600b41bd8c93046e001c00680710e8e1cfc75b8c7b1bd6104c2708fa8800f005c0088015005a0dec55480191942008c00986c511a621ec6368c69006e001c2f685f70bce088464e8ce31c76) ((.seq (ReplayFast.packedGroup 6 0x320c07f8c8f09223d04142801d18e6188475340158006003c00080071532005c01186c518da31a400a8f471046305c00c40158002001c0018a99002e008c3628131039e305c8854005a03a044c54c8c9f00223d1c4118c1717d63a140028c96802332742ff87f30fda320c6478159092239b401a40098002001c0018a99002e008c362887b0c2e0b1c8459089086a006c00f8a2f18e625347c789e30c423452000c00700062a6400b90b9002601bc01186c51936003c80e800900023d1c41180111f86009460d8015193e3e3c16987cf18f625b4059802180423212012c0070006326c80e8017217200447e1824500462a64362800110463d1c00482e10226004c6368c6922163f14355891b121643747c88c7b190a087c34786212152008614080c2802b3f0c64d901d05c2003c08981eb17f2306c80f860907aa16ac1f680b301410046011800700062a6436280011046326c7a38009002e42e480e82e1001e31b4634801102a208dc00a80199b3a3f1200ac7cf190a32740038017000642e4089802300261b145fc861116362c5434785651d1d004664e8023000e000c54c86c50002208c64d8f470012005c85c901d05c2044c0098c6d18d2327c30180111d0a442c7e28c970d56246c48582451f22321410f8b150d1e15948544011993a326c3628023000e00047a38c9f0c0613e40018a99104607e4004801721724074170800f0226004c03788250f8207ac00883d5203e0ef464b9115113a323c60c81af0a9e158c2d885650ace03f44eb89a920b2320c0ab8edc8023000c64d86c50046001c7a3801721722fa464e8c9f0c0613e4089856f07da151408881af222a323a000c009002e000c85c800719364074170800f0226004c03780230d8a1f043df87f30ff225343f68c83191e012c0008fc3015e41ec07f815501f63d04140828504f636bc0a489ab1cfa172c699811b1dc6321409791d88003001c3f68c8f0012005c00190b919364074170800f02262a64009806f00461b1464e8e6d000207ac0088131039e06bc308895b0a8e0ef47854001800e000c64d901d0fe6320c02587f70fce003c54c80170d8a00046368c691c723f147608d9114f6193c87a8f9a8023327464f84f90fda323c7368c9b203a0b840078113153220943e081eb0c02153c2d885650ace15bc07e83d513ae407c1de8a712201002600b80032172001c64d901d05c2003c54c80230d8a0b1c0088f9b1c5641047a388231356320c019804b193e002464e8a311f8629bc1228fc512822fe430485a50141002664d800700062a6400b80f50112442a001c013000e01bc00b8c990006003432480710c76190c36687470e861cfc8278ff5202e28746418c9b18e631ec0898031101a06ec264842d09c213a426f806d046e3cfc1e8804b01ee37aa001cc990026001c037801700461b14637800318ce31ac01090930012002c7718019030e338c40c8c9d2116327c54d836509f238b41c5823f002a16ac2b783ed191e3d342c88d85222a115c870900112ce118428e84ed005232546488fbf1cdd006601186c5000e00240058ee3002e0084849801300de1fcc3fc894d0fce1fdc3f68c830036323c0ac8019193e1f543ec87cf0fba31ec6428093004a327442b802718e603ec06d811d151604ec0a784c91c1633543034027800e005c01180130d8a000463686210d221a3c03e86130cea2f2c58d4025801632641b2860b1e1a025a00cc15919320e2c302801508b213a46e084c518f6125424887d30145005664c8605193a0d9427c8e2d0ade00546c2400980423264009800700de005c01186c521ee2a5c08980091e8e208c0b2861517fa07e406385ab07c20fb42748019004a1f543e78b1b18f6321434786210185009600c8007152e07ac00b90f72126008c64f81ed0b1a13347a68f830a1212cc64e8c85145e1f343e280368033008c1638435004a31cc0628fc68013005c87b80210026001c03780230d8a1fcc3fc894d0fee1fb4641801b191e006407f800900d600b411b802a8013008c00b90f7000e2534010801b003203fc3f68c8f0fe6320c3f387f90226424c64c801300de1b1464f80090c0a31cc06380fb07c20f9427485cb1a6633547718c85192a41743e6807e8033001c3f68c8f002e43dc089801300de009c00c8c9e80433264009800700de005c01186c5193643dc0f58a9702260bb4010802f1e8e208c3e480c50faa1f643e78c7b190a00cc01c885720ce0f841f680c30c4225b437b8bb702a500e664c8c9d0c221b642b78b148067001c64d8a97002e43dc01180130d8a0b1c081809f193900be0108017193643dc009800700de008c36287f30ff225343fb87ed00d6320c64782370022009c07f802d005731cc01585cb1a661c44642402b99320bb408981eb005500b600380170046004c362800118da18844b686911d5236543098675018a3b7c5e38ee2804f005c87b800700d608dc3f68c8f0fe6320c3fc8c9905da044c0f5801300de32740138c7300623d6c015c3e1029e0a0406983d1003a0b1413a4027993a001c3f687f7152e326400b802300261b140008c6d0f861884348868f0c2619d40138611019e21fc09e40278d8a004c00b80230d22184c63680070fee1fb400086750d1e327464790f7022601bc63480c70ade02747c585230332440c2a2892109fe) (ReplayFast.packedGroup 4 0x98017000e01bc00190b90002003403886430d9a1d1c3a1873f209e1aec6418c9b18e631ec1708491009606ec01884c900da10b2000c007002e000c85c81131532004c03780230d8a31b4634800121260024002800b1dc6112c40c8c830262056464f83bf06de08fc00780111c7238ec64a886d10e2124464984c9046e3e9a008cfc3193e0dbc1df8605098616bc27480e91e9a0f5428483a1146a29c452b400f8fda323c64e80110bfe39b464a8a57136600d2002c009002e00048498007000642e40898a9900461b146368c690f821efc007901d002a00147e1907b00323d1c4118c17184e442c7e286ab00ae014c48d890b0dbe43747c88f41004231ea00cc7bf0f82005c001800f0d8a008c00390b90002424c0048015000a41ec7e1901d02261fcc3fc894d0fda))))))))))))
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
def cut : Nat := 0xa000000000200000000000000002000000000000000000000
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
((.cycle [10, 26, 42, 58]), 0x1d41a815),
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
((.up 12 [11, 16, 76]), 0x840c817),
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
((.cycle [13, 45, 77, 109]), 0x1b626c2d81b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.endpt 12 0), 0x8d903),
((.endpt 12 9), 0x8d915),
((.low 14 [16, 10, 6, 30, 46, 78]), 0x2382702e03c0400740a00c),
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
((.up 18 [20, 2, 82]), 0x14a0a412805),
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
((.up 19 [20, 23, 51]), 0xce0bc14827)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 27, 3]), 0x6e0a413807),
((.up 19 [20, 27, 51]), 0xce0dc14827),
((.up 19 [20, 27, 83]), 0x14e0dc14827),
((.up 19 [23, 27, 3]), 0x6e0bc13807),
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
((.up 23 [21, 7, 55]), 0xde0bc1580f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 31, 7, 55, 87]), 0x25c2b83703e0600bc1500e),
((.low 23 [24, 21, 19, 7, 55, 87]), 0x25c2b83703005e0a81300e),
((.low 23 [24, 21, 19, 31, 55, 87]), 0x25c2b83703e0600bc15026),
((.low 23 [24, 21, 19, 31, 7, 87]), 0x25c2b81f03005e0a81300e),
((.cycle [23, 31, 55, 63]), 0xfe1bc1f82f),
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
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.low 26 [25, 28, 30, 18, 58, 90]), 0x2682d03a03c0700d419024),
((.endpt 25 11), 0x9a919),
((.endpt 25 19), 0x9a929),
((.up 27 [28, 31, 91]), 0x16e0fc1c837),
((.up 27 [25, 31, 11]), 0x7e0dc19817),
((.up 27 [25, 19, 59]), 0xee0dc19827),
((.up 27 [25, 11, 59]), 0xee0dc19817),
((.low 27 [25, 31, 19, 11, 59, 91]), 0x26c2d83b03e06e0c813016),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x26c2d83b03e0700dc13016),
((.low 27 [28, 25, 31, 11, 59, 91]), 0x26c2d83b03e0700dc19016),
((.low 27 [28, 25, 31, 19, 59, 91]), 0x26c2d83b03e0700dc19026),
((.low 27 [28, 25, 31, 19, 11, 91]), 0x26c2d81f03806e0c813016),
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
((.up 28 [26, 32, 12]), 0x820e41a819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.up 28 [26, 32, 60]), 0xf21041c835),
((.up 28 [26, 20, 12]), 0x720d414819),
((.up 28 [26, 20, 60]), 0xf20e41a829),
((.up 28 [26, 12, 60]), 0xf20e41a819),
((.up 28 [32, 20, 12]), 0x820e414819),
((.up 28 [32, 20, 60]), 0xf21041c829),
((.up 28 [32, 12, 60]), 0xf21041c819),
((.up 28 [32, 60, 92]), 0x1721e420839),
((.up 28 [20, 12, 60]), 0xf20e414819),
((.cycle [28, 32, 92, 96]), 0x2e420839),
((.up 29 [30, 13, 61]), 0xf60f41d81b),
((.up 29 [25, 21, 13]), 0x760cc1581b),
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
((.up 31 [32, 27, 23]), 0x820fc1b82f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.up 31 [32, 27, 63]), 0xfe1041f837),
((.up 31 [32, 27, 95]), 0x17e1041f837),
((.up 31 [32, 23, 15]), 0x820fc1781f),
((.up 31 [32, 23, 63]), 0xfe1041f82f),
((.up 31 [32, 15, 63]), 0xfe1041f81f),
((.up 31 [29, 27, 23]), 0x7e0ec1b82f),
((.up 31 [29, 27, 63]), 0xfe0fc1d837),
((.up 31 [29, 23, 63]), 0xfe0fc1d82f),
((.up 31 [27, 23, 63]), 0xfe0fc1b82f),
((.up 31 [27, 15, 63]), 0xfe0fc1b81f),
((.up 31 [27, 63, 95]), 0x17e1fc1f837),
((.up 31 [23, 63, 95]), 0x17e1fc1f82f),
((.cycle [31, 32, 95, 96]), 0x2fc2083f),
((.up 32 [31, 30, 96]), 0x1041f83d),
((.up 32 [31, 28, 96]), 0x1041f839),
((.up 32 [31, 16, 96]), 0x1041f821),
((.up 32 [31, 64, 96]), 0x2042083f),
((.up 32 [30, 28, 96]), 0x1041e839),
((.up 32 [30, 24, 96]), 0x1041e831),
((.up 32 [30, 16, 96]), 0x1041e821),
((.up 32 [30, 64, 96]), 0x2042083d),
((.up 32 [28, 16, 96]), 0x1041c821),
((.up 32 [28, 64, 96]), 0x20420839),
((.up 32 [24, 64, 96]), 0x20420831),
((.up 32 [16, 64, 96]), 0x20420821),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x2802002083e0780e018020),
((.endpt 31 19), 0xa0929),
((.up 34 [36, 38, 42]), 0x13424845),
((.up 34 [36, 38, 50]), 0xca13424845),
((.up 34 [36, 42, 50]), 0x19424845),
((.up 34 [36, 42, 2]), 0x12422805),
((.up 34 [38, 42, 50]), 0x19426845)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 34 [38, 42, 2]), 0x13422805),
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
((.endpt 34 0), 0xa3903),
((.up 36 [35, 34, 52]), 0xd212423845),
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
((.endpt 35 14), 0xa491f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.endpt 35 19), 0xa4929),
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
((.up 38 [37, 34, 46]), 0xba13425845),
((.up 38 [37, 34, 6]), 0x9a12c2280d),
((.up 38 [37, 46, 54]), 0xda1742684b),
((.up 38 [37, 54, 102]), 0x19a1b42684b),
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
((.endpt 37 21), 0xa692d),
((.endpt 37 22), 0xa692f),
((.endpt 37 35), 0xa6949),
((.up 39 [37, 35, 47]), 0xbe13c25847),
((.up 39 [37, 35, 55]), 0xde13c25847),
((.up 39 [37, 35, 7]), 0x9e12c2380f),
((.up 39 [37, 47, 55]), 0xde17c2784b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.up 39 [37, 47, 7]), 0xbe13c2580f),
((.up 39 [37, 55, 7]), 0xde13c2580f),
((.up 39 [35, 47, 55]), 0xde17c27847),
((.up 39 [35, 47, 7]), 0xbe13c2380f),
((.up 39 [35, 55, 7]), 0xde13c2380f),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 47, 55, 7, 103]), 0x29c3383705e0a013c2500e),
((.low 39 [40, 37, 35, 55, 7, 103]), 0x29c3383705009e1282300e),
((.low 39 [40, 37, 35, 47, 7, 103]), 0x29c3382f05009e1282300e),
((.low 39 [40, 37, 35, 47, 55, 103]), 0x29c3383705e0a013c25046),
((.cycle [39, 47, 55, 63]), 0xfe1bc2f84f),
((.endpt 38 7), 0xa7911),
((.endpt 38 21), 0xa792d),
((.endpt 38 22), 0xa792f),
((.endpt 38 25), 0xa7935),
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
((.up 41 [42, 43, 45]), 0x16c2b853),
((.up 41 [42, 43, 57]), 0x1cc2b853),
((.low 41 [43, 45, 33, 57, 9, 105]), 0x2a43483905a0ac14c21012),
((.endpt 40 0), 0xa9903),
((.endpt 40 9), 0xa9915),
((.up 42 [41, 44, 46]), 0x1742c853),
((.up 42 [41, 46, 58]), 0x1d42e853)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.up 42 [41, 46, 10]), 0x17429815),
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
((.low 42 [41, 44, 46, 58, 10, 106]), 0x5506a0740b816029014),
((.low 42 [41, 44, 46, 34, 10, 106]), 0x5506a05c0b014822014),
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
((.low 43 [44, 41, 35, 59, 11, 107]), 0x2ac3583b0580ae14823016)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.low 43 [44, 41, 47, 35, 11, 107]), 0x2ac3582f0580ae14823016),
((.low 43 [44, 41, 47, 35, 59, 107]), 0x2ac3583b05e0b015c29046),
((.cycle [43, 44, 59, 60]), 0xf21dc2c857),
((.cycle [43, 47, 59, 63]), 0xfe1dc2f857),
((.endpt 42 26), 0xab937),
((.endpt 42 35), 0xab949),
((.endpt 42 38), 0xab94f),
((.up 44 [43, 42, 48]), 0x1842c857),
((.up 44 [43, 42, 36]), 0x1642b849),
((.up 44 [43, 42, 60]), 0x1e42c857),
((.up 44 [43, 42, 12]), 0x1642b819),
((.up 44 [43, 42, 108]), 0x3642c857),
((.up 44 [43, 48, 36]), 0xc21642b849),
((.up 44 [43, 48, 60]), 0xf21842c857),
((.up 44 [43, 36, 60]), 0xf21642b849),
((.up 44 [43, 60, 12]), 0xf21642b819),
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
((.up 45 [37, 61, 13]), 0xf616c2581b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.up 46 [45, 48, 42]), 0x1842e85b),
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
((.up 47 [48, 45, 63]), 0xfe1842f85b),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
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
((.cycle [47, 48, 63, 64]), 0x1021fc3085f),
((.cycle [47, 48, 111, 112]), 0x1c237c3085f),
((.up 48 [47, 46, 112]), 0x1c21842f85d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.up 48 [47, 64, 16]), 0x1021842f821),
((.up 48 [46, 64, 16]), 0x1021842e821),
((.up 48 [46, 16, 112]), 0x1c21842e821),
((.up 48 [64, 16, 112]), 0x1c220430821),
((.low 48 [46, 44, 40, 64, 16, 112]), 0x2c0380400610b816028020),
((.low 48 [47, 44, 40, 64, 16, 112]), 0x2c0380400610bc16028020),
((.low 48 [47, 46, 40, 64, 16, 112]), 0x2c0380400610bc17028020),
((.low 48 [47, 46, 44, 64, 16, 112]), 0x2c0380400610bc1702c020),
((.low 48 [47, 46, 44, 40, 16, 112]), 0x2c03803085e0b816028020),
((.low 48 [47, 46, 44, 40, 64, 112]), 0x2c0380400610bc1702c050),
((.low 48 [47, 46, 44, 40, 64, 16]), 0x2c02003085e0b816028020),
((.endpt 47 1), 0xb0905),
((.endpt 47 2), 0xb0907),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919),
((.endpt 47 14), 0xb091f),
((.endpt 47 19), 0xb0929),
((.endpt 47 21), 0xb092d),
((.endpt 47 22), 0xb092f),
((.endpt 47 25), 0xb0935),
((.endpt 47 26), 0xb0937),
((.endpt 47 31), 0xb0941),
((.endpt 47 35), 0xb0949),
((.endpt 47 37), 0xb094d),
((.endpt 47 38), 0xb094f),
((.endpt 47 41), 0xb0955),
((.endpt 47 42), 0xb0957),
((.up 49 [50, 51, 113]), 0x1c619c32863),
((.up 49 [50, 53, 113]), 0x1c61ac32863),
((.up 49 [50, 57, 113]), 0x1c61cc32863),
((.up 49 [51, 57, 113]), 0x1c61cc33863),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c8350660c818c21022)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.endpt 48 0), 0xb1903),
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
((.cycle [52, 56, 60, 64]), 0x1021e438869)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.cycle [52, 56, 116, 120]), 0x1e23a438869),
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
((.up 54 [53, 38, 22]), 0xda1ac2682d),
((.up 54 [56, 50, 62]), 0xfa1c436865),
((.up 54 [56, 50, 38]), 0xe21b43284d),
((.up 54 [56, 62, 38]), 0xfa1c43684d),
((.up 54 [56, 62, 22]), 0xfa1c43682d),
((.up 54 [56, 62, 118]), 0x1da1f43886d),
((.up 54 [56, 38, 22]), 0xe21b42682d),
((.up 54 [56, 38, 118]), 0x1da1c43684d),
((.up 54 [56, 22, 118]), 0x1da1c43682d),
((.up 54 [50, 62, 38]), 0xfa1b43284d),
((.up 54 [50, 62, 22]), 0xfa1b43282d),
((.up 54 [50, 38, 22]), 0xda1942682d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.up 54 [62, 22, 118]), 0x1da1f43682d),
((.up 54 [38, 22, 118]), 0x1da1b42682d),
((.low 54 [53, 50, 62, 38, 22, 118]), 0x2d83b03e06d0d41902602c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.cycle [54, 56, 62, 64]), 0x1021f43886d),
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
((.up 55 [53, 39, 23]), 0xde1ac2782f),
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
((.cycle [55, 56, 63, 64]), 0x1021fc3886f),
((.cycle [55, 56, 119, 120]), 0x1e23bc3886f),
((.endpt 54 0), 0xb7903),
((.endpt 54 48), 0xb7963),
((.up 56 [55, 54, 52]), 0xe21bc36869),
((.up 56 [55, 52, 24]), 0xe21bc34831),
((.up 56 [54, 52, 120]), 0x1e21c436869),
((.up 56 [54, 64, 120]), 0x1e22043886d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.up 56 [52, 64, 120]), 0x1e220438869),
((.low 56 [54, 52, 64, 40, 24, 120]), 0x2e03c0400710d81a028030),
((.low 56 [55, 52, 64, 40, 24, 120]), 0x2e03c0400710dc1a028030),
((.low 56 [55, 54, 64, 40, 24, 120]), 0x2e03c0400710dc1b028030),
((.low 56 [55, 54, 52, 40, 24, 120]), 0x2e03c03886e0d81a028030),
((.low 56 [55, 54, 52, 64, 40, 120]), 0x2e03c0400710dc1b034050),
((.low 56 [55, 54, 52, 64, 40, 24]), 0x2e02003886e0d81a028030),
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
((.up 58 [60, 62, 42]), 0x1f43c875),
((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 50, 42]), 0x1e43a865),
((.up 58 [60, 42, 26]), 0x1e43a835)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.up 58 [60, 42, 122]), 0x3d43c875),
((.up 58 [62, 50, 42]), 0x1f43a865),
((.up 58 [62, 50, 26]), 0xfa1d432835),
((.up 58 [62, 42, 26]), 0x1f43a835),
((.up 58 [62, 42, 122]), 0x3d43e875),
((.up 58 [42, 26, 122]), 0x3d43a835),
((.cycle [58, 60, 62, 64]), 0x1021f43c875),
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
((.cycle [59, 60, 63, 64]), 0x1021fc3c877),
((.up 60 [59, 58, 52]), 0xf21dc3a869),
((.up 60 [59, 64, 124]), 0x1f22043c877),
((.up 60 [59, 52, 124]), 0x1f21e43b869),
((.up 60 [58, 52, 124]), 0x1f21e43a869)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.up 60 [64, 52, 124]), 0x1f22043c869),
((.up 60 [52, 28, 124]), 0x1f21e434839),
((.low 60 [58, 64, 52, 44, 28, 124]), 0x2f03e0400790e81a02c038),
((.low 60 [59, 64, 52, 44, 28, 124]), 0x2f03e0400790ec1a02c038),
((.low 60 [59, 58, 52, 44, 28, 124]), 0x2f03e03c8760e81a02c038),
((.low 60 [59, 58, 64, 44, 28, 124]), 0x2f03e0400790ec1d02c038),
((.low 60 [59, 58, 64, 52, 28, 124]), 0x2f03e0400790ec1d034038),
((.low 60 [59, 58, 64, 52, 44, 124]), 0x2f03e0400790ec1d034058),
((.low 60 [59, 58, 64, 52, 44, 28]), 0x2f02003c8760e81a02c038),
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
((.up 61 [62, 53, 125]), 0x1f61f43d86b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.up 61 [63, 53, 45]), 0xfe1ec3585b),
((.up 61 [63, 53, 125]), 0x1f61fc3d86b),
((.low 61 [62, 57, 53, 45, 29, 125]), 0x2f43e83e07b0e41a82d03a),
((.cycle [61, 62, 63, 64]), 0x1021fc3e87b),
((.endpt 60 48), 0xbd963),
((.up 62 [61, 54, 126]), 0x1fa1f43d86d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x2f83f04007d0e81b02e03c),
((.low 62 [61, 64, 54, 46, 30, 126]), 0x2f83f04007d0f41b02e03c),
((.low 62 [61, 64, 58, 46, 30, 126]), 0x2f83f04007d0f41d02e03c),
((.low 62 [61, 64, 58, 54, 30, 126]), 0x2f83f04007d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x2f83f04007d0f41d03605c),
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
((.low 63 [61, 59, 55, 47, 31, 127]), 0x2fc3f83f87a0ec1b82f03e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.low 63 [64, 59, 55, 47, 31, 127]), 0x2fc3f84007f0ec1b82f03e),
((.low 63 [64, 61, 55, 47, 31, 127]), 0x2fc3f84007f0f41b82f03e),
((.low 63 [64, 61, 59, 47, 31, 127]), 0x2fc3f84007f0f41d82f03e),
((.low 63 [64, 61, 59, 55, 31, 127]), 0x2fc3f84007f0f41d83703e),
((.low 63 [64, 61, 59, 55, 47, 127]), 0x2fc3f84007f0f41d83705e),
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
((.up 64 [63, 62, 60]), 0x1021fc3e879),
((.up 64 [63, 62, 56]), 0x1021fc3e871),
((.up 64 [63, 62, 48]), 0x1021fc3e861),
((.up 64 [63, 62, 32]), 0x1021fc3e841),
((.up 64 [63, 60, 56]), 0x1021fc3c871),
((.up 64 [63, 60, 48]), 0x1021fc3c861),
((.up 64 [63, 60, 32]), 0x1021fc3c841),
((.up 64 [63, 60, 128]), 0x2022043f879),
((.up 64 [63, 56, 48]), 0x1021fc38861),
((.up 64 [63, 56, 32]), 0x1021fc38841),
((.up 64 [63, 56, 128]), 0x2022043f871),
((.up 64 [63, 48, 32]), 0x1021fc30841),
((.up 64 [63, 48, 128]), 0x2022043f861),
((.up 64 [62, 60, 56]), 0x1021f43c871)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.up 64 [62, 60, 48]), 0x1021f43c861),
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
((.low 71 [69, 67, 79, 87, 103, 7]), 0x3385709e11e2284300e),
((.up 72 [71, 70, 8]), 0x12223c46811),
((.up 72 [71, 68, 8]), 0x12223c44811),
((.up 72 [71, 88, 8]), 0x16224447811),
((.up 72 [71, 104, 8]), 0x1a224447811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.up 72 [70, 68, 8]), 0x12223444811),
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
((.cycle [75, 76, 91, 92]), 0x2e45b897),
((.cycle [75, 76, 107, 108]), 0x3646b897),
((.up 76 [75, 74, 12]), 0x25c4a819),
((.up 76 [75, 68, 12]), 0x25c44819),
((.up 76 [75, 92, 108]), 0x3645c897)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.up 76 [75, 92, 12]), 0x2e44b819),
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
((.up 79 [77, 75, 95]), 0x17e27c4d897),
((.up 79 [77, 75, 111]), 0x1be27c4d897),
((.up 79 [77, 71, 95]), 0x17e27c4d88f),
((.up 79 [77, 71, 111]), 0x1be27c4d88f),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.low 79 [80, 75, 71, 95, 111, 15]), 0x3785f0a013e2584701e),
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
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 88, 68, 116, 20]), 0x3a0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 20]), 0x2e0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 116]), 0x3a05c0b015229852088)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.cycle [84, 92, 116, 124]), 0x1f23a45c8a9),
((.up 85 [86, 87, 93]), 0x1762bc568ab),
((.up 85 [86, 87, 21]), 0x15e2b45582b),
((.low 85 [87, 81, 93, 69, 117, 21]), 0x3a85d0ae1562884502a),
((.low 85 [86, 81, 93, 69, 117, 21]), 0x3a85d0ac1562884502a),
((.low 85 [86, 87, 81, 93, 69, 117]), 0x3a85d0ae1582ac5108a),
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
((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e),
((.low 87 [88, 85, 83, 95, 119, 23]), 0x3b85f0b015e2a85302e),
((.low 87 [88, 85, 83, 95, 71, 23]), 0x2f8580af1542984702e),
((.up 88 [87, 96, 72]), 0x2c457891)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.up 88 [87, 72, 120]), 0x1e22c457891),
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
((.up 91 [95, 83, 123]), 0x1ee2fc5b8a7),
((.up 91 [95, 83, 27]), 0x17e2dc53837),
((.up 91 [95, 75, 123]), 0x1ee2fc5b897),
((.up 91 [95, 75, 27]), 0x17e2dc4b837)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.up 91 [95, 123, 27]), 0x1ee2fc5b837),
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
((.up 93 [94, 89, 77]), 0x17a2ec5989b),
((.up 93 [94, 85, 77]), 0x17a2ec5589b),
((.up 93 [94, 77, 125]), 0x1f62f45d89b),
((.up 93 [95, 85, 77]), 0x17e2ec5589b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.up 93 [95, 77, 125]), 0x1f62fc5d89b),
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
((.up 95 [96, 127, 31]), 0x3fc5f83f),
((.up 95 [91, 87, 127]), 0x1fe2fc5b8af),
((.low 95 [93, 91, 87, 79, 127, 31]), 0x3f85f8ba16c2b84f03e),
((.cycle [95, 96, 127, 128]), 0x4047f8bf)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows32 : List C6Projection.Row := [((.up 96 [95, 94, 128]), 0x4045f8bd),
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
((.up 100 [108, 68, 36]), 0x1b232444849),
((.up 100 [116, 68, 36]), 0x1d232444849),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a0680c918c31044048)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows32OK : C6Projection.checkRows cut rows32 = true := by decide +kernel
private def rows33 : List C6Projection.Row := [((.low 100 [99, 98, 104, 108, 68, 36]), 0x360680c918c31044048),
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
((.up 104 [100, 112, 72]), 0x1c234464891),
((.up 104 [100, 120, 72]), 0x1e234464891),
((.up 104 [112, 120, 72]), 0x1e238468891),
((.up 105 [106, 107, 109]), 0x1b635c6a8d3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows33OK : C6Projection.checkRows cut rows33 = true := by decide +kernel
private def rows34 : List C6Projection.Row := [((.up 106 [108, 110, 42]), 0x3746c8d5),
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
((.up 108 [106, 124, 76]), 0x3e46c8d5),
((.up 108 [112, 100, 124]), 0x1f23846c8c9),
((.up 108 [112, 100, 76]), 0x3846c8c9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows34OK : C6Projection.checkRows cut rows34 = true := by decide +kernel
private def rows35 : List C6Projection.Row := [((.up 108 [112, 100, 44]), 0x1c236464859),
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
((.up 110 [109, 106, 126]), 0x1fa3746d8d5),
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
((.low 110 [112, 106, 102, 126, 78, 46]), 0x3f0700dd1a83304e05c),
((.low 110 [109, 106, 102, 126, 78, 46]), 0x3f06e8da1a83304e05c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows35OK : C6Projection.checkRows cut rows35 = true := by decide +kernel
private def rows36 : List C6Projection.Row := [((.low 110 [109, 112, 106, 126, 78, 46]), 0x3f0700dd1b43504e05c),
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
((.up 112 [111, 110, 48]), 0x1c237c6e861),
((.up 112 [111, 108, 104]), 0x1c237c6c8d1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows36OK : C6Projection.checkRows cut rows36 = true := by decide +kernel
private def rows37 : List C6Projection.Row := [((.up 112 [111, 108, 48]), 0x1c237c6c861),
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
((.low 116 [115, 114, 124, 100, 84, 52]), 0x3e0748e61c832054068),
((.low 116 [115, 114, 120, 100, 84, 52]), 0x3c0748e61c832054068)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows37OK : C6Projection.checkRows cut rows37 = true := by decide +kernel
private def rows38 : List C6Projection.Row := [((.low 116 [115, 114, 120, 124, 84, 52]), 0x3e0780e91cc39054068),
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
((.low 119 [120, 117, 115, 127, 103, 55]), 0x3f8780ef1d43986706e),
((.cycle [119, 120, 127, 128]), 0x2023fc788ef)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows38OK : C6Projection.checkRows cut rows38 = true := by decide +kernel
private def rows39 : List C6Projection.Row := [((.up 120 [119, 118, 116]), 0x1e23bc768e9),
((.up 120 [119, 116, 128]), 0x2023c4778e9),
((.up 120 [119, 128, 56]), 0x2023c477871),
((.up 120 [119, 104, 56]), 0x1e23bc68871),
((.up 120 [118, 116, 104]), 0x1e23b4748d1),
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
private theorem rows39OK : C6Projection.checkRows cut rows39 = true := by decide +kernel
private def rows40 : List C6Projection.Row := [((.up 123 [127, 107, 59]), 0x1fe3dc6b877),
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
private theorem rows40OK : C6Projection.checkRows cut rows40 = true := by decide +kernel
private def rows41 : List C6Projection.Row := [((.up 125 [127, 109, 61]), 0x1fe3ec6d87b),
((.low 125 [127, 121, 117, 109, 93, 61]), 0x3f87d8f21d43685d07a),
((.low 125 [126, 121, 117, 109, 93, 61]), 0x3f07d8f21d43685d07a),
((.low 125 [126, 127, 121, 117, 93, 61]), 0x3f87e0fb1e43a85d07a),
((.up 126 [125, 122, 94]), 0x1fa3ec7a8bd),
((.up 126 [125, 118, 94]), 0x1fa3ec768bd),
((.up 126 [125, 110, 94]), 0x1fa3ec6e8bd),
((.up 126 [122, 118, 110]), 0x1fa3d4768dd),
((.up 126 [122, 118, 94]), 0x1fa3d4768bd),
((.up 126 [122, 110, 94]), 0x1fa3d46e8bd),
((.up 126 [122, 110, 62]), 0x1fa3d46e87d),
((.up 126 [122, 94, 62]), 0x1fa3d45e87d),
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
((.up 127 [111, 95, 63]), 0x1fe37c5f87f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows41OK : C6Projection.checkRows cut rows41 = true := by decide +kernel
private def rows42 : List C6Projection.Row := [((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e),
((.low 127 [128, 125, 119, 111, 95, 63]), 0x4007f8fa1dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e),
((.low 127 [128, 125, 123, 119, 95, 63]), 0x4007f8fa1ec3b85f07e),
((.up 128 [127, 126, 120]), 0x2023fc7e8f1),
((.up 128 [127, 126, 112]), 0x2023fc7e8e1),
((.up 128 [127, 126, 96]), 0x4047f8fd),
((.up 128 [127, 124, 120]), 0x2023fc7c8f1),
((.up 128 [127, 124, 112]), 0x2023fc7c8e1),
((.up 128 [127, 124, 96]), 0x4047f8f9),
((.up 128 [127, 120, 112]), 0x2023fc788e1),
((.up 128 [127, 120, 96]), 0x4047f8f1),
((.up 128 [127, 112, 96]), 0x4047f8e1),
((.up 128 [127, 96, 64]), 0x4047f881),
((.up 128 [126, 124, 120]), 0x2023f47c8f1),
((.up 128 [126, 124, 112]), 0x2023f47c8e1),
((.up 128 [126, 124, 96]), 0x4047e8f9),
((.up 128 [126, 120, 112]), 0x2023f4788e1),
((.up 128 [126, 120, 96]), 0x4047e8f1),
((.up 128 [126, 120, 64]), 0x2023f478881),
((.up 128 [126, 112, 96]), 0x4047e8e1),
((.up 128 [124, 120, 112]), 0x2023e4788e1),
((.up 128 [124, 120, 96]), 0x4047c8f1),
((.up 128 [124, 112, 96]), 0x4047c8e1),
((.up 128 [124, 96, 64]), 0x4047c881),
((.up 128 [120, 112, 96]), 0x404788e1),
((.up 128 [120, 96, 64]), 0x40478881),
((.up 128 [112, 96, 64]), 0x40470881),
((.low 128 [127, 126, 124, 120, 112, 64]), 0x4047f0fc1f03c070080),
((.extra 38 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.dbl 9 1), 0xca894),
((.dbl 10 0), 0xcb816)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows42OK : C6Projection.checkRows cut rows42 = true := by decide +kernel
private def rows43 : List C6Projection.Row := [((.dbl 11 0), 0xcc818),
((.dbl 17 1), 0xd28a4),
((.dbl 18 1), 0xd38a6),
((.dbl 19 1), 0xd48a8),
((.dbl 20 1), 0xd58aa),
((.dbl 21 1), 0xd68ac),
((.dbl 22 1), 0xd78ae),
((.dbl 24 1), 0xd98b2),
((.dbl 25 1), 0xda8b4),
((.dbl 26 0), 0xdb836),
((.dbl 27 1), 0xdc8b8),
((.dbl 29 0), 0xde83c),
((.dbl 30 0), 0xdf83e),
((.dbl 31 0), 0xe0840),
((.dbl 33 1), 0xe28c4),
((.dbl 34 1), 0xe38c6),
((.dbl 35 1), 0xe48c8),
((.dbl 36 1), 0xe58ca),
((.dbl 37 1), 0xe68cc),
((.dbl 40 1), 0xe98d2),
((.dbl 41 1), 0xea8d4),
((.dbl 42 1), 0xeb8d6),
((.dbl 43 0), 0xec858),
((.dbl 45 0), 0xee85c),
((.dbl 46 0), 0xef85e),
((.dbl 47 1), 0xf08e0),
((.dbl 51 0), 0xf4868),
((.dbl 51 1), 0xf48e8),
((.dbl 53 0), 0xf686c),
((.dbl 53 1), 0xf68ec),
((.dbl 54 0), 0xf786e),
((.dbl 55 0), 0xf8870)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows43OK : C6Projection.checkRows cut rows43 = true := by decide +kernel
private def rows44 : List C6Projection.Row := [((.dbl 57 0), 0xfa874),
((.dbl 58 1), 0xfb8f6),
((.dbl 59 0), 0xfc878),
((.dbl 60 1), 0xfd8fa),
((.dbl 61 0), 0xfe87c),
((.dbl 62 1), 0xff8fe),
((.dbl 63 1), 0x100900),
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
((.nth 11 19 31), 0x15210414819),
((.nth 11 19 35), 0xc915212414819),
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
((.nth 11 22 55), 0xf115e1c417819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows44OK : C6Projection.checkRows cut rows44 = true := by decide +kernel
private def rows45 : List C6Projection.Row := [((.nth 11 22 59), 0xf915e1e417819),
((.nth 11 22 62), 0xff15e1fc17819),
((.nth 11 22 63), 0x10115e20417819),
((.nth 11 24 31), 0x16610419819),
((.nth 11 25 31), 0x16a1041a819),
((.nth 11 26 31), 0x16e1041b819),
((.nth 11 26 47), 0xe116e1841b819),
((.nth 11 26 54), 0xef16e1bc1b819),
((.nth 11 29 47), 0xe117a1841e819),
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
((.nth 11 31 53), 0x1da1b420819),
((.nth 11 31 54), 0x1de1bc20819),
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
((.nth 11 35 55), 0xf11921c424819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows45OK : C6Projection.checkRows cut rows45 = true := by decide +kernel
private def rows46 : List C6Projection.Row := [((.nth 11 35 59), 0xf91921e424819),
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
((.nth 11 53 59), 0xf91da1e436819),
((.nth 11 55 57), 0xf51e21d438819),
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
((.nth 19 31 47), 0xe115218420829)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows46OK : C6Projection.checkRows cut rows46 = true := by decide +kernel
private def rows47 : List C6Projection.Row := [((.nth 19 31 55), 0xf11521c420829),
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
((.nth 31 35 45), 0xdd19217424841),
((.nth 31 35 47), 0xe119218424841),
((.nth 31 35 55), 0xf11921c424841),
((.nth 31 35 59), 0xf91921e424841),
((.nth 31 35 61), 0xfd1921f424841),
((.nth 31 37 47), 0xe119a18426841),
((.nth 31 37 55), 0xf119a1c426841),
((.nth 31 37 59), 0xf919a1e426841),
((.nth 31 38 62), 0xff19e1fc27841),
((.nth 31 41 47), 0x1c235430841),
((.nth 31 41 51), 0x1d235434841),
((.nth 31 41 55), 0x1e235438841),
((.nth 31 41 59), 0x1f23543c841)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows47OK : C6Projection.checkRows cut rows47 = true := by decide +kernel
private def rows48 : List C6Projection.Row := [((.nth 31 41 61), 0x1fa3543e841),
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
((.nth 31 55 60), 0xfb1e21ec38841),
((.nth 31 55 61), 0xfd1e21f438841),
((.nth 31 55 62), 0xff1e21fc38841),
((.nth 31 59 60), 0xfb1f21ec3c841),
((.nth 31 59 61), 0xfd1f21f43c841),
((.nth 31 59 62), 0xff1f21fc3c841),
((.nth 35 37 41), 0xd519a32426849),
((.nth 35 37 46), 0x6f8cd19217c26849),
((.nth 35 37 47), 0x708cd19218426849),
((.nth 35 37 58), 0x7b8cd1921dc26849),
((.nth 35 37 59), 0x7c8cd1921e426849),
((.nth 35 41 47), 0xe11aa32430849)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows48OK : C6Projection.checkRows cut rows48 = true := by decide +kernel
private def rows49 : List C6Projection.Row := [((.nth 35 41 55), 0xf11aa32438849),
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
((.pair 4 1 32 1), 0x8b),
((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 19 0 35 0), 0x1902a024028),
((.pair 19 0 59 0), 0x1f02a03c028),
((.pair 21 0 25 0), 0x1682b01a02c),
((.pair 21 0 32 1), 0x5602c),
((.pair 21 0 37 0), 0x1982b02602c),
((.pair 21 0 55 0), 0x1e02b03802c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows49OK : C6Projection.checkRows cut rows49 = true := by decide +kernel
private def rows50 : List C6Projection.Row := [((.pair 22 0 25 0), 0x1682b81a02e),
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
((.pair 38 0 42 0), 0x1ac3382b04e),
((.pair 38 0 47 0), 0x1c03383004e),
((.pair 47 0 55 0), 0x1e038038060),
((.hole 3), 0x82044008),
((.firstc false 1 3), 0x155209),
((.hole 5), 0x8304600c),
((.stayc false 2 1), 0x15f2ab),
((.incc false 2 2 5), 0xb0155a0d),
((.hole 6), 0x8384700e),
((.stayc false 3 1), 0x1692bf),
((.stayc false 3 2), 0x16a2c1),
((.incc false 3 2 6), 0xb515fa0f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows50OK : C6Projection.checkRows cut rows50 = true := by decide +kernel
private def rows51 : List C6Projection.Row := [((.hole 9), 0x8504a014),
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
((.stayc false 9 3), 0x1a733b),
((.stayc false 9 4), 0x1a833d),
((.incc false 9 4 18), 0xd419da27),
((.stayc false 10 2), 0x1b034d),
((.stayc false 10 3), 0x1b134f),
((.stayc false 10 4), 0x1b2351),
((.hole 23), 0x8c058030),
((.stayc false 11 3), 0x1bb363),
((.incc false 11 3 23), 0xdd9b0a31),
((.incc false 11 4 23), 0xde1b1a31),
((.incc false 11 5 23), 0xde9b2a31)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows51OK : C6Projection.checkRows cut rows51 = true := by decide +kernel
private def rows52 : List C6Projection.Row := [((.hole 24), 0x8c859032),
((.stayc false 12 3), 0x1c5377),
((.stayc false 12 4), 0x1c6379),
((.incc false 12 4 24), 0xe31bba33),
((.stayc false 12 5), 0x1c737b),
((.hole 27), 0x8e05c038),
((.stayc false 13 4), 0x1d038d),
((.incc false 13 4 27), 0xe81c5a39),
((.stayc false 13 5), 0x1d138f),
((.incc false 13 5 27), 0xe89c6a39),
((.incc false 13 6 27), 0xe91c7a39),
((.stayc false 14 4), 0x1da3a1),
((.stayc false 14 5), 0x1db3a3),
((.stayc false 14 6), 0x1dc3a5),
((.hole 30), 0x8f85f03e),
((.stayc false 15 4), 0x1e43b5),
((.stayc false 15 5), 0x1e53b7),
((.stayc false 15 6), 0x1e63b9),
((.incc false 15 6 30), 0xf31dba3f),
((.hole 33), 0x91062044),
((.incc false 16 5 33), 0xf79e4a45),
((.stayc false 16 6), 0x1f03cd),
((.incc false 16 6 33), 0xf81e5a45),
((.incc false 16 7 33), 0xf89e6a45),
((.hole 34), 0x91863046),
((.stayc false 17 5), 0x1f93df),
((.stayc false 17 6), 0x1fa3e1),
((.incc false 17 6 34), 0xfd1efa47),
((.stayc false 17 7), 0x1fb3e3),
((.incc false 17 7 34), 0xfd9f0a47),
((.incc false 17 8 34), 0xfe1f1a47),
((.hole 36), 0x9286504a)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows52OK : C6Projection.checkRows cut rows52 = true := by decide +kernel
private def rows53 : List C6Projection.Row := [((.incc false 18 6 36), 0x1021f9a4b),
((.stayc false 18 7), 0x2053f7),
((.incc false 18 7 36), 0x1029faa4b),
((.stayc false 18 8), 0x2063f9),
((.incc false 18 8 36), 0x1031fba4b),
((.hole 39), 0x94068050),
((.stayc false 19 7), 0x20f40b),
((.incc false 19 7 39), 0x107a04a51),
((.incc false 19 8 39), 0x108205a51),
((.incc false 19 9 39), 0x108a06a51),
((.hole 40), 0x94869052),
((.stayc false 20 7), 0x21941f),
((.stayc false 20 8), 0x21a421),
((.incc false 20 8 40), 0x10d20fa53),
((.stayc false 20 9), 0x21b423),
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
((.stayc false 26 9), 0x25749b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows53OK : C6Projection.checkRows cut rows53 = true := by decide +kernel
private def rows54 : List C6Projection.Row := [((.hole 54), 0x9b87706e),
((.stayc false 27 8), 0x2604ad),
((.stayc false 27 9), 0x2614af),
((.incc false 27 9 54), 0x130a56a6f),
((.hole 57), 0x9d07a074),
((.stayc false 28 9), 0x26b4c3),
((.incc false 28 9 57), 0x135a60a75),
((.incc false 28 10 57), 0x136261a75),
((.hole 58), 0x9d87b076),
((.stayc false 29 9), 0x2754d7),
((.stayc false 29 10), 0x2764d9),
((.incc false 29 10 58), 0x13b26ba77),
((.stayc false 30 9), 0x27f4eb),
((.stayc false 30 10), 0x2804ed),
((.hole 63), 0xa0080080),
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
((.incc true 4 4 8), 0x1602b5a13)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows54OK : C6Projection.checkRows cut rows54 = true := by decide +kernel
private def rows55 : List C6Projection.Row := [((.stayc true 5 3), 0x2c957f),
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
((.stayc true 12 4), 0x31060d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows55OK : C6Projection.checkRows cut rows55 = true := by decide +kernel
private def rows56 : List C6Projection.Row := [((.stayc true 12 5), 0x31160f),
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
((.stayc true 20 7), 0x3636b3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows56OK : C6Projection.checkRows cut rows56 = true := by decide +kernel
private def rows57 : List C6Projection.Row := [((.stayc true 21 5), 0x36b6c3),
((.stayc true 21 6), 0x36c6c5),
((.stayc true 21 7), 0x36d6c7),
((.hole 44), 0x9686d05a),
((.stayc true 22 6), 0x3766d9),
((.incc true 22 6 44), 0x1bb36ba5b),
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
private theorem rows57OK : C6Projection.checkRows cut rows57 = true := by decide +kernel
private def rows : List C6Projection.Row := (((((rows0 ++ (rows1 ++ rows2)) ++ ((rows3 ++ rows4) ++ (rows5 ++ rows6))) ++ ((rows7 ++ (rows8 ++ rows9)) ++ ((rows10 ++ rows11) ++ (rows12 ++ rows13)))) ++ (((rows14 ++ (rows15 ++ rows16)) ++ ((rows17 ++ rows18) ++ (rows19 ++ rows20))) ++ (((rows21 ++ rows22) ++ (rows23 ++ rows24)) ++ ((rows25 ++ rows26) ++ (rows27 ++ rows28))))) ++ ((((rows29 ++ (rows30 ++ rows31)) ++ ((rows32 ++ rows33) ++ (rows34 ++ rows35))) ++ ((rows36 ++ (rows37 ++ rows38)) ++ ((rows39 ++ rows40) ++ (rows41 ++ rows42)))) ++ (((rows43 ++ (rows44 ++ rows45)) ++ ((rows46 ++ rows47) ++ (rows48 ++ rows49))) ++ (((rows50 ++ rows51) ++ (rows52 ++ rows53)) ++ ((rows54 ++ rows55) ++ (rows56 ++ rows57))))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((((rows0 ++ (rows1 ++ rows2)) ++ ((rows3 ++ rows4) ++ (rows5 ++ rows6))) ++ ((rows7 ++ (rows8 ++ rows9)) ++ ((rows10 ++ rows11) ++ (rows12 ++ rows13)))) ++ (((rows14 ++ (rows15 ++ rows16)) ++ ((rows17 ++ rows18) ++ (rows19 ++ rows20))) ++ (((rows21 ++ rows22) ++ (rows23 ++ rows24)) ++ ((rows25 ++ rows26) ++ (rows27 ++ rows28))))) ((((rows29 ++ (rows30 ++ rows31)) ++ ((rows32 ++ rows33) ++ (rows34 ++ rows35))) ++ ((rows36 ++ (rows37 ++ rows38)) ++ ((rows39 ++ rows40) ++ (rows41 ++ rows42)))) ++ (((rows43 ++ (rows44 ++ rows45)) ++ ((rows46 ++ rows47) ++ (rows48 ++ rows49))) ++ (((rows50 ++ rows51) ++ (rows52 ++ rows53)) ++ ((rows54 ++ rows55) ++ (rows56 ++ rows57))))) (C6Projection.checkJoin cut (((rows0 ++ (rows1 ++ rows2)) ++ ((rows3 ++ rows4) ++ (rows5 ++ rows6))) ++ ((rows7 ++ (rows8 ++ rows9)) ++ ((rows10 ++ rows11) ++ (rows12 ++ rows13)))) (((rows14 ++ (rows15 ++ rows16)) ++ ((rows17 ++ rows18) ++ (rows19 ++ rows20))) ++ (((rows21 ++ rows22) ++ (rows23 ++ rows24)) ++ ((rows25 ++ rows26) ++ (rows27 ++ rows28)))) (C6Projection.checkJoin cut ((rows0 ++ (rows1 ++ rows2)) ++ ((rows3 ++ rows4) ++ (rows5 ++ rows6))) ((rows7 ++ (rows8 ++ rows9)) ++ ((rows10 ++ rows11) ++ (rows12 ++ rows13))) (C6Projection.checkJoin cut (rows0 ++ (rows1 ++ rows2)) ((rows3 ++ rows4) ++ (rows5 ++ rows6)) (C6Projection.checkJoin cut rows0 (rows1 ++ rows2) rows0OK (C6Projection.checkJoin cut rows1 rows2 rows1OK rows2OK)) (C6Projection.checkJoin cut (rows3 ++ rows4) (rows5 ++ rows6) (C6Projection.checkJoin cut rows3 rows4 rows3OK rows4OK) (C6Projection.checkJoin cut rows5 rows6 rows5OK rows6OK))) (C6Projection.checkJoin cut (rows7 ++ (rows8 ++ rows9)) ((rows10 ++ rows11) ++ (rows12 ++ rows13)) (C6Projection.checkJoin cut rows7 (rows8 ++ rows9) rows7OK (C6Projection.checkJoin cut rows8 rows9 rows8OK rows9OK)) (C6Projection.checkJoin cut (rows10 ++ rows11) (rows12 ++ rows13) (C6Projection.checkJoin cut rows10 rows11 rows10OK rows11OK) (C6Projection.checkJoin cut rows12 rows13 rows12OK rows13OK)))) (C6Projection.checkJoin cut ((rows14 ++ (rows15 ++ rows16)) ++ ((rows17 ++ rows18) ++ (rows19 ++ rows20))) (((rows21 ++ rows22) ++ (rows23 ++ rows24)) ++ ((rows25 ++ rows26) ++ (rows27 ++ rows28))) (C6Projection.checkJoin cut (rows14 ++ (rows15 ++ rows16)) ((rows17 ++ rows18) ++ (rows19 ++ rows20)) (C6Projection.checkJoin cut rows14 (rows15 ++ rows16) rows14OK (C6Projection.checkJoin cut rows15 rows16 rows15OK rows16OK)) (C6Projection.checkJoin cut (rows17 ++ rows18) (rows19 ++ rows20) (C6Projection.checkJoin cut rows17 rows18 rows17OK rows18OK) (C6Projection.checkJoin cut rows19 rows20 rows19OK rows20OK))) (C6Projection.checkJoin cut ((rows21 ++ rows22) ++ (rows23 ++ rows24)) ((rows25 ++ rows26) ++ (rows27 ++ rows28)) (C6Projection.checkJoin cut (rows21 ++ rows22) (rows23 ++ rows24) (C6Projection.checkJoin cut rows21 rows22 rows21OK rows22OK) (C6Projection.checkJoin cut rows23 rows24 rows23OK rows24OK)) (C6Projection.checkJoin cut (rows25 ++ rows26) (rows27 ++ rows28) (C6Projection.checkJoin cut rows25 rows26 rows25OK rows26OK) (C6Projection.checkJoin cut rows27 rows28 rows27OK rows28OK))))) (C6Projection.checkJoin cut (((rows29 ++ (rows30 ++ rows31)) ++ ((rows32 ++ rows33) ++ (rows34 ++ rows35))) ++ ((rows36 ++ (rows37 ++ rows38)) ++ ((rows39 ++ rows40) ++ (rows41 ++ rows42)))) (((rows43 ++ (rows44 ++ rows45)) ++ ((rows46 ++ rows47) ++ (rows48 ++ rows49))) ++ (((rows50 ++ rows51) ++ (rows52 ++ rows53)) ++ ((rows54 ++ rows55) ++ (rows56 ++ rows57)))) (C6Projection.checkJoin cut ((rows29 ++ (rows30 ++ rows31)) ++ ((rows32 ++ rows33) ++ (rows34 ++ rows35))) ((rows36 ++ (rows37 ++ rows38)) ++ ((rows39 ++ rows40) ++ (rows41 ++ rows42))) (C6Projection.checkJoin cut (rows29 ++ (rows30 ++ rows31)) ((rows32 ++ rows33) ++ (rows34 ++ rows35)) (C6Projection.checkJoin cut rows29 (rows30 ++ rows31) rows29OK (C6Projection.checkJoin cut rows30 rows31 rows30OK rows31OK)) (C6Projection.checkJoin cut (rows32 ++ rows33) (rows34 ++ rows35) (C6Projection.checkJoin cut rows32 rows33 rows32OK rows33OK) (C6Projection.checkJoin cut rows34 rows35 rows34OK rows35OK))) (C6Projection.checkJoin cut (rows36 ++ (rows37 ++ rows38)) ((rows39 ++ rows40) ++ (rows41 ++ rows42)) (C6Projection.checkJoin cut rows36 (rows37 ++ rows38) rows36OK (C6Projection.checkJoin cut rows37 rows38 rows37OK rows38OK)) (C6Projection.checkJoin cut (rows39 ++ rows40) (rows41 ++ rows42) (C6Projection.checkJoin cut rows39 rows40 rows39OK rows40OK) (C6Projection.checkJoin cut rows41 rows42 rows41OK rows42OK)))) (C6Projection.checkJoin cut ((rows43 ++ (rows44 ++ rows45)) ++ ((rows46 ++ rows47) ++ (rows48 ++ rows49))) (((rows50 ++ rows51) ++ (rows52 ++ rows53)) ++ ((rows54 ++ rows55) ++ (rows56 ++ rows57))) (C6Projection.checkJoin cut (rows43 ++ (rows44 ++ rows45)) ((rows46 ++ rows47) ++ (rows48 ++ rows49)) (C6Projection.checkJoin cut rows43 (rows44 ++ rows45) rows43OK (C6Projection.checkJoin cut rows44 rows45 rows44OK rows45OK)) (C6Projection.checkJoin cut (rows46 ++ rows47) (rows48 ++ rows49) (C6Projection.checkJoin cut rows46 rows47 rows46OK rows47OK) (C6Projection.checkJoin cut rows48 rows49 rows48OK rows49OK))) (C6Projection.checkJoin cut ((rows50 ++ rows51) ++ (rows52 ++ rows53)) ((rows54 ++ rows55) ++ (rows56 ++ rows57)) (C6Projection.checkJoin cut (rows50 ++ rows51) (rows52 ++ rows53) (C6Projection.checkJoin cut rows50 rows51 rows50OK rows51OK) (C6Projection.checkJoin cut rows52 rows53 rows52OK rows53OK)) (C6Projection.checkJoin cut (rows54 ++ rows55) (rows56 ++ rows57) (C6Projection.checkJoin cut rows54 rows55 rows54OK rows55OK) (C6Projection.checkJoin cut rows56 rows57 rows56OK rows57OK))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h42 h96 h76 h97
  have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = true := (C6Projection.modelSeenZ z d' w' 42 (by decide)).mpr h42
  have m96 : Higher.Six.model (C6Projection.ofZ z) d' w' 96 = true := (C6Projection.modelSeenZ z d' w' 96 (by decide)).mpr h96
  have m76 : Higher.Six.model (C6Projection.ofZ z) d' w' 76 = true := (C6Projection.modelSeenZ z d' w' 76 (by decide)).mpr h76
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  apply Case0.close hs hc sub
  intro k hk
  change (0xa000000000200000000000000002000000000000000000000 : Nat).testBit k = true at hk
  rw [show (0xa000000000200000000000000002000000000000000000000 : Nat) = (2^85) ||| ((2^193) ||| ((2^153) ||| ((2^195)))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl <;> simp [m42,m96,m76,m97]
