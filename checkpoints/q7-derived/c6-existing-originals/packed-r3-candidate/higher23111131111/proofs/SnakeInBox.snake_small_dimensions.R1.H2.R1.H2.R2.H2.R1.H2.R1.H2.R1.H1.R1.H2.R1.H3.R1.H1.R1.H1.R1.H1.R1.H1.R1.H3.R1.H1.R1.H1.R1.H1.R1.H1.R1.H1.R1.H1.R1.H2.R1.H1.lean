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
def rootWords : List Nat := [0x2,0x82,0x1a,0x9a,0x62,0xe2,0x10,0x90,0x2041081101201401802003,0x8a02402803,0x2a03402803,0x4a05402803,0x2082102202402803004005,0x20c2182302602c03804007,0x3204404807,0x9204404807,0x3204404805,0x5204404805,0x9204404805,0x5206408809,0x9206408809,0x920a408809,0x12222408809,0x9a0b40880d,0x1222340880d,0x5e04407807,0x9e04407807,0x5e07c0880f,0x9e07c0880f,0x9e0bc0880f,0x21c2382702e03c03c05006,0x12223c0880f,0x87903,0x1220440780d,0x12204407809,0x1220840880f,0x1220c40880f,0x12204406809,0x1220840880d,0x1220c40880d,0x12208408809,0x1220c408809,0x12214408809,0x1220c410811,0x12214410811,0x2201401802002203806008,0x14224410811,0x16224418811,0x1a224428811,0x6a0740c815,0x6a0640a805,0x12a0d40c815,0x4504a03403805409004,0x8a903,0x7c0c817,0x15c0c817,0x25c0c817,0x15c0b807,0x25c2b817,0x640b815,0x840c815,0x1641c819,0x2301601c0200320580a008,0x13607c0e81b,0x1360ec0e81b,0x13616c0e81b,0x2341681d01e03806c0900a,0x13a26c0e81b,0x13e26c0f81b,0x17626c1d81b,0x1b626c2d81b,0x8d903,0x3a06c0a80d,0x2382702e03c0400740a00c,0x23c2782f03e04007c0b00e,0x820840f811,0xc20840f811,0x820840e811,0xc20840e811,0x820840c811,0xc20840c811,0xc210410811,0x6a0b414825,0x6a0a412805,0xca0d414825,0x14a0d414825,0x6a0b412805,0xca0d416825,0x14a0d416825,0x2482903203405809411004,0x92903,0xbc14827,0xa413807,0x19c14827,0x29c14827,0x19c17827,0x29c17827,0x19c13807,0x29c33827,0x620a413825,0x1521a414825,0x2502a0340380600a412008,0x2502a0340380600a413008,0x2502a03403005209812008,0x2502a01c03005209812008,0x2501a01c03005209812008,0x94907,0x94919,0x2542a83503a05c0ac1100a,0x2542a83503a0580ac1100a,0x9591b,0x2582b03603c0600b41200c,0x2582b03603c0600b41500c,0x96929,0x25c2b83703e0600bc1300e,0x25c2b83703e0600bc1500e,0x25c2b81f03005e0a81300e,0x97929,0x620bc16811,0x620bc14811,0x820c417811,0xe20c417811,0x620b414811,0x820c416811,0xe20c416811,0x820c414811,0xe20c414811,0xe210418811,0xec1a833,0x1cc1a833,0x2cc1a833,0xe41a833,0x7a0d419825,0x7a0d419815,0xea0f41a833,0x6a0cc12815,0xea0d419825,0x7a0e41a825,0xea0f41c835,0xea0e41a825,0xea0f41a825,0xea0f41a815,0xea0d412815,0x2682d03a03c0700d412014,0x2682d03a03c06a0c812014,0x2682d03a03806a0c812014,0x2682d03a03c0700d419014,0xfa1d41e835,0x9a929,0x9a92d,0x1dc1c827,0xfc19827,0xfc19817,0x1dc1f833,0x2dc1f833,0x1dc19827,0x2dc19817,0xfc13817,0x1dc1f827,0x2dc1f817,0x2dc3b83f,0x4d85b07607c0c813016,0x4d85b07607c0e013016,0x4d85b07607c0e019016,0x4d85b03e0700c813016,0x4d83b03e0700c813016,0x1fc3b83f,0x9b919,0x9b929,0x1041c835,0xe41a829,0xe41a819,0x1e41c835,0x2e41c835,0x1041c819,0x1e420839,0xe414819,0x1e41c829,0x1e41c819,0x2e41c819,0x2e43c839,0xf20e41a829,0xf21041c829,0xf60fc1d81b,0x820f41d835,0xfa1041e83b,0xfa0f41d835,0x820f41a82d,0x820f41a81d,0xfa1041e835,0x17a1041e835,0xfa1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0xfa0f41a81d,0x17a1f41e835,0x1021f42083d,0x1822f42083d,0x1041f83b,0x1041f82f,0x1041f81f,0x1fc2083f,0x2fc2083f,0xfe1041f82f,0x1fc1f82f,0x1fc1f81f,0x2fc3f83f,0x1822fc2083f,0x1821041f83d,0x1821041f821,0x1822042083f,0x1821041e821,0x18220420831,0x280300400410780e018020,0x2803004004107c0e018020,0x2803004004107c0f01c020,0x2803004004107c0f01c030,0x2803002083e0780e018020,0x2802002083e0780e018020,0xa0911,0xa0919,0xa0929,0xa092d,0xa0935,0xa0937,0xca13424845,0x9a12422805,0xca12422805,0x5106206409011421004,0xa291b,0xae13c24847,0xce13c24847,0x9e12423807,0xce15c24847,0xae12423807,0xce12423807,0xb215c24847,0xb212423845,0xd216424847,0xd216424845,0x1921a42c849,0x290320340580a012422008,0x290320340580a012423008,0x2903203405009211822008,0x2903202c05009211822008,0x2901a02c05009211822008,0xf21a42c849,0xa4919,0xa4929,0xa492f,0xa4941,0xb613c2684b,0xd613c2684b,0x2943283505a09c12c2100a,0x2943283505a09812c2100a,0xa591b,0xda13425845,0x9a12c2280d,0xda17426845,0xda1742680d,0x2983303605c0a01342200c,0x2983303605c0a01342500c,0xbe13c25847,0xbe13c2580f,0xde17c27847,0xde17c2780f,0x29c3383705e0a013c2300e,0x29c3383705e0a013c2500e,0x29c3383705009e1282300e,0x29c3382f05009e1282300e,0xa7929,0xa792f,0xa7941,0xa7949,0xa213c24811,0xc214427811,0xe214427811,0xa213424811,0xc214426811,0xc214424811,0xe214424811,0xe218428811,0x548690720b414c21012,0xa9903,0xa991b,0xa992b,0xee1642b817,0x1ae1dc2c857,0x1ae1dc2b847,0x1ae15c23817,0x2ac3583b05e0ae14823016,0x2ac3583b05e0b015c23016,0x2ac3583b05e0b015c29016,0x2ac1d82f0580ae14823016,0xc217c2c857,0xab919,0xab92d,0xab935,0xab941,0xab949,0xc21642b849,0xf21842c857,0xc21642b819,0xf21642b849,0xb215c24819,0xf21842c849,0xc216424819,0xf21842c819,0x1b21e430859,0xf216424819,0x5606c0780c016424018,0x5606c0780c01642b018,0x1021e430859,0xac91b,0xbe1742d81b,0xf616c2981b,0xf616c2581b,0xfa1742d84d,0xfa1842e84d,0xc21742681d,0x1ba1842e84d,0xfa1842e81d,0x1ba1f43085d,0xfa1742681d,0x1ba1f42e84d,0x1021f43085d,0xc217c2b84f,0xfe1842f857,0x1be1842f857,0xfe1842f84f,0x1be1842f84f,0xfe1842f81f,0x1be1fc3085f,0xfe17c2b84f,0x1be17c2b84f,0x1be1fc2f857,0x1be1fc2f84f,0x1021fc3085f,0x1c237c3085f,0x1c21842f85d,0xc217c2c821,0x1c21842f859,0x1c21842e859,0x1c21842e821,0x1c21842c821,0x2c0380400610b816028020,0x2c0380400610bc16028020,0x2c0380400610bc17028020,0x2c0380400610bc1702c020,0x2c03803085e0b816028020,0x2c0380400610bc1702c050,0x2c02003085e0b816028020,0xb0911,0xb0919,0xb091d,0xb091f,0xb0929,0xb0935,0xb0937,0xb0941,0xb0949,0xb094d,0xb094f,0xb0957,0x1c61cc35863,0x2c41c8350660c818c21022,0xb1903,0xb191b,0xb1953,0xea1b432863,0xda19431845,0xda19431825,0xea19431825,0xca18c22825,0x2c83903a06c0d019422024,0xde19c31827,0xce18c23827,0x2cc3983b06e0d019c23026,0xb3907,0xe21a433849,0xf21a433849,0xd219c24829,0xe21a432849,0xd219424829,0xf21c434849,0xf21c434829,0x1d21e438869,0xe21a424829,0x1d21c434849,0x1d21c434829,0xf21a424829,0x1d21e434849,0x1d21e434829,0x1d21a424829,0xde1b435863,0xf61bc35863,0xf61ac3184b,0xfa1b43584d,0xfa1c43684d,0xfa1c43682d,0x1da1f43886d,0xe21b42682d,0x1da1c43684d,0x1da1c43682d,0xfa1b43284d,0xfa1b42682d,0x1da1f43684d,0x1da1b42682d,0x2d83b03e0700da1a83202c,0xb6963,0xe21bc3584f,0xfe1c437867,0xe21bc3384f,0xfe1c43784f,0xfe1c43782f,0x1de1fc3886f,0xe21bc2782f,0x1de1c43784f,0xfe1bc3584f,0xde1ac2782f,0xfe1bc3384f,0xfe1bc3382f,0xde19c2782f,0xfe1bc2782f,0x1de1fc3784f,0x1de1fc3782f,0x1021fc3886f,0x1e23bc3886f,0xe21bc36831,0x1e21c436869,0x1e21c434831,0x2e03c0400710d81a028030,0x2e03c0400710dc1a028030,0x2e03c0400710dc1b028030,0x2e03c03886e0d81a028030,0x2e03c0400710dc1b034050,0x2e02003886e0d81a028030,0xb8905,0xb8907,0xb8911,0xb8919,0xb891d,0xb891f,0xb8929,0xb892d,0xb892f,0xb8935,0xb8937,0xb8941,0xb8949,0xb894d,0xb894f,0xb8957,0xb8961,0xb8965,0xb8967,0xf61cc31853,0xf21d439835,0xfa1d439835,0xfa1e43a835,0x1ea1f43c875,0xf21d432835,0x1ea1e43a835,0xfa1d432835,0x1ea1f43a835,0x1021f43c875,0x1e43b873,0xfe1e43b857,0x1fc3c877,0x1e43b867,0x1e43b857,0x3dc3c877,0x1fc3b873,0x1fc3b867,0x1fc3b857,0x3dc3f877,0x1dc33857,0x3dc3b857,0x1f21e43a859,0x1f22043c869,0x1f21e434859,0x1f21e42c839,0x2f03e0400790e81a02c038,0x2f03e0400790ec1a02c038,0x2f03e03c8760e81a02c038,0x2f03e0400790ec1d02c038,0x2f03e0400790ec1d034038,0x2f03e0400790ec1d034058,0x2f02003c8760e81a02c038,0xbc911,0xbc919,0xbc91f,0xbc929,0xbc935,0xbc937,0xbc941,0xbc949,0xbc94d,0xbc94f,0xbc957,0xbc961,0xbc971,0xfe1f43d873,0xfe1f43d86b,0xfe1f43d85b,0xfe1f43d83b,0x1f61fc3e87b,0x1f61f43d85b,0x2f43e83f07b0e41a82d03a,0x2f43e83e07b0e41a82d03a,0xbd91b,0xbd953,0xbd963,0xfa1ec3a86d,0xfa1ec3a83d,0xfa1ec3685d,0xfa1ec3683d,0xfa1ec2e83d,0x1fa1f43683d,0x2f83f04007d0e81b02e03c,0x2f83f03e87a0e81b02e03c,0x2f83f04007d0f41b02e03c,0x2f83f04007d0f41d02e03c,0x2f83f04007d0f41d03603c,0x2f83f04007d0f41d03605c,0xbe929,0xbe935,0xbe937,0xbe941,0xbe949,0xbe94d,0xbe961,0xbe971,0xbe979,0xfe1ec3b86f,0xfe1ec3b85f,0xfe1ec3785f,0x1fe1fc3d86f,0xfe1ec2f83f,0x1fe1fc3d85f,0x2fc3f84007f0ec1b82f03e,0x2fc3f84007f0f41b82f03e,0x2fc3f84007f0f41d82f03e,0x2fc3f84007f0f41d83703e,0x2fc3f84007f0f41d83705e,0xbf919,0xbf929,0xbf935,0xbf937,0xbf941,0xbf949,0xbf94f,0xbf957,0xbf961,0xbf971,0xbf979,0xbf97d,0x1021fc3e879,0x1021fc3e871,0x1021fc3e861,0x1021fc3e841,0x1021fc3c871,0x1021fc3c861,0x1021fc3c841,0x1021fc38861,0x1021fc38841,0x1021fc30841,0x1021f43c871,0x1021f43c861,0x1021f43c841,0x1021f438861,0x1021f438841,0x1021f430841,0x2022043e861,0x1021e438861,0x1021e438841,0x2022043c871,0x1021e430841,0x2022043c861,0x1021c430841,0x20220438861,0x21441803,0x21c41803,0x2a448889,0x32448889,0x1922a448889,0x15a2744888d,0x19a2b44888d,0x3305609c11a2284200c,0x15e27c4888f,0x19e27c4888f,0x19e2bc4888f,0x3385709e11e2284300e,0x12223c46811,0x12223c44811,0x14224447811,0x16224447811,0x1a224447811,0x12223444811,0x14224446811,0x16224446811,0x1a224446811,0x14224444811,0x16224444811,0x1a224444811,0x16228448811,0x1a228448811,0x1a22c448811,0x340580a012223846088,0x13625449883,0x3544e895,0x3545a895,0x3544a815,0x1aa2d44a815,0x3505a09c12a24842014,0x3646a895,0x1ea3545a895,0x2dc4f897,0x35c4f897,0x35c5b897,0x35c4b817,0x3585b09e12e24843016,0x1ee35c5b897,0x2844b895,0x25c4a889,0x2e44b895,0x25c4a819,0x2844b819,0x2e44b889,0x25c44819,0x2e44b819,0x2844a819,0x2e44a889,0x25444819,0x2e44a819,0x36450819,0x36444819,0x3645c819,0x6c0b814025044018,0x6c0b814025844018,0x6c0b812c25044018,0x6c0b81402584a018,0x6c0a012c25044018,0x5c0a012c25044018,0x6c0b81402584a088,0x13e2744d81b,0x1762744d81b,0x1b62744d81b,0x17627c4d81b,0x1b627c4d81b,0x1b62ec4d81b,0x3685d09e13826c4908a,0x1422744d895,0x1ba2844e89b,0x13a26c4a88d,0x17a2744d895,0x1ba2744d895,0x1ba2f44e89b,0x3705e0a013a2504601c,0x13e26c4b88f,0x17e27c4d897,0x1be27c4d897,0x17e27c4d88f,0x1be27c4d88f,0x1be2fc4f89b,0x3785f0a013e2584701e,0x2844f891,0x1822844f891,0x1822844e891,0x30450891,0x38450891,0x1c230450891,0x1c629451883,0x16a2b4548a5,0x15a2a452825,0x16a2a452825,0x16a2b452825,0x3905a0ac14a28842024,0x3905a0a814a28842024,0x15e2a453827,0x3985b0ae14e28843026,0x3985b0a814e28843026,0x1722a4538a5,0x1d22a4538a5,0x1d22e454829,0x1d22a444829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a05c0a914c29044028,0x3a05c0b015229852028,0x2e0580a914c29044028,0x3a05c0b015229852088,0x1762bc568ab,0x15e2b45582b,0x1762b45582b,0x1762bc5582b,0x3a85d0ac1562884502a,0x17a2b4558a5,0x1da2b4558a5,0x17a2b45588d,0x1da2f4568ab,0x17a2b45288d,0x1da2f4568a5,0x1da2b45288d,0x1da2f45688d,0x1da2b44682d,0x3b05e0b015a2904602c,0x3b05e0b015a2a84602c,0x3b0580ad1542904602c,0x2f0580ad1542904602c,0x17e2bc558a7,0x1de2fc578ab,0x17e2bc5582f,0x17e2bc5388f,0x1de2fc578a7,0x17e2bc5382f,0x1de2bc5388f,0x1de2fc5788f,0x1de2fc5782f,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x3b8580af1542984702e,0x3b85f0b015e2a85302e,0x2f8580af1542984702e,0x1822fc588af,0x1622bc56891,0x1622bc54891,0x1822c457891,0x1e22c457891,0x1622b454891,0x1822c456891,0x1e22c456891,0x1822c454891,0x1e22c454891,0x1e230458891,0x3c85d0b616628849032,0x3c85b0b416628849032,0x3c85d0b61682cc51092,0x1ea2e45a8a5,0x1ea2f45a8a5,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x1822f45c8b5,0x3dc5c8b7,0x2dc59897,0x3dc5b8b3,0x2fc5b8a7,0x2fc5b897,0x3dc5f8b7,0x2dc53897,0x3dc5b8a7,0x3dc5b897,0x2e45b8b5,0x3045c8b7,0x2e45b8a9,0x3e45c8b7,0x1822e45a8a9,0x3045c8b5,0x1f23045c8b5,0x2e45a8a9,0x1f22e45a8a9,0x3e45c8b5,0x3045c8a9,0x1f23045c8a9,0x3e4608b9,0x3045c839,0x3e45c8a9,0x3e45c839,0x17e2f45d89b,0x17a2ec5989b,0x17a2ec5589b,0x1f62f45d89b,0x17e2ec5589b,0x1f62fc5d89b,0x1f62ec5589b,0x3e85f0bc1762c85503a,0x1822f45d8b5,0x1822f45d8ad,0x1fa3045e8bb,0x1822f45d83d,0x1fa2f45d8ad,0x1822f45a8ad,0x1822f45a89d,0x1fa3045e8b5,0x1822f45a83d,0x1822f45689d,0x1fa3045e8ad,0x1822f45683d,0x1fa3045e89d,0x1fa3045e83d,0x3f05e8ba1682b04e03c,0x3f0600bd1742d04e03c,0x1822fc5d8b7,0x1822fc5d8af,0x1fe3045f8bb,0x1822fc5d83f,0x1822fc5b8af,0x1822fc5b89f,0x1fe3045f8b7,0x1822fc5789f,0x1fe3045f8af,0x1822fc5783f,0x1fe3045f89f,0x1822fc4f83f,0x1fe3045f83f,0x1fe2fc5d8af,0x1fe2fc5789f,0x3f85f8ba16c2b84f03e,0x2023fc608bf,0x2023045f8bd,0x2023045f841,0x400608bc1702c050040,0x400608be1702c050040,0x400608be1782c050040,0x400608be1782e050040,0x400608be1782e058040,0x3045f0bc1702c050040,0x400608be1782e0580a0,0x38c62883,0x38c63883,0x38c65883,0x38c69883,0x38c41843,0x1d232444849,0x3a06c0c918c31044048,0x3a0680c918c31044048,0x360680c918c31044048,0x3a06c0d019231862048,0x3a06c0d019231862088,0x3b06e0cd1943104604c,0x3b0680cd1943104604c,0x370680cd1943104604c,0x3b06e0d019a3286204c,0x3b86f0cf1943184704e,0x3b8680cf1943184704e,0x378680cf1943184704e,0x3b86f0d019e3286304e,0x3b86f0d019e3286308e,0x1e23bc688cf,0x1a233c66891,0x1a233c64891,0x1c234467891,0x1e234467891,0x1a233464891,0x1c234466891,0x1e234466891,0x1c234464891,0x1e234464891,0x1e238468891,0x1b635c6a8d3,0x1ea3746c8d5,0x1ea3646a895,0x1ea3746a895,0x7a0dc1aa34862094,0x7a0d81aa34862094,0x6e0d81aa34862094,0x7a0dc1b0354690c4,0x1c23746c8d5,0x1fa3d46e8d5,0x1ee37c6b897,0x1be35c4b857,0x1ee35c4b857,0x3d86c0d71a43184b056,0x3786c0d71a43184b056,0x3d86f0d81ae34863056,0x3d86f0d81ae34863096,0x1fe3dc6f8d7,0x1c23646b8d5,0x1b235c6a8c9,0x1f23646b8d5,0x3646b8d5,0x1b235c6a859,0x1f23646b8c9,0x3e46c8d7,0x1c23646a8c9,0x1f23846c8d5,0x3846c8d5,0x1f23646a8c9,0x3646a8c9,0x3e46c8d5,0x3646a859,0x3846c8c9,0x3e46c8c9,0x1be3746d89b,0x1f63746d89b,0x1f637c6d89b,0x3e86f0dc1b63486505a,0x1c23746d8d5,0x1ba36c6a8cd,0x1fa3746d8d5,0x1c23746a8cd,0x1fa3846e8d5,0x1c23746a89d,0x1c23746a85d,0x1fa3746a8cd,0x1ba3546689d,0x1ba3546685d,0x1fa3746a89d,0x1fa3746a85d,0x1fa3746685d,0x3f0700dd1b43304e05c,0x1c237c6d8d7,0x1c237c6d8cf,0x1fe3846f8db,0x1c237c6b8cf,0x1fe3846f8d7,0x1c237c6b89f,0x1c237c6b85f,0x1fe3846f8cf,0x1c237c6789f,0x1c237c6785f,0x1fe3846f89f,0x1fe3846f85f,0x1c237c4f85f,0x1be36c6b8cf,0x1fe37c6d8d7,0x1be36c6b85f,0x1fe37c6d8cf,0x1fe37c6b8cf,0x1be35c6789f,0x1fe37c6b89f,0x1fe37c6b85f,0x1fe37c6789f,0x1fe37c6785f,0x3f8700df1b43384f05e,0x3f8700df1b43584f05e,0x1c237c6e8d1,0x2023846f8dd,0x1c237c6e8a1,0x1c237c6e861,0x1c237c68861,0x2023846e8d1,0x1c237468861,0x2023846e861,0x1c237450861,0x400708dc1b034050060,0x400708de1b034050060,0x400708de1b836050060,0x3846f0dc1b034050060,0x400708de1b836068060,0x400708de1b8360680a0,0x39471863,0x39c71863,0x3ac71863,0x3cc71863,0x1f23c4748c9,0x1f23c4748a9,0x1f23c474869,0x1e23a4648a9,0x1e23a464869,0x1e23a454869,0x1f23a4648a9,0x1f23a464869,0x1f23a454869,0x1d232454869,0x3e0748e61c832054068,0x3c0748e61c832054068,0x3e0780e91cc39054068,0x3e0780e91cc39064068,0x1da3ac718ab,0x1fa3c4768cd,0x1fa3c4768ad,0x1e23b4668ad,0x1e23b46686d,0x1e23b45686d,0x1fa3b46686d,0x1fa3b45686d,0x3f0768ea1c83305606c,0x3f0780ed1d43905606c,0x3f0780ed1d43906606c,0x2023f4788ed,0x1fe3c4778cf,0x1fe3c4778af,0x1fe3c47786f,0x1e23bc678af,0x1e23bc6786f,0x1e23bc5786f,0x1fe3bc678af,0x1fe3bc6786f,0x1fe3bc5786f,0x1de33c5786f,0x3f8778ea1cc3385706e,0x3f8780ef1d43985706e,0x3f8780ef1d43986706e,0x2023fc788ef,0x2023c4778e9,0x1e23bc748d1,0x1e23bc74871,0x1e23b474871,0x400788ec1d034058070,0x400788ee1d034058070,0x400788ee1d834058070,0x3c4770ec1d034058070,0x400788ee1d83a058070,0x400788ee1d83a068070,0x400788ee1d83a0680b0,0x1fa3e47a8d5,0x1f23d46a8b5,0x1f23d46a875,0x1fa3d46a8b5,0x1fa3d46a875,0x1ea3545a875,0x3f07c0f51e43905a074,0x1fe3e47b8d7,0x1fe3e47b8b7,0x1fe3e47b877,0x1f23dc6b8b7,0x1f23dc6b877,0x1fe3dc6b8b7,0x1fe3dc6b877,0x3f87b8f21cc3585b076,0x3e07b8f21cc3585b076,0x3f87c0f71e43985b076,0x2023e47b8f5,0x1f23dc7a8e9,0x1f23dc7a879,0x2023e47b8e9,0x2023e47b879,0x1f23dc74879,0x2023e47a8e9,0x2023e47a879,0x1f23d4748b9,0x1f23d474879,0x1f23d45c879,0x4007c8f41d03605c078,0x4007c8f61d03605c078,0x3e47b0f41d03605c078,0x4007c8f61e83605c078,0x4007c8f61e83a05c078,0x4007c8f61e83a06c078,0x4007c8f61e83a06c0b8,0x1fe3f47d8db,0x1fe3f47d8bb,0x1fa3ec6d87b,0x1fe3ec6d87b,0x1fe3ec5d87b,0x3f07d8f21d43685d07a,0x3f87e0fb1e43a85d07a,0x2023f47d8f5,0x2023f47d8dd,0x1fa3ec7a8bd,0x1fa3ec6e8bd,0x2023f4768dd,0x2023f46e87d,0x1fa3d4768bd,0x1fa3d46e87d,0x1fa3d45e87d,0x1fa3b46e8bd,0x4007e8fa1d83705e07c,0x4007e8fa1e83b05e07c,0x1fe3ec7b8df,0x1fe3ec7b8bf,0x1fe3ec7b87f,0x1fe3dc778df,0x1fe3dc778bf,0x1fe3dc6f8bf,0x1fe3dc6f87f,0x1fe3bc6f8bf,0x1fe3bc6f87f,0x4007f8f61dc3785f07e,0x4007f8fa1dc3785f07e,0x4007f8fa1ec3785f07e,0x4007f8fa1ec3b85f07e,0x4007f8fa1ec3b86f07e,0x2023fc7e8f9,0x2023fc7e8f1,0x2023fc7e8e1,0x2023fc7e8c1,0x2023fc7c8f1,0x2023fc7c8e1,0x2023fc7c8c1,0x2023fc788e1,0x2023fc788c1,0x2023fc708c1,0x2023f47c8f1,0x2023f47c8c1,0x2023f47c881,0x2023f4788e1,0x2023f4788c1,0x2023f478881,0x2023f4708c1,0x2023e4788e1,0x2023e4788c1,0x2023e478881,0x2023e4708c1,0x2023e470881,0x2023c4708c1,0x2023c460881,0x4047f0fc1f03c070080,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a834c660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a8348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0x800ff1fc3f47e0fb1f43e07b0f41e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194,0xca814,0xca894,0xcb816,0xcb896,0xcc818,0xd2824,0xd28a4,0xd3826,0xd38a6,0xd4828,0xd48a8,0xd582a,0xd58aa,0xd682c,0xd782e,0xd9832,0xd98b2,0xda8b4,0xdb8b6,0xdc838,0xdc8b8,0xde83c,0xde8bc,0xdf83e,0xdf8be,0xe0840,0xe08c0,0xe28c4,0xe38c6,0xe48c8,0xe58ca,0xe684c,0xe68cc,0xe784e,0xe78ce,0xe98d2,0x1d5,0xeb856,0xeb8d6,0xec858,0xec8d8,0xee85c,0xee8dc,0xef85e,0xef8de,0xf08e0,0xf4868,0xf48e8,0xf686c,0xf68ec,0xf786e,0xf78ee,0xf8870,0xf88f0,0xfa874,0xfa8f4,0xfb876,0xfb8f6,0xfc878,0xfc8f8,0xfd87a,0xfd8fa,0xfe87c,0xfe8fc,0xff8fe,0x100880,0xc114a10412819,0xc914a12412819,0xc114e10413819,0x16e2a414819,0xe115218414819,0xf91521e414819,0xfd1521f414819,0xc915a12416819,0xd716615c19819,0xc916a1241a819,0x1822dc20819,0x1922dc24819,0x1ae2dc2b819,0x1c22dc30819,0x1f22dc3c819,0xc117a1041e819,0xd717a15c1e819,0xf917a1e41e819,0xe117e1841f819,0xd718215c20819,0xe118218420819,0xe91821a420819,0xef1821bc20819,0xf91821e420819,0xd719215c24819,0xe119218424819,0xfd1921f424819,0xf919a1e426819,0xd719e15c27819,0xf919e1e427819,0xdf1ae17c2b819,0xe11ae1842b819,0xe91ae1a42b819,0xef1ae1bc2b819,0xf91ae1e42b819,0xfb1ae1ec2b819,0xf91be1e42f819,0xe91c21a430819,0xed1c21b430819,0xef1c21bc30819,0xf11c21c430819,0xf91c21e430819,0xfb1c21ec30819,0xfd1c21f430819,0xff1c21fc30819,0x1011c220430819,0xf91da1e436819,0xf91de1e437819,0xf91e21e438819,0x708c114a18420825,0x788e114a1c430825,0x788c114e1c420827,0x708c115218420829,0x7d8c11561ec2082b,0x708c115e1842082f,0xe11822dc30841,0xf11822dc38841,0xf91822dc3c841,0x788e117e1c43083f,0x6b8c918215c24841,0x708c918218424841,0x708cd18218426841,0x708d71821842b841,0x778e11821bc30841,0x788e11821c430841,0x7b8e11821dc30841,0x7c8e11821e430841,0x7d8e11821ec30841,0x7f8e11821fc30841,0x788ef1821c437841,0x7c8f11821e438841,0x7c8f71821e43b841,0x708cd19218426849,0x7e8e11921f430849,0x7f8e11921fc30849,0x788e119a1c43084d,0x7c8e119e1e43084f,0x7b8f11c21dc38861,0x7c8f11c21e438861,0xb,0x8b,0x13,0x93,0x23,0xa3,0x54028,0x1902a024028,0x1f02a03c028,0x5602c,0x1982b02602c,0x1e02b03802c,0x5702e,0x5a034,0x60040,0x64048,0x6604c,0x6704e,0xd4,0x6b056,0x70060,0x78070,0x7c078,0x7e07c,0x7f07e,0x1f03203c048,0x3506604c,0x1e03303804c,0x1f83303e04c,0x1fc3383f04e,0x8304600c,0x15f20d,0x1692bf,0x1732d3,0x8584b016,0x17d2e7,0xbf173a17,0x1872fb,0x1882fd,0x88050020,0xc9187a21,0xc9988a21,0x89052024,0x19c325,0x19d327,0xce992a25,0x1a6339,0x1a733b,0x8a85502a,0x1b034d,0x1b134f,0xd89a6a2b,0x8c058030,0xdd9b0a31,0xde1b1a31,0x8c859032,0x1c5377,0x1c6379,0xe31bba33,0x8e05c038,0xe81c5a39,0xe89c6a39,0x1da3a1,0x1db3a3,0x8f85f03e,0x1e43b5,0xf29daa3f,0xf31dba3f,0x91062044,0x1ee3c9,0x1ef3cb,0x1f03cd,0xf81e5a45,0x91863046,0xfc9eea47,0xfd1efa47,0xfd9f0a47,0x9286504a,0x2033f3,0x2043f5,0x1021f9a4b,0x2053f7,0x1029faa4b,0x94068050,0x107203a51,0x107a04a51,0x108205a51,0x94869052,0x21841d,0x21941f,0x10ca0ea53,0x21a421,0x10d20fa53,0x9606c058,0x111a18a59,0x112219a59,0x112a1aa59,0x22d447,0x22e449,0x22f44b,0x23745b,0x23845d,0x23945f,0x24146f,0x242471,0x243473,0x9a074068,0x24b483,0x24c485,0x126241a69,0x24d487,0x9b07606c,0x12b24ba6d,0x12ba4ca6d,0x12c24da6d,0x2604ad,0x2614af,0x2624b1,0x26a4c1,0x26b4c3,0x26c4c5,0x2744d5,0x2754d7,0x2764d9,0x9e87d07a,0x27f4eb,0x13fa74a7b,0x2804ed,0xa0080080,0x28a501,0x14527fa81,0x515,0x81042004,0x295205,0x81843006,0x29f52b,0x29f207,0x150295a07,0x8284500a,0x15529fa0b,0x155aa0a0b,0x2b4555,0x2b5557,0x84849012,0x15fab4a13,0x1602b5a13,0x2c957f,0x2ca581,0x8704e01c,0x2d3593,0x2d4595,0x16a2c9a1d,0x8784f01e,0x2dd5a7,0x2de5a9,0x16f2d3a1f,0x16fad4a1f,0x88851022,0x1742dda23,0x174adea23,0x1752dfa23,0x2f25d1,0x2f35d3,0x2f45d5,0x2fc5e5,0x2fd5e7,0x2fe5e9,0x3065f9,0x3075fb,0x3085fd,0x31060d,0x31160f,0x312611,0x31a621,0x31b623,0x31c625,0x8e85d03a,0x325637,0x192b1aa3b,0x326639,0x193b1ca3b,0x32f64b,0x33064d,0x33164f,0x33965f,0x33a661,0x33b663,0x343673,0x344675,0x345677,0x34d687,0x34e689,0x34f68b,0x35769b,0x35869d,0x35969f,0x3616af,0x3626b1,0x3636b3,0x36b6c3,0x36c6c5,0x36d6c7,0x9686d05a,0x1bb36ba5b,0x3776db,0x1bbb6ca5b,0x3806ed,0x3816ef,0x99072064,0x1c5b80a65,0x1c6381a65,0x99873066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x9a87506a,0x3a172f,0x1d0b96a6b,0x1d1397a6b,0x3ab743,0x3ac745,0x9c879072,0x3b6759,0x1db3aba73,0x3c076d,0x3ca781,0x3d4795,0x7a9]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x1e3608f812901951c2634d85128d8f1afc36386c0864f1e343c783268663014c02280e5067e0d0c4f943298e120a0c4f6432786620ca419389cc8663273c19889ee97b3057c1d783c89797196432d861717952f5e36086bf07621b1c3f54bb5875e09745da4bd5832a06ba5e9c2e305b92f4602a805104ba0a3c15b4bbb8b5e2eea5c0c00f170115662ac85869777125c25f43a980aa01441d4829117752f3e3328bcd8c6e2f2e3238512979314b430380070a252f1e3b2886710052f162a2855e97870d0c07246538cb2194c3314bc187d60ad25dfc291056d2ef6250858697772ed415b4bad8bee14dc2604b7f8c4e2eb2372c87316fd141e29c86e50a0d2ee622b843a88a3085c228843a976f015402882b5176b0fac1e44551818215425d9c5af0a8a159a2a8c55113a12ec60df80de899f120c23f87508983142426084ce975f16e44378658975b14ec4398658975716dc3b7856080eb136c03a89de97470154029805117452ea62db87670ac12e8e5d181b6974f14e43728500974b0a5455e4ba387060d8a267c5090a0213442674ba18ee219ca5cfc4c90bda13fa5cec0b703360d440a2844b0875184604586109737067c21d4b998a4a13723d9c7c30f661ef23cbc7bf0f2e1f0a011c0a70046032a5cbc2df05b92e5614a843a972709fc2084b918bca13642804b8f814a037a5c6c6350cb92e2e017805a97131ac426986b2970f00ec02d4b85816e03325c1c8610e2a1d4a5c0c86d16ff1be43a84b7789b22dda5bec8750ece1efa5bdc4c90be213fa5bcc0b715452dde24785e70a012dd61cd87d696e31c345b6c7170a251a9635286f510221bba3c0c78105b908ae19e822b06c52afe29c8750957b0aec55dc45508752ade1d5839904da0f4a557c0b7014a034a0ccc46d03320cfc0d78aa987060d92375c6eb16ed1bb63768b6c953b2afc55e46e98dd22a72551c7670ed203323c0c2df002105ae0b58399078d1d8e0508269056d1d86306860b04ca09ac4eb869103ff124433b416f8876110c0b783f107e6021410081fe8ebf27644e586910ebb125c33f46ed96e22dd4375cb7916f62dfc5be46e995462aa45578ab7157e2aea005c78100150026005876300111a8e005876100111a86005875f00111a7e005875d0011001e37680068d3b1bac003469b8dd2001a007c6a3001d1a66350800e8d2f1a7c00746958d3a003a349c69b001d1a4634c800e8cdf1a5c007466d8d2a003a335c693001d19a6348800e8007002c33780028ccf002c33680028c1f002c33580028c1b002c33480028c17002c33380028c13183c00346078c1a001a302c60b000d180e30480068b7f181c00345bd8c0a001a2ddc603000d16e62df800e8b6f16f400745b58b76003a2d9c5b9001d16c62db800e8b5f16d400745ad8b66003a2a1c5b1001d15062d7800e8a7f16b4007453d8006150c005453b8a82003a29cc53f001d14de29e800e8a6714ec00745318a72003a297c537001d14b629980068a5714c400345298a5e001a292c52d000d148e29580068a4314a4003451f8a4a001a28ec523000d146e29080068a33147c00345178a3a001a28ac51b000d144e28c8006800b001c28b80048a23001c28a80048a1f001c28980048a1b001c2888004898b001c28780048987001c28680048983001c2628002897f130c007400d801e130400644bd801e12fc00644bb801e12f400644b9801e12ec00644b7801e12e400644b5801e12dc00644b3801e12d400644b1801e12cc00644af801e12c400644ad801e12bc00644ab801e12b400644a9801e12ac00644a7801e12a400644a5801e129c00644a1801e1294006449f8942003a24ec49f001d126624e800e892f12640074495892e003a249c495001d1246249800e891f124400740018006123c000448d8006123400043938726002218dc31b00110c6618c8008862f0c5c00442f385e60022178c2f100110bb6176800885d70bac00442e985d20022173c2e700110b96172800885bb0b7400442db80120b6c005427b84f6001213cc279000909de13b8004846b08d4006423384660032118c231001908be117800c845b08b4006422b84560032114c2290019089e113800c82df05bc00240ff81fe003207ec0fd001903ee07d800c81f303e400640f781ee003207ac0f5001903ce079800c81e303c400640ef81de0032076c0ed0019028e051800c81430284006409f813e003204ec09d0019026e04d800c813302640064097812e0032048c09100090236002808d000d022e002808b000d02260028089000d021e0028087000d0216042800481070014041800681030014040800680ff001403f800680c30034030800e80bf003402f800e80bb003402e800e80b7016c0064059801a01640074057801a015c0074055801a01540074053801a014c0074051801a0144007404f801a013c007404d801a0134007404b801a012c0074049801a01240074047801a011c0074045801a01140074043801a010c007403f801a00fc007403b8076003201cc039001900de01b800c806b00d4006403380660032018c00d0062003a017c02f001900b6006802d001d00ae015800c805300a40064027804e0032012c0250019008e011800c80430084006401f803e003200ec01d0019005e00b8000802b0054000401380260002008c0110001) ((.seq (ReplayFast.packedGroup 6 0x11a44f189d50a762e0202cc31104da0f644e989dd13c21b243818399079611641eb83dd07c60fb4205806700ba27a422e805880bb199c306805d00fa139c036c06f0d8d01764f087150d3e1a8402e809f139227543bf88650d2e1d4a02cc9e10d9227a4036805d00ae016404f89d50b6a04fc389870d13b6089c43f800f0ea21bec27b8b08844f08ac4f1413f93c21a7c350860f0c1a2c0c4f1877f06c608ac34b834102731a2c4ed406d93a6019c35080090cce183403e84e700de01b435f87eb027204fc49881250246061c36089e91382000c4dc89bd0e261c644ed8227087610fc0f282ed09a70d2c60d440b93ba1a7c00486670c161ac435786f90fad0f664ee89e10d921c0c333860b17122bd458085f113c21be44f386f713b209b436486fb0de2252c4ea847515ee2c3c1ec853913910f6637c89e70dee276413689d508ea1b2457b8b0f0b6e027c37e89e9032a0f642058311061e134c4ea85450a92272c07b802f065a05fc5d881ae89a7123c2af440b93aa27a40ca8475013e199c30683c907c20f7c0d781b101ee060c0bd89cb0a8a134c20586c30d8a01bc2e9892b028d102e35080090baa1faa1ecc9d513d206544f389d904da11d457b8b0f001e027c11689c1000626e435089bd0012199c30687410e261c6438b89db07b201bc038806d0d7e1fac2ef856507920f8422c83e5035e06c421d843f009e06041a5840b162a082a2b2c5b713b2279c351869f06220c3c18187bd0aca0cbc2a2879087b3279c4ec826d13aa11d4587809f07b20f241818b1287b327a44ea89d9045a270400189b9137a0f8422c83d907ca06bc0d8843b087e013c02481810696102c1058095162b071460d4b138b6e27644f386a30d3e0c4418787bd065e1e442a2848f0abd252e4f08af704da16d429d85eb13d62c4c4a54af78cce18341d583af07622bdc4f44b1393c214ec4f586a30d4226fc4dd8b0f10fe003c4e48b0313d21c4c38c8717032a276c289861f0cca18d44e883510f5a10ec22c83c906220c0c3df4b0f845a278c181831f01fe2c365fe83c8929717ac2da822d0d420024333860d160e27a41d58b0910fe1d044f1831f12961b0436184df89be1faa584cb070a761a8400489bf1376199c3068bdd0cb6144c31e87170a461fac3624b078a7626fc4dd8bcd10ca196a4a5c9e3060609b434f86a1075e0f241f6836101f203f44e5848f129615143bf855e960714ec43f800f0ea52c064f089dd0c161b2433387cd09921aba57ecb7d13c52bee333860d0fb22bde38a86c295eb277430586c90cce27943e684c90d5d2bbe07f8bd493e32794333860d00de01c435f86c70d821f844f487410e261c640ca84631006276c3b3877513c60c7c07f833d17720d82381c9dd0cce182c0b2815713ca274c36687cd09921aba369cbdd16d90ca60b089c513ae124c36942878fb227a2141c28705060ca438189f095db148c29686c08da7275c306860b02ca05844f289c50da62e82575c1bd01a114c62a18531093212fa03dc53700f61402571c5f910be196a040cb1b162a2c3c5848b0315fa2bdc5768ae315ce2bac5778af515d22bec2618b0115c22c1c0408b0d16322c7458945cb852211ac15b44d38b96134c2e64c298ece21d43de4c238b1616fc2c3480b8ee21dd461146a990161aa44024c27867e117c1b24c258cda1c6c3ac4c2386ce0e140f3446d867e11b41b1431786c20c5c1b14c2181fe11b40db46d5803e075c00d435786c20d5c1b344db89b61b54280452790d2149a005c5870b1a002c3ca46258742071417745278c4e196224ac4950c4a149a60fc059009a0834105827b038e3076042808f00212bce4e089c315e52b364dc89bb15992b5e4de89bf15ad306e1f783f107e60fd460cc2dd05c2021260bc00f10fe1efa60ac00f10c21efa5c5c03b01da2e2a609c17b0146104421482b4982321543c287c0981f021c04d8092836306c402b81b2981b1b6c37b87508c3f184c30f8512981716c44398c098c4e19925c1c39902f60f4c1f081b2908f211c3d1843a93d711c422e89e313d227260078b82938f017c2a1853f13aa272c04f817f0359153600684b70a9902c62a380b1139505e60b8817901091536305860d0ce912be25784ad0a1114f629e89cb13a602c42a643138626271c18889c886270c4c18a89ea8a6714c42998512980f03f418480ca980b073c10b4c03805a123c06647398e721c6c15b42458066006a121c24504860512600c7d90fca0f22373c4910dce142a5ffc04701c92ff61f6836097f700ec0724bf9819a0f6c1e34bc380762f0a5fbc2c5056d2fd63b287d90da620125f9c6170c56144a5f8c0a1004e01bc0b0807c819f0dec1bc80cf0096037a5f7c3af04ba0f225f6c5b910c6196a194c70706512fae07f836282db121405180fb02da06da416c27f045e0ad2145c17b063e0a2c41683a308212fa6196817f08212f9e0e781e6970f03bc5c34be588ce0a5416042bb81f606b208ec2bb00b20afa08dc11d0236037a5c5c22f17152f8e2f787cd10112f8629b85fb0cb52f7e06e80da97bb196c2dd865883d70af416182d305ae016c0f5820504392f6e050806f057a0b1416582cf00fa0344087814893e70c3c55749ef8e0a144a377c08d0ddd27b603a84dc939f03ac07249cd81c6037a3c7c09d01322b845748af115cd) (ReplayFast.packedGroup 6 0x17542dc84068bab065404f826d13ba199c30581af17060f842ea89d307921f34357440793c21b244e489e9032a271407d809f1702279c4f58af7001e26fc4dd887f16061d4438c870d0e2e1bec2898407019a02dc05e89d10c6a25241e483e108b206dc423817f0b4e15ac4e54407837a111c1ed81b7087e101c1e9475993c21b245c089e713d627141878af704da27244f4800f137e26ec4ea887f0b722c0c3a8870d0e2e1bec2898bdd0e7e173c1ed83c9156e17bc4e9473f93aa03d407789cb13a218545c645cf93aa2f744e280cb019a02dc4e886350cba18542e789cb014a274a2eac3e1156e133e26489d2899b06bc0db86190cc90f9e4ee89e10d92183430589d70d2e124433b43d993ce27944ee869f0012199c30586b317122dd2120c9d510fe196a033c4cd00ce274a0a6c0bd0b42274202cc9dd13c21b24306860b00b2275c34b84930ced01664ee89e10d92016457b89e50fc205344ea85b50bf214ec43d8bdd0cb225ec37d86f107cd053602c89e113ba1b2457b89e50fc20f644e986670c1a09044f483b7029a1afc4f387cb0ba9090602c89e113ba1b2457b89e50fc2199c306871515f61b1412084ce829b05ec04f89dd0d922bdc4f287e10e06199c306860b029a0edc23186bf0d861c4c4ed873f0eaa20143a084e70d611d563ba876713c603fc610838304551cfe57b85ff13c901661ec89d313ba278436487030cce1834305805913ca27c404f875904c61cfc35986b10f96279c29c817b1296139c35f473f93c2277436489e515f627a40ca809f13a6199c30586f913ce05ec23187550e261c6439f89db15ea102c35784f7124a1d04495440b8dee276437c86fd0f9e102a57ac9e90846116c0d88c21087616d44f1835316f91d564ee89e10dee276437c86fd013e274c36486670c1a1b0436185d50f9e1d524f8c9dd13c21b244df89bb0cce18344ea85b50bf214ec43d8bdd0cb619644bd86fb0df21bdc3788513160e279c4ec87170a46190432489e9045a1b04581875313a2278c33680f3067e117c18f89db184e0a745dc497b93ba278436489bf1376199c30586b109be146c5b8475980b227941ec89d313ba278436487030cce1834305809f099e1d6435986b10f96019c4f3853902f6252c35f86c500de1c542b2807d13d21d440dd8195001e30844f1494b93c21f643f689e909be1d440ca84630e261c6400789db13c6249619e8c21089a10ea3acc059099e027c4f283d913a627744f086c90e06199c30586f90dee279c4ec817b045a1d64357806709ee27c403e81bb124a1f644f4819508c606c4610887b1257278c3b38802924b2794333860d0d8a1d04404475993c21be44f3817b0dee276437e809f0d92199c30687cf0eaa1afc362871513d20654231840b084625040d8475593ce05ec4f087ef0fb227a40ca84630816108c22d81b1184206dc2da89e301e22c0c60b89d10e32211a267c09f13ca0f644e989dd13c21b2438180710baa1f2c3e78565099e279c3ec86b902f627a426f819508c61bf437b89d90816108c0d88c211606278a2eac9dd0cce182c27386ae899f01c44f283d913a627744f086c90e06199c3058565099e139c358456593ba1f2c4f3817b013e199c305887b10ea21f44f180ff035a06ec211807d00ce1ac437b828b13b1137e3ac84bd0ea9133e4f287cb13ce278436486f713b208b427788050eea1d9c176440b93ce05ec145841113c60cbc2db800f18510bb64f1847901fe1bdc4ec831f04070a2c215836080b30f644e989dd13c21b2438186670c1a182c02c82030d621abc37e86fb0df21bdc378839f13b2102c3fd88010fe20f9c176895f0d850bb613689e708ea05ec1cf87130e2a1cfc4ed89e905da06542db84cf129206c2267c17b08ea1fec1cf8423051610444bb87bc88d306540d843e7937e26ec333860d13aa16d429d8bdd0cb6144c38b85230d89080e02c826d07b2274c4ee89e10d921c0c033853908d204fc37d86f90dee1bc44f389d909ee139c1cc89eb079a0f5c10184cf0ea600340078b0f07cd133e1368399079a11641f087130e2a1c644ed89e905da16dc1f3809f02f606540d8843b1842251c60b43e796122752101c6a10012199c30687410d8a1b04037893300fa1fac04f886513a904fe4e989dd13c21b2434f80090cce182c359839f0fae2e044f1830307960f8c1f383ed027e1b943a884cf0eae275442b871301fe27a411389da827f27843648b8113c60c0c11986a10012199c306866d0d2e1a4c4ed81e703ca27640e7813f0eaa1b0c360885709bd04fe4ed89e313c21b2438a871913d204fc19e822706d20124101821888d3278429c826d13ba1b24333860b08d21acc3e587fb0f9e279c4f587510eaa19b4349800f0e2a276c2a4c9d905da27a2234c9d304da2784364869f0002123435086670c1a270c37c86f713ce2764492893709ee123c29c895f09ce0e644f58afb0d8227a4389873f0e82276c17685b712f62ea42af8b7d0f7a154429e85810aa6166c25f42ed845a278c181831f067a0f4c1f6836880b327744f086c90cce183430580590ffe1fdc357895f00bb139c35f4059862209b41ec89d313ba278436487030d3e1a84333860b00b2279c37c86b30d620e7c03383cb07c20f5c02e89e9027e14e45c089e30efe1a5c37289d5013e2bba09fc9e108ca))))) ((.seq (ReplayFast.packedGroup 6 0x21ae15b82c104fe1e2e307860b13b21a4c34046d38f96279c03387cf0d9a101c050860f0cce183430585fb098e139c27a87f10fb21f843f787ed13d21b24360829b0fea099c3c582b705821d1c369827f09621a044ec478b93ce0e343c5805f0b6a16e42d889c513c6272c184832106c11fd6306860b0ce6275a3c5c9e90bf6279c4e980a105a20b343c5819502f6047c0db891b01f6157c4e2478b88aa10a44f4829b0a6e17ec4f389d3137e26ec5f08bdd0cb2067c29681890876144c317872713b60cf41a989e30f7e1f1434a878b17262762369c537137e26ec4a1870d0da51b26050895900de097c14886c88fe30284333860d0d7e1b144ac806f04be255c364cbf700f901764ee86cd0cce183430586c9097a00344af87f50d661ac43f8805c8feb17ec4a487f50cb2147c43547f592be277436686670c1a182c3fa87fb0d7e139c357486b9292257c2fd89dd0d9a26fc4dd86670c1a182c5f08bdd0e121fc435784e70d821a6c400c52d0a251c264df89bb0cce183435f86c309ae1c22364c05904861b241c682cb085227743668703137e26ec30786670c1a182c43587cd0f961f3c3fd88010fe21ffc4e989e712da14dc4af89490d7e1b0c27384ed09ae1ac433d82830d36275c2d5893d0a3e1044385851312ee25445ee84b10cfd16ae32f86590b56017c2da85b113a227144f989ca90d7277436686670c1a182c35786b30a3a25b427b84e709e213d44af89490d7e1b0436387f70fea1a6c4b189e90cf6275c43589550e7614b45f0805f0b6a16e41138979861e2712435c9490d461a844df89bb0c1e18344ed87310a262f7425485b90a861a1c4bc87ae8d9325b413489dd0d9a101c05086670c160ad415b82830d661ac43f886670c1a139c4b186c488fb2764307860d0c161a4433d84ad0d01101e306860b00c208c4203867913ad101e11a823113c61d944eb43e785061be437f82b5045e2762121c9dd0d9a199c30582430f9a132435742a58e6a1b0a121c9dd0d9a016438186670c16274c12187cb10d61abc35986f905061bfc27389d909ee13c411783e710120a943ec89d508de27a21f3c6670c1a119c4af86c713d10a9643580a11012200c3ec89e908de0a9423589e3178e2ebc3b4876713ae189c1f342438142199c30689e7051a11f4230847708e611ec4f489e313aa1f642dc85fb17c220145fa86430c9618fc3b4876713ae27444e28267046203bc05b80cd02a20b2c0f981e704862bec361873505790f9e4e289cb04ce03d405282bd0596032a1d9c9c504db03bc5c2405993c214e402c413f93ce27543e687cf13a605ec0d68423082101661f38059138a27744f086c90e060ecc4f1823301fa0c2420389e504da2bdc09f86f913e2279c4f58b0c827f27944ee89e10d92199c3058b89027d27c637c86f713ce01ae18f89d880d301a40358010880f0f9c02c89c50766278c18480fd046627744f086c90e061a8c34f840713aa027c4c886f90dee279c4ec8479063e1e541b0838306f206bc0d680cb032a06440bd817f030627a44e889d313961c5442e89c70a96161c25987529323275404f89c513c603f44ee89c1000626e44de86670c161acc5c486b10f961f3c4e9806713ce05ec23c81ad037a07041c180cb019a008c09283170152146605d80b90022040c5cb440787ce01644e283b313c60c2407e823313ba278436487030d461a7c333860b10f6101c26286fb12f61acc5c486b109be1d443e589d30a321c4c38a800d0d26279c4ed89e913b20cf422f831f06c61e541bc80cb014a02ac2c389ca880f278443d83e700b227141d989e3061208cc4ee86c90e06199c30584070d66137c3a887cb0e2a1c3434989e70bf627a44ec831f1255101e4f0887b07ce01644e283b313c60c2411989dd0d921c0c34f86a10df21bdc37889e713b20c7c2fd892b13d21f6457d8407129220144c8877a925727144f180fd08be0d5c1c18379019a02dc4e889c70bde196c332809f032a060c61045ef937e26ec31a86410a25101e4f08715160e00343a943b393ba278436489bf1376003c20389e510ea1d4c3a8870d0e2e1bec28983b313aa16e42fd8bdc876727844ee86c9001e101c4f288750ea61c344df89bb0ea21bec38b85130e26276c38c89c913d22e044f383e700b2271438186670c1a027c07d819508c60ecc18a83090bde11343ac843b0fc20edc35f84ef10091d661a8835313a216b43df45ef93d2118c4ed88750d461a840d781b70b72305c0bd835313a617bc3d643b393ba27843648b8113ce27244f48463032a01644e280fb013e003c20389e510ea1d4437b89d90ea61c344df89bb0df61c5c289871313b61bf438185d50b5a1d641d983b7076a24ac0db85ef02f6274a495c60d0d92199c4f287e10d7e271407d89e71382000c4dc89bd037a108c06580cd017213bc40487cd0f9e274c0bd802301521044008831d172d1d66381805913ba278436489c9001e101c4f288750ea61c4c4ed8b8113ce027c38c86670c160d1c4e987cd09921aba2f7c1af0bde18d426645d5832a271407d89d1016e0d4401d89cf01990d1e4f48463032a271407d89c1000626e44de817b036e06f422680cb019a008c21d843f015202ec05c8011068e0fbc5cb440793ba278436489c913d22e044f383e700b22714381826d15ee0c3c4f5875901f6) ((.seq (ReplayFast.packedGroup 6 0x16433c82830d9a101c12180a10c72256415a463980de018c33c810b0a3e14dc10189dd00b20a0c12186cd01421c0c4df89bb0c1e199c3058429058a01f42fd893b00ce1abc3e587cf13ce104418f8321064627644e586f3092e185433f85130972135c2854063821614dc10189dd00b219e4141805d0d9a101c12180a10e06278c43b806313d21f6431c8be30f961f3c4e98851056a256457d485193ce06244f487d910ee16e428f840708520b2c16984170bf62fd440289d70ed21d9c0f389510e12073c4ed879912c21cbc4284951938a2f7430a80fb139624e605280ca80c7278c43b85b90cf2042c28f85370406277402c828300ba1b3420382430e06199c305851d0d5e1f343e587cf13a6279c0c485fb05ce0b1403142e7850602844df89bb0cce183416082b505360a4437889430d820b5e5ee84d70a25018e4f389e3080e028421482d705920b4c20884170f12018c03e80710fe2142c3f7807789721ef2031c9e30f12028403b806300ca0b9c0448299033a025401c803713b62744337879f0f810b9e4f1878907e60fd44e08003137226f4042808f002224e43b4876513ae079c0f281d905ce306a49cc9e30f7a1f14337869913b60a5401a8353042e074c4eb47898f120cbc4ec45bb93c6199c30689590e8a1d2c4b386c30fde1ef228ec2830d9a1aac03385fb10ee16e420388030ece2714364851f01421d1434d82b505a2093432d8939032a03ec0db424d937e26ec2dd8800821714dc10189dd00b219e4141805d0d9a101c12180a10e06042c35580670a3a18e44f4824d12a2278c3a2869b0b7221dc15a82cb0bf6200c32c86650ece17bc4e289d101f62de231cc9dd0d9a1f6442f85fb1011093628e80670d560a0c3668407014227a44a887450d360a6c31c82b513ce0b2c43485fb099220244e987e1049a11b43324951880e1b26333860d09ce1b24360463993d2147403382830d9a101c05087450d360a6c15a82d1059617ec26484e713a61fc449987e1049a198c236c6e7127909364f4819f0bde2af419f89d0821714dc10189dd00b219e4141805d0d9a101c12180a10e06270400189b9137a199c306860b0d5e1f343e587cf13a6279c2fd846d10f6217c3fc87ed10ee0ad44f489e305a210a416282cf05920b2c1c6824d0d360a6c31c86bf00e2149427684d900fa1cec3fa80630dce24cc331819f02160ed43ae841b085e0d941b4804905fe025460d475d8c1e182c18f8321064627644e586690eb924ce0ca817b18411b9e2da85b1138a272c0528c06821727a44f38283033e051c55e810b067e10444e8831f0bde1c044ec4639880e01bc49986bb076e2504364850b0dce12dc24789d70cc62714603819f021e051a126c70300b2277436682030cce182c357824300ba19e429b82830bf611b43f680a1080e21ec15a82d905ae115443b89e310be27a43fc87cb13ce1f344e989c1000626e44de860d0d861b140378291076e1b2427680650fea18e44ed833d039e085c221824d006a24ae1f783f3046e247e11c80108c7325044f483b70c1e18344a9863909560034342866312ba2e6a31cc9530d461a84307860d0d121a2c24f895d0f5d131634489da88db1f2c4f387cd13a60a0c3668407014211b440280cf0cca19640d0817b098a06dc07d89c50ece03fc4f144c581420b444a182b4819f017c2da85b90b62150c49e89c513c6272c4e88315030a0c8405280b7019e0d82236c7cb13ce1f344e987cf05061b3420380a10fb21f843ef87ef0c7211b435e850b128212dc32c446d93d2199c30686c108da196432f85b50b7216c42a1893d033e1b4c4e289e3139619441848321098a0014495446d80e202840ca817b08da13b44a182b505a20b3c0db814501f6247c4a4c561138911b602f85b50b72150c49e81b7138a278c4e88383061211b231cc9e913ce0a0c3a282b505a218e4296865f0cca06540bd805f036d18e64f4829b0d361d1414189bf13761cec31c85130e0227644a486590cbe150c0cf865092930ad421482d113ce0654609817b05160cbc0db89e300be19bc3de46398e8a0ad422a82d113d20a6c34d89e7098a1c2c3348639032a304c0bd8c21036e278c02f87890f7918e64f48bdd0cbe16e42a1863913c6274419f843a8407277436680590c1a182c13389d7040612d425e8676840725244ee86cd0cf2182c02c82670c1a275c33985fb0eca278c3b889c501fa1dcc12f805d080e090c38189bf1376199c101851f12a21abc3e687cb0fde274c4f386bf0d86149434d85130c2a272c19080a506c20de4065495193ae182c30686cd0ce61d944f18771138a03f43b98283080e028433386ab10121f644f4849109ce19dc36087470cd60a6c4ed82b9071a089a4a4c60b00b2099c30689dd0d9a275c339825f0cce1fe43f986af09ce1afa101c05904ce275c305860d13ba1b3433987710ee624f412f86790506017420382430e06199c32c86650922250c33b86910cd627644ed820312921abc40484e70fb21b044f4869b0bde17524a4c6cd0f961fbc38580050e11080e4eb860b0c1a19cc3b289e30ee2271407e877313ba199c28e87050d5e279c3e6831f0406274a369c6670c1a2bb233cc05913ba1b3412187030cce182c3598b890da61ac2339c673097219e249ec9d70c1a182c00684b70ced246e14d873513d1) (ReplayFast.packedGroup 6 0x19c03e426780c6016402e89e50e06277434f86a1137e26ec333860b1712099c4f1823508fe0c1c3be877f0b6a17ac249850d099214dc2b9850b09ae187a2b9c5370ae6194a286c28313ca09a405080050a1a1bc415a83eb17de300438442678c1627743338b8900ba279402c89bf1376183c13386370c8e16ec23989e700da27ba2ddc05d00c60c4c13385bb0c8e218c2dc860b13ba199c5c4805913ca09a40508703137e26ec26485370bda1abc32c87d10faa187c4f383c70de21bcc1f5882d13b10c4e3b6876f062516ee031805d00b21c0c2b9c9e5090a2774305866717120a0c13480a10c1a13244a1894512821abc36387d509da0f1c1f582b50a370184118867713ad099e43185b90c1627743338b8900c6016402e89e504d202843818537099217b4357865b04ce1f54242894507c20f1a133c8630b721a8c00489bf1376270c32d8665090a147c0c6861d0c2618844e580f7036e06540c889d10f36099c28987330932212c2d1881b130a15ca133c69d0e52212a031c05900ba27944ee89bf1376183c333860b00c611cc23f848508ce279c4f189d513d201b413386b70e0a1abc5e684ee8a2b0a3c4ed44ef89e213dc5f642678c1e277402c805d13ca018c23989e708ce27a4036848513aa11fc4f185b9090e199c30586b109ee199c30589dd0d62275413385150a36194a133c6670c16277435889d5137e26ec2788bca80db023439486a480c701641d1823100ba279413480a10e06277435080090cce1834133806700c6132427384f509ee0ec44e984ef00da13a41e683d700fa01bc36386c113d214763f5829b126a0ada036c9e504d2028403683e70732279a277c9e507621a8400486670c1a0b141f5807d079201bc18783030d8e27144f187eb0bbe2eaa036c9e504d20284333860d079a04ec1eb89e900da01f2121c24313a913a64ee86670c161acc3e983d88737199c3068af707560ebc1d88763054a27a2133c05900ba1c0c4ee86670c161ac435780090d6e1a7c4f289e707361f5c1d1823104d2028400086a10cce18344e1813b13d2099c16883eb079a0f1c1d783b1061e0c0c35f89c513c613a427684ef09b216dc2af85610a8a17242a889cb0aa60b9c4ea840982fe03dc0d642e790c6190c3324267874608c409d89e90506279413480a1137e26ec333860d05ce0ad43f2874d0e9e1bdc378874b0df625644ec86c709ae13bc1338943179a187c32f426793ca09a41e6842d07c2279c05089d5161e2fa44b589cb0b661efc3cd89d1048703c40c881ae82770a0c4f2826901421a8400483ab079a0fac17382b512e624d43f5405d80b2028438189dd0c1e199c306860b0d9a090c203805d13aa04ec3ec89e9032a102435886af05061f343e587cf0fde1fb4085820313a6279c1d1817b04ce06c415a82c108461d2c14a841113b61a244f884a90b75102602e89d502761f644f481950fc201644ee86cd080e090c050870300ce10241688455036206bc02f80ff01f603c407b89e3138a27444e5876709921b244e9829b108e05ec4f3886708871e143e2440993ba019c09d87d913d2016436684070486028438184090506080c364440993ba019c02e89d502761f644f481950fc2016436684070486028438186a30d3e183c333860b0d662e243e587ef0fda274c4f3817b036211341d182670d920a6c16082b710d610fc21d827f0e8e1c4c20489d90d06276c24b833d0eb21e4a1d1c60d0c1619cc4eb413b80b22774366840704861c0c333860b02760b9c03186b085cf0284333860d0506080c361825f12b20ad2101c74512360ae209dc05d00b2277436684070486028438186670c16018c35886af0506042e21482d113aa1f343e587cf13a6279c0bd81ad0362017c07f80fb01e206544f189c513a227a43b3879b08221e2442d87c480c7019c27387f080bb01644ee86cd080e090c05089bf1376199c306860b0cf20a0c101810b0a3e018c31c805d0d861afc3a2869b0a4a0ad428984290c2e185430c84e713ce272c35783210f9e104202ec6790216147c29b820313ba016414186cd080e090c050860f0c1a1f644f4805d05820ad414a829b10f61d2c2fd89db0d1212a4173405d859610a416887d913d2018c33c810b0a3e14dc4ee80590506090c36680a10e0626fc4dd86670c1617ec02e84e709da135c35787cd0f961f3c3f787ed13a6279c3fa893303121b9c2088bdd063e144c37989d880bb17ec1c682cd058a11543ec89e90fbe1f8431c80630cf2042c28f85370406277402c828300ba1b34203824301421c0c35180010d42199c30689c30d821d1434d829b049a0e8c25584b9001a142c033851d099201f44e9873113b61cec19e850f088610ec3d88195033604ec0988be113a221a43f985a30b42279c2aa81890c5e04942ba84050abe03f41b247318d36147c4df89bb0cd21cc438586170a250e8e02c87d913d20a6c33c869b0e8a0e3422a84290fc2018c085851f0a6e080c4ee828300ba1b3420382430e0626fc4dd860f0cce183430588510e62187c28989d30c2e185430c89e713961d7407c841107461abc28e8365184e0cf41a089d11277127c34348518a3e1a6c12689e913ba199c30589db0e760cf4287852b087606540cd89d10a862f8443487ed13ce1c2c35784c909ea274c25f8189092e18ba31cc20313ba))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x1bc435a89c5016a0c5c4f189f108e203f41b0431793aa27844df89bb0b7221fc581807f06231c7428940b5938a276c4f2826907b603ec23a80cd161e02dc4e880b38f3e01a203fc9c50e7e173a03cc01513c218343058697092219ea00ac01d13be27941d7816505ca098c4f0802100de277434f86a1062200544f1877d0efe08cc34b86d700521be437b86f10df627c44f389d904d211c41eb83ed161e0d844ea805700be03cc07c853b00fa27444e585f700ce17bc2f5861d0cc500a64f289e113ba199c30583d90d6213a403383cb0a720f5c372807d013e275200ac9e113ba1b6c00a89c50b6e1dac4f282e5062200744ef83af02ca098c4f0802100de277402086fd0df21bdc37886fb13ce2764134822d085a0f5c1ed83e303ce073c4ed853900fe01e42f584f7005101e64e2848f0a72279400e89df00de277426485f10c7201e4285407f93b62784007860f0c1a1d4c3da813a80f3279c4e285b7000226fc38e871b09ba27a42ec85dd08ba09045d9806397d2272a020c9e113ba018c1ec401593c2277400a89e70082018e29c8b808083278436d89dc807f1c6c4ed401593ca0b94188869f0d4200543bc855b0aba00f62db89e502ca000400e89df075e0b94131826907c60f6c1eb89e1001e008403789dd137e183c30686db0a72248449383d90dee1bc437d89d9045a079c0e789db0052142c26e85210a4a1a22014c9e10a721b6c0b28067099201f44e9809f0052275200ac9e502ca0b94188801d13be0ebc131826913c2277436b86710ed600544a783d8802b278400e89df05ca098c4ee86d70a720f6c1eb89e502ca008403786f10df6005403384c909ee01f44e9809f13aa16e4014c87f160600a42d5401593c2277437d86f10dae27940b285eb002a017c07780f501f627444e589d50c3a21fc2f685ef0cc10056172892d13c2277437d86f10dee14e41ed83d7001e00744ef8263004201bc06680cb016e02e44e885ad002a01f404f89d510fe17b42f7865a802b247424689d9045a0f8c1ea82631382000c4dc89bd137601e400a801700b60044031803f008202d403f84bf007a126c0e7892903da071405942e593c22774306860b13ae1a5c36b84910ced09a61e483a50795016632c8029849a196a013c60b0c1a27844eb869713ba1b5c33b84b50746199c35987f90ea100864ee860d0c1600b401489d70042278434b86d70ced00860168029004e271402c89e313ba01544f2847f004101664eb860d0c161dac34c867480ab275c3b886dd0745008600e89df0052275c4ee802106261b7c1d1402182ca097c01389c50052275c02a8053005a183c306860b17de0fac1f680210cea19dc3b586d713c62f441d4876306c6276c4f482930f4e04ea010c6970cd62f444ed401d93ba270400189b9137a199c306860b00b200b4028805300aa00840148027003a00444eb8329138a0b7c36586730ed61dc43bb867713c6279434b866b13c2276c23f826905ca0ad43b18bd105061ac414b84e70d810b964f289e31382000c1f5838d07920f1c18b8361074e0eb417282dc80b3277436780588aa726fc4dd8bf28183274400086a1138603042a9467981e6274216dc9d101e62f0a041c001158a2bcc5668ad7091a2b040318ac301062b2c5a68ad116a62b545a48adb16862b7c59e8ae5166e2bc45988af916562bfc5928b05163e2c2c58b8b1081231a8c0048b690dda2dbc5b386eb05b62dca00ac091002a018a327c55f0a8a272a2ddc6270cb914762c684a10b45110e4f389e30d461a7c3e287bf0f121a543c8439f8c9e1934289439b8d2a1e1c3e1426790aa110a09dc68b09561a12038c60f0c1a276c39780708273276c038c7990cde1a2a034c60f0c1a276c337893a80c7270400189b9137a01a202ec7d5073e274a02cc05900ba2794134870313ba199c3058063062604e44f4846707560f241eb83eb00e21ac431c813b0462146c24889d680e327944f483ab08ce09a405086a10012199c306806700fa01bc03884f50d7e1b0428d851c82730174031831300b22794134870313ba099c4ea8485027218e42dd82c507ae0e6c1e445bb8142139c27a84f109ee16ea31cc9dd0cce182c35787d50bd504e602e89e500b2099c4ea848500c60c4c13480a10e062774333860d0c160f1c1eb83eb07da04e411a80ff0c721b1c27386b105060ad44f8896b06c118e602c805d13ca09a4050870313ba199c305806f12b218de03e850d856a08a603382830d6104e63818059014201744f2826713aa1214134806306260f1c1f0824313a20f5c1f589dd0c1e199c306860b13c61e6c28686c700de256403e80670d620a0c15a811d00c208a44ab81388a1b1c0c02c80a100ba279413389d5090a09a40318313078e0f8412189d113c61e6c2d683eb085a27744df89bb0cce182c27384d709da1ac414183e713ce146c101850d02760ad43a6874b0df61f0428989670c9a106c4b7884a8a371834305851a8737199c30683af07620e6c36182290e5e276a133c05d00c6016438189dd04ce18dc2f5431393ca0c1c18989e28c6f279413480a1137e26ec30786670c1a14dc27384f509ee131c36385bb075e25044ad83d707962fbc1d2847f13ce278c0368bcd17d917ae4e989e513ba1a7c00486670c161ac435786b7073e1f5a2ddc6670c1a1b1c285806f0ae7) ((.seq (ReplayFast.packedGroup 6 0x274c4e5802f065a029406f80e304a6034409e8248817f278429d824d013e281c4ee80150db2010443d875305ca123401486f713b208b452f86f913ce1bec37886fd003a277c1318a73004201bc351869f000626f44df89bb0c1e199c30685b50bf228bc06c8513034202fc04586650eea184c30a860313a6272c29e80f7005e0cb408d8a2109361e444f489f5152e1c6c4fb86e913b627e454a81cf13f62a2c52589ff150a280c53f8a0914f2283c50a8a1b144628a45188a351476290c5268a5514c229a453a8a7b15022a1c5478a99153e2a9455580c91472069c55c8a9d15662ad45568ab1154e2a8454d8a9115122a0c53e8a7714d629b45318a6714b209e41c9823714a610040fd83fa819328bc4ff8a031412183400e89df039e292c5378a6514b62944523806f147e28dc5198a2b144a287450b8a111426282c5068a05019228042af84ed13f903662fc85b510f614ec4ef87250a5a1c74390866513b627a40c681cf076e065423182490eaa249422989e30eb210ea05fc0150bf228bc2da89e10a76093404f8a0713ba1b64020887b0ea60b9424680290dee27641168a5f0df2279c37d86f10dfa00744ef826314e6008403786a30d3e26fc4dd860d0a26022c0d086650c2618542df85bd13a6272c07b802f065a288424d879113ea2a5c4fb86e913f22a544fd8a8b13fe2a145018a7f141229e45078a151436288c5148a31146a28ec521811b13d21c6c4ed81cf1496293452a8a6114d229d453d8a81150e02fc51c81a715722a745598aad154e2a8454d8a93151a1dc43b381e70622278a05fca6f14ca296c3068001003a277c0e78a4b14a2291c50d8a23145228c451a802100de270400189b90d4226f430786670c1628f451f8a45149228dc5278a411466295c52e81c7038a28ac5168a6314a628945138a7103f607e450f810314ce286411b82e3047208f416e801101b20d3c05f83bb048a0bdc17a411b865a00bc07b809f032a118c26681bb037e108c03e811b17d106864df89bb0a2617e42da809f0a761b6400089df00de06843198bcd0bde13744f489d1076e0a8423183a70876111403e848f0753019c28543a786aa0cfc57e424d93c214ec4ee80150db2010443d875300521bec37882e5004209341d385b50bf201621d3c87b0a761bdc4ec822d0df61bc401f85fb00b10d9e0c489c500fe1cfc30a80e3139600bc1968b8e807f271437c89e700be16e42a189e313a227c405b80cd06f2309c1b389e9068600fa126c2e5049a0e962da85b9138a0c244f1424d93c214ec4ee80150db2010443d875300521bec37885fb00b1010617289dd13c200a437b89d9045a1be44f386fb0de21bf400a86d9003a277c131802100de1a8400484bd095612cc25c800d0d2e003c336874913c6276c4f881cf008209341d2830306120c2c4e285f90ac2201458383bd0bbe1f9a1d2c9df039e278c13189bf1376079c1c283a508be27a45e68be0874b278c1b0836901e60cf44e889e90c862f82126c9e3045a277c13180ff08f209340f38311870a0d82126c9e308f203fc04f822d091a277c34f86a1001226fc4dd830306120c2c4e285f91006157c2b088050f9a14f41de85df13a61f9c060828b02f62f34211842b036e19941b281910aea251c2d1404193c6276411689e713ba1a7c333860b13aa027c07f8479027e1abc033807d037607c420481ad03ce272c0bd81830612002c4e98545138900a64f089dd002a1b6400e89df05ca098c010806f0cce182c35886b31712019c3e587cf13a614e44f3802900821d4426f84b9001a1a5c007866d13b6073c14f806113c609340f3830906160c444ea809f01fe11e40bd807d037606b2188c9c500ce277c03786a1001217e42b086a9077a177c12487e704a2210403e809f0cb5093603389df00de07c412c807d049213dc263809f076e275432c865b13d21c4412640418c16277436c86671712274c359887b0aca2752014c9e113be0ebc3fd875109be003c33689e313b60c0c23881cf053e0f4c1f48248802b00744ef82e504c62784010806f13ba27940b283af002a01044f1830304660c44014866d13b6073c0f383e307961b6c2744029803a277c037802105ca27940b283af002a010413189e3060627844ee86db00510c464f089dd0d2e1b5c0144041802a27844ee86db008102d6307860d0f3e127c34640798c1e1834262401593c214e417289e502ca27744f086f913ce00744ef83af04c600541eb82690606278c18789c50df61bc435a89e513ba00f423a83cd00c718e41cc84ce807b16dc4f089bf137601e200ac9dd13c21bdc4ec86fb0de21be437e86b5002a00744ef89e5075e05941728263004201bc4df89bb007a0c0c18789e3138a16dc29c806300f3275443f8b030bee2f74400865a80c7271424789e713ca277404f847500fa019c2f586390be20f342af842d0a8a018a01ec9e10a72008400e89df05ca098c4f2816513ba278437c89e7075e09a41f186f713b208b435a807903ce0fb40e7832913b610b437d86f10dfa005403780b5091e0c442db809f08ea01f403385eb0c7217c45f4803d0c9d0c464f089bf137627542da887f160617dc5ee83108653276c33686f913ce183c30689e313e211c41b0836901e627443d5893a816b276c4f086f913ce279413483ed07b61bdc4ec822d0df6) (ReplayFast.packedGroup 6 0xc0c4f18ba9018202cc14781cf056e0b64124418b81422774333860b07ae0fac31b416581422774333860b0d5e1acc033828302ca01f20b3c01d13be0ebc4ee8015013e00cc12f80a10cce182c0b387cf0ffe0e8c18783d307ae0fac2868bf082cf00744ef801504be02844ee86670c161abc359806705062fc40b2c2c505690586307860d13b6127c3d287390d0905764e8828f0165055e05989d08297183c30682b5057a11bc1478293027304e44f4414987460c3c40140b38166276a087c9dd0f9a199c30586e109921aba064c5b913c616d44e283a5061a15344eb409f8462101c36e89d681070a4c020406988ce2efa032c9df0d4200241de85db107e1f9a020c60f0c1a276c09d87a70f321e944f189d10eba11dc0798364806727740b2815713a627943e686670c16132437086ae805327544df89bb0cb619843098532802f0ef43f34015803a277c4ee86a1001226fc4dd86670c16278400a86d9002e05940ae816702c2055c4ea89c513a614ec43d8be30b6a2e2432d83bd0de21bec2ed8bcd0fcd005e00a801d13be0b9413189e100de277401486f913ce010403289d5002e01a401980ff01e2278c5be89d102361e6c3cf87a313d2276c1db8463053a073c21d8453049100ce034801700ca275404f804113ba278401486f913ce005436c8001003a277c1728263004201bc4df80830ece21d40198743021e2df408d80c9037601f42ff848f00ce142c29284dd126e1784402411b832a06444f4879b13a1043e00e89df00de0084172826313c2277400a86d900521bc437d86f913ce01040328017010621d4019806913aa027c37e89bf1376199c30589f108f204fc357806700fa06ec06481ad0812090c0ca819702f6060c4e589d113d2274c2a2879b0e4214742b58512810701a403289d5013e0b944ee89e100521bdc4ec822d0df2279c37e80150db200744ef8263004201bc333860b13c627c423c813f0d5e019c03e81bb06e603240d68361032a05ec3ba830313d2274c42e85f3100501a603289d5013e0b944ee89e100521bdc4ec822d0df2279c37e80150db200744ef8263004201bc333860b138a03ec03489e313e211e4184813f06c21abc1b9857280d301944ea89c501f6027c02082e513ba278401486f713b208b437c89e70dfa005436c801d13be098c010806f0cce182c43a8033010627c423c8309027e1abc033807d0376035c12883730192090c066836b032a274409e87a313d201a406cc723017f073c1244083803a277c037802105ca098c4f089dd002a1b6401486f10df61be44f3804100ca005c4ea89c501f621d4019809f0dee276411686670c16020c06481bb037a070c0fb8257089a01f403386af0f9a274c05f89d1016e033455180d1061e043c0a58149077a17a440240bf93be02444f483b70542118c1248847039e01a2048c71b0f36276c60a81cf0eca1da40f3408390ea03ec4ec822d13ce1a8c34f89bf137606540cb819113d2274438d87210f36276c2898c150f82073c3b28769065e079c3c881f3006f15ac55180bd0b4d00ce4f085390ea5005e02089e113ba005436c82e5097600cc4e280bf002e0c243a9887513c500ce02f806513aa027c4ee89e100521be44f386fd002a1b6400e89df05ca098c010806f0cce182c2db854113c627444f88479032206bc09f81bb0ae61aba00bc05f00ca275404f82e513ba278401486f713b208b437c89e70de200744ef8263004201bc048869f0d42271405f830905fa0c044f18b5f16b216cc2d68b65139627445ae802f02fe064405b8b57036a06e40dd81bd00b62e1c03e80d1006e00cc4ed8067002e029438e808315d102fe02f806513aa0b944ee89e100521bdc4ec822d0df2279c00a801d13be098c010806f017e06444e885ad13c627c423c83610706271a05fc05f13aa027c4ee86f913ce1b64333860b017e274c3e686af00ce01f40dd80c9836a062c0d740bf938a017c4ea809f13ba1be44f386670c1605ec0da81bb037a01f40658067014a1abc4e585b305d9019602082e513ba278401486f713b208b400a86d9004214ec43d8753017e01941d2803e80cb093405f89c501f6027c4f0853b13ba005436c804110f61d4c01486f913ce00744ef82e504c6008403789c1000626e44de8667019203644ed871b0e3e27a41db84630236274c0bd81b70376095c226807d0492092c21f806503ae24aa08dc01d13be278429d89dd002a1b64020887b0ea603644ed871b13d20edc01486f1137e26ec37d871d0a2601bc01082e5049a02fc4e280c90bf6027c13186670c161f3430f86af0cca019c31985ef00fa27440a780b70289036600e89df00de00844f082e5002a00a4020853b13ba1b6443d8753049a02fc06485fb013e1bec37886f70df2098c333860b039e0a7c06c89d30f9a1abc033807d04a209241d783bd17c503664ef829f039e271407d809f13ce098c037817b01b227a41db84630492095c0db40d993ce05ec4e280fb0a762764351869f137e26ec3908bcd0a26199430a89cb005e0cb4052879101be038c4a88c07128a1ecc4f140c9849a02fc4e280fb13c214ec4ee80150db2010443d875300521bdc4ec86f913ce1bec378801d13be0b94131802100de26fc4dd8195032e068c4f487230e361c844ed8513039e03242fd8664819327144ef86130c2a))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x9a41f183ed04a20ca200bc01513ba005c0f886e1047900d601a891e847b277411e89e70f96199c30584f70d5d08f623d85fb13a907c64ee8015006600744ef825f004201bc0f889e70dc227743e5809f047205920f8c9dd0dc207c2114c5b90b5a089612189d08337277c4f483b7052202fc4ed80b30f42066c4e841f1802e277400a809f006600744ef825f0142199c30585ff0bf613dc2fa89c513aa1abc35889d301f605ec14181ad02160e0c1608291010627a20ebc9bf13761bd43828bcc834f276c307860d00ca210409d419b833610ea06bc60d0c16124c3b886970cf5005e00a801d13be27743508009137e26ec333860b0dc2005c06b815d13c616dc43c876702ce279c3e586af0d66200c40784c709e21bd41d78937090a1f9c5e589d482cf278c3b388790b6e123c370847b08c211cc4ea8be113d2200c40285370c7e190c03286530f96030422187c50afe15a20aec9dd0dc2199c305848908ee11ac24589d513ce27a429b85b50f962b8c32c86b30c8e1bd42a940d782ce005c4ee86e1021e274c00a809f006600744ef825f004227140d389e310f2035c1e08769100620143e589e7051a11ec23089d513d214dc2dc8bed0fb6190c325806513a21efc07780b70cde14545ed40d7938a069c4f18167002e2774370810f13a6005404f8033003a277c12f80a10042199c30581d713ce1f2c35786b300ce0a0c5f880d7058a09b40ae82bc83af271412f828d08f611844ea89e90a6e2fb431f86430c96274407780b704da2f6c1bc8083851e020a0d3c01713ba1b8408789d3006600744ef801504be00844df89bb0cce182c244847708d6122c4ea89e713d214dc3e586af0d66019c26386f517e22f2c06b846c82cf005c4ee86e1002a027c019801d13be097c01089350a72068411c897513ce11ec230847713aa27a44f18bed0c86274406081a702ce123c4918ba8834f14e44b68965045220120b3c9c504da07cc1bc825113b61c6c020401793ba1b840878015013e00cc000801d13be097c050802100de1a8400489bf0cce182c0b381a700aa123c00b81650f961f3c4f38245058a0b641c6807d00ce1ac4141810b0a6e142c0f881d70ece21dc40283bd0bc21f9c05f84dd0a4a01020ebc5b505b2274c000848d13be1a7c4df89e303ae1dd412b855f0ac214f42ee80c109ba130c28884990e162eec33489db017e0edc1de89e910be20120ebc9e313ce277c11e81d70cf107c6247800113be01bc4df860d0c161dc433d89310d22137426185110e15075e4f1838d05a610a44f389df0c1e183411e825101fe276c24f875d06d210443d581890d0a194c331829303771a6c296873c802f069c247816713ba1b8400a801d13be1a8400489351246005c2db876712d621d40078ba916fa20140eb80c0802f2774370823913ce00540d389230a7224d42478167021e274c019801d13be097c010806f13c607c43ba81bb13aa005c2da80c10ac106ee4ee86e10472279c05086670c16250c07f817b035a06ec211807d00ce1abc20586b083e3278c49186e1034214e449a848f00aa274c04f848d13be097c050806f0d3e098c4ea887b03e216d432c89d1018203cc2b3853d0afa0b8c4ed828f04a2073c1a1803b044a085a171c9e30a7200044df866d0eba12fc1b0849d06e613741d4807c83e3275443d86e1034214e449a848f013e00044ef825f014201bc3508009137e183c306854117c2190c49f864113d213741db82910a161f9c033880900fa1aac22281f1058a21ac21d8251096612844b482a18d0e276a131c25f0142250c0fb423993ba199c30587cb0df21aca0fbc9e301fe05ec0d681f70706094411c8360834f059c4ee86e1021e274c00a809f006600744ef825f0142008403786670c1627140d381650f961f3c4f38245058a0b645f880670d620a0c0858537049a032412b89e30ed221dc1d18805077a02fc4ed866f0f7a1efc3c480651826196a05fc28f017d095e184830d0745093616982cb138a1834305824d04da274405982510d321244129c7650cf509465f389d6849b0e3416589c50c1e182c4f180fd047a032c1b080a5063e0c8c3af42458c1e183430582b5056e20b4141828f052627644ed86690d021284344423d93ae278c169838d03ce0d840e782398eba276a0dcc2b70b960a3c0b089e8834f27140b389dd0dc200cc00a80a1003a277c03786a1001224d429c81a113ae069c4e880ef016e06e4184831513c621d440283bd0fce08a44a181910486070c0a2422993c627540648c1700ca2fb20dcc9d7138a277400a809f006600744ef825f01420084333860b019a035c16581f306f22fc40f38067039e1abc35887cb05061d144f382c100820a444f441a7802a277437081a113ae24d44e28167013e00744ef825f00421a8400481a712d621d400780b30b5a0a3c0e781b903ce1da440287bf03af0ef43cd87e6837300744ef801504be02844ee86670c1607c41698bf104520b020d3c01513ba1b840d089d70a7224d44e28167013e00cc0508021003a1a7c35089e301fa0c243bd801712862644141874d0df227c409f8802802f277c350800913aa150c43d865b100a190c00b41a18c1a182c4a684910d2e19da0b3c9dd0dc2005404f8033003a277c12f80a1004201bc1d7896d126e059c4e28055091e05943e7818b07a6) (ReplayFast.packedGroup 6 0x43c4e989e300c214e44df89bb10f617ec17184b9001a1a4c33684ff0a0227644ed84c7063e0cf41b48383070a24cc1628be117ba19644ef852312f61bc428942e393c2278c3a987510d3627c437d825f06c20e0c49980590b6a00fa12fc05f01fe016212cc9e113ba1b6c010823913ce043c4e989e300c214e4333860b00de0e640c583d307da0964029836113e20c7c35989d90ff61a4c606425993c2277436d806f0042043c4e9823913ce0e644f1818b07a60fb41f1842d00c214e412c89e910ba0a34162875104be27c44ea80ff06c10b1634b866d01b10a3657d89de84bf279c4f089e3137e26ec3a987510e221c8437e89f10df62f3428983610822186402f80ff0cb909664f089dd0db601bc010810f13a608e44f3839913c6062c1e983e104b2005a0c5c3070315096600a80210bf6278443d810f13a6277436d823913ce0e6403789e300c214e4000848d137e199c30583d307c20f6c1f68933047a009c35884df0ea21b9c26584c70972196c02c84c10bb214b438689ec847b278c4f88329067a0da2010c01513c214e44ee86db13c627940ff8021046705640af816313a627544e2848f173d07fe4f0853913ba1b6c4df89bb0cce182c240847108ca120c4ea89e713d21b9437c800d0d62137c26381658e221c845e685530cb900864f089dd0db6279403789e303e2018429c83c907c60fb4010805100ae0d841b189f107b2019c4f48857184a137c3a889db0d2e094438a89de80cf278c307860d04560cfc1a089db13a219b449d402193ba278436d89e303e2279403783c90042014c033406f95ee0ebc4ef406793ba278436d89e303e201844df89bb0cce182c1f083ed06c20d8c4f883d917121ac419389d3098e019c4ea8017035a27a4207817d10ae20cc26f881110261c84289406793ba199c4f086db0c16278c4f886b1098e0f6419380610a7226fc4dd801d10e61b9403e8343068a137c25584b3001a27a44e887110e421e2c32185a30a26154c18f86091065008600a89dd13c21b6c4f181f113ca018429c89bf1376199c306802115ee0f241f083ed00de0074033807d13d21b1c38a886509be1d4c4f886fb0de212e40068361179a2e7c07f865b09ca17aa03ec9dd0db6278c0f8806104560cf402f80fd01fe03e41b489c5139627c42fb8b7f07b101be4ee89e10db6278c0f8806113aa005c07f89e906c21c544f883d910ae137a033c9dd13c21b6c4f181f113ca0f241f683e300c214e4306860b003a01f412886bb09221a5c5cf86770dca1d4c3ab89d313ce219437b83990a91008600a89dd13c21b6c4f181f113ca018429c89df075e0f241f183ed004201d403389e900fa01ba06cc25113b501f64ee89e10db6278c0f880610a721a7c350860d0c16007412884910d2e2e9c33d85f70ef9019e00a802100ea27744f086db13c607c44f289df075e0f241f683e307c2018429c8017003a08ac12880fd09222e9c2fb89c4804327744f086db13c607c44f289df075e0f241f683e907c6018429c802113d2019c037c9d501fe0d844f883d910ae30943a889db0d2e0942033c9df13ba278436d89e303e2018429c860d0c160074432825109221a5c33b80d90ea500864ee89e10db6278c0f889e513be0ebc1e483ed07d20f8c1f080610042005a030c60d0c160184119803383fe275a010c9df13ba278436d89e303e214e4306860b003a094414e84910d2e09240e78676803b278c0f889e513c227744ed83290cda1b941ec401795de275200ac01d13be01bc0108015002e27941d7816500ce00cc23f8467090e121423989e900fa279a0a7c7bd0f7e1e0c3c2879b13b2272c5c589d0823b03d406540a18f32276a03ec9d50b72277c12f89dd0c1e199c30586df09a213f427c89d70cb61964118864703ae154c356881110561bbc396884513b61f1405f81cf062609640f3403393ba007400a8033002e27940b280670db6277c09c83af04be0284037860f0cce183430586df09a213f427c84fb13ae08c415b82d108aa0fac16c8bef079a02fc187805d13b602cc4e286ad0cde27445d58243018224bc2eb8bed033604ec343869b093a1cf2033c015002e279400e89df00de008412f8033075e059409c811d08e6279c24289d508ce27a44ee86670c16019c35b81d709de1aba033c01713ca0054246801d13be01bc010825f00660ebc0b28139023a12144ea85370b7211cc4f3846713d2121c05089dd0d3e199c3058b8909d21ac403384f709ea13bc03e86590c7e190c325814f07ae189c4e880c1028a0f2c29e80b7062615a44e2411d8142277411e828d05060b0408e822f0dee276209cc29302710a364f289dd0cce182c27486b1079a019c1eb807c84c70a0c3a28139058108f64f289dd058a0fac03e83cd00ce18e209cc60f0c1a0a44147813882cb005c019801d13be005412f80a1004227740b2806993ca278c23f82350c1e183436f86db13ae0c0c5f783e307d60fb412882b700d206e44ed829313d2274409d87a701e60d8a0d0c9e508fe08d436f86db13ae09141818bb482cb005400b89e513c611fc00e89df075e00cc12f80a1004201bc4ee86670c1605940f88bef03420f5c4f3807d0df2019c35841f193ca0c4c0c5c303074505964f2847f046a27740b2818b00ba0f320d0c9e3046a279412f89dd034225c44eb83d90606))) ((.seq (ReplayFast.packedGroup 6 0x1b6c00e823913ce043c4e989e300c227c40fb89d501fe06540bd836103f70e0c0d841f793ba278437b89d913c627c437e89e9002a1b6c00e823913ce043c4e9802100c214e44e08003137226f4307887b0bf6074c0fb81cd01fe0654176836110120e0c2158457070e0ee40db8411082a013404b809b07420fcc1fa83f1041a021460d820104ea0ce40fe8271053a10ea0fbc9e313e21bf44f383bf047a10ac20841d382f606240c286590b62272a00ec02113c214e44ee86db13c6279403781ff003a27a40ad83d910ae137c3a887150d2e277c13089d682b7277436d89e303e2279403089f10df21bec37889e700c60f3c1f6836100be03f407f89c513aa17dc583406393ca018c4ee407d93ca278c2f685f713a627141cc80fd17fa0f3a00ec9e313ca07fc4f089dd0db601bc0f880610a72011427483cf07c20fb409a8057002e01f400e404593ba1b6c4f181f113ca018437c823d13ce0fb403183ce804300544f0853913ba1b6c00089bf1376008408789d3008a05540a9815b138a275424785b510f613fc2808be117ba196426380750bb2148c28984dd0de225ea022c9e113ba1b6c010823913ce278c0308539008a06a622f887d08f227a44ea85fb01ae1bec378803f01922c1a06bc9d513c214e44ee86db0cce182c35884df0ea2131c115403f93aa278437d86f1160e00342da893d0ea62714015803e808b0054010810f13a627844ee86db047214e44f18001137e01140d4885d01ae095c0c589c5091e17fc3ba84ff0a02201440180750fb21f6c18640d793c6278436d853913ce2174025828d00ae01440268061137226f44df89bb01ae275404b809b02f60d841c1842b070e0e140d982c5032a063c3a98751181a1c4438d87210dfa1bec4ec89db0a260834208841503f607e41cb8819010a0ffc1fd404b809627820d4c9e1002a277436d80210472279c08789d30a72278c34f848d13d206a412b818b138a123c2ff877509fe140418884cb00ea0b8c29e80b113aa16bc0bd81950ac206c42ee8551039707040e18145023e0ee43e78806835327a4022805713c2277436d80210472279c08789d313c6018409a8383035227540bd8195036506a64f0801513ba1b6c010810f13a608e44f389e300c2011402b89e9026a0fb40e5838506f20e2402380510a72270400189b9137a26fc4dd86670c1621ec2fd81a9004e1ac426f87510dce131c25984b90d2e19b4162878b0a02079c0f289db13be135c0e981c7067a0a8c38685130022086402c808b011e07e404b809b010906a62fd89e110f6278c36d806100ae27a409a8385070e115c2158051009a279c29c89c1000626e44de860f0dfa27c437b89d9041a073404b81a50352026c1768415082220241f983f507e20e841dc80851836080419c81fd08760a8c10787530d2e079c4eb41cd93c21bc437d85fb10f627a429c86db0d4200240e684ff0a021aac4018809019e0ee42f087e717c22f7426b819f0bde19420e6c9e1097212dc02c8752839701bc1cc83d2826b0b944f1404593c2277436d80210472279c08789d313c6018429c8259060207dc029804510ba004c4ea817b035a0e0c1b0804b93e20c7c3a884b30f15004e4f0804510ba014c0168301002a277436d823913ce043c4e989e300c214e400089bf0cce182c2fd82f709fe14041c1842b070e0dd41bf84cb098e01d4033817b036e064c0c780130d66137c3e787150e42049409a84dc8027279c0bd804b13ba270400189b9137a182c37e89f10dee303c20a841113b20e84106820b04f6004c042808f039a004400f81ca80cf278442e806709be1d44115c711001a0162033c85d0de21aac58380cf100501160298045005a0c044f089dd0db608e44f3810f13a6278c4f4822b13aa005c0bd81950706019c5d1422b93d20c044f0801513ba1b6c11c89e7021e274c4f180610a7221ec2fd84ff0a020b5c01384df0ea2003433689db067a08ac1518383071224cc10b8bdd0cb2073c4bd89de85af131c2fd887b13d2278c36d80610a721a8400489bf137627c437886ab06c2200c4048383019e0ee42f087e712660b5a180c015021e278429c89dd0db6278c34f8001091a26fc12b89c5091e17fc3ba84ff0a0201d4188853d0b5e15842ee8301062b2174146880510061af4186c6ab09ba149426f430193c600544ee89e10db6095c4e2810f13a6123c2ff87750a72140418880b109fe132c11c89e700c2199c30589e905c6275400b80ff02f607041c18301023e0c343e786b2862327142b1855f0bba1504060430d93c6183c30689f10e820d94184c33d06820c1e09d89da860327a43508009100a200c1dc85e10d56252c3f342e393d227143ba89e10d42002443d80c9100a200c2b085df07721aac3f386b909bd07de4f089dd0db6008411c89e7021e274c4f180610a720b8c4f4885d051a035c4ea80ff02f607dc0d6869707061d444f8836081af278436d828d10ba278c0308539137e26ec2fd82f706f20e1416287530ea21c4438d87210df62f344ed851304a2035c01f89510cc90bde2fd89e110ba278c36d80610a720bdc006869313b20c7c1b080ff05fb03cc5f0864313a10bde4f089e30ea61d4438889f10df6097c1b042e393c627744f086db00c20b8c4ea801701fe0e0c172c06706c50b8e4f0801513ba1b6c010823913ce) (ReplayFast.packedGroup 6 0x69412b80c90616072e4e2848f035302c42af41a593c60d841b480d70e1a097a01fc9e913ce278c11a89f10e8a035c01f89d5014603fc5548932807f278c4f4874501ae1bc437b86fb0e9a27c414189e70db600d429c8235137e26ec333860d0bf6074c01f8061034a10ac040841113be1f3c1cc86c109ae200c28980cf17b906964f1836906ca03240798be1026317bc4e840d78c1e18341844081852200044ec89e71382000c4dc89bd08560e1c1c6836f0822105416083a107ea011c04c809d183e306c03980c30da9018611a80a301fe24cc168838308460b041b28433082900fe29c874d0bf6074c37887450df6278c4f889e90db600d44df89bb0cce1834159825b055a09944ef86c30d82135c1dc8513007e2f7425b805f01920b5c27f403f93d2278c11a860f0c1a03fc0ca8933124a0e0c4ed8365133204ea013c01513ba1b6c11c89e7021e274c01a89e3002608d4351869f0c1e199c305828d04b6009c35986b10f9e132c2638043007e275405180ff02f606b409f82d100c100fe4f189e7008600d4146825b10ba274c29c8235000212344df85fb03a600fc033807b06c2095c0c580c9061627145f08805091e2eb431f86470fb227b203dc05f05f9019e4f189e7008608d4351869f0c1e182c215838d08220ac4030c2a904fe21ac4ec84b3092e1e4c341403f806a14e44f182350d3e000424689bf132e262407f803f06c20d9412b80c9061626644e2848f175a157c2b0807509ba14f406085230932261c2d185750cc9010e190831f1396276424b878a807f028c12d89d307060e341bf838b036e04940c881330262274405f8160804f1b6c01a828d04b6278c11a8283004e275405180ff02f606b4168838301060b0201ac9d70d2e0072013c53910ba17ec0e986db051a278c14189f10df61d14378874b003a009c12b818b061600ce4e28803091e1aac27f402784b6278c11a860d0c16008458384b700be12a42da80cf06c201e44e2867b070a00ac128402193c608d405180ff06c20e0c1c681b705820644147816113a10076306860b0065004e4f1801513ba278436d853900c20084009823313ca043c11c8601003a274c4f3845f10fa11e40aa89e913aa271406b85b50df61bc4583401d802a278429c89dd0db6043c11c8601078a274c4f3815502a627144ea848f0b6a21ec03d84ff098e019c10781cd09bd004e4f189dd13c21b6c0308539003a08e44f381a913c200544ee86db003a08e44f3810f13a6008429c89e30d3e123400983c304ae271424785ff0eea13fc2808311099601d429e80b10b5e15842ee8551004e27a417189d502f606540e581b0804f278400089bf0629004e4f0801513ba1b6c00e823913ce043c4e9802113c6018429c8003137226f44df89bb0cce182c0fb885d051a012c00980270d661ac426f875103b61f3c26584c70e2a1c443918721096612e400685130f16022c01a89d501fe05ec1b0838308560dfc1c581b3035a104409281930266026c13e813102060214123823b046d00d64df89bb0a26278442e89d30a721b6c34f8001091a17ec5e682f703a61404332837f00ea185408f84dd139614f42ee80a50ace2712009c9dd13c600544f086db0a72007411c89e703ee2174025828d021e274c01080611382000c4dc86a1137a183c37e86f713b2004c4ea80ff02f60d841c1842b070e0e440d981ad082210540c9818f009a026c1df83a1072e083418d827b010a0b84100827505ba07f413783bb0676074417a80c3183d004e4ee89e10dee276437886fb0dfa278c00a86db0a72007411c89e703ee2174025810f13a6008403089c1000626e44de89bf1376199c30585fb179a0bdc01f81d308560e1c1c0837905da104420a86af077e0e841cb84cb1006202406787d90fba1f6c3328013009a014404b81a501360834115831b04f61c843a984ab0d2e14d44eb8075028a051c0808085183e0b8406182dc8027278c00a89dd13c21b6c29c80610042007408789d30472279c0fb885d051a17ec01f82f707060e2437e804b03a610ac20a82ed08220efc40481fb00120e5c5b986eb16de26fc37d89bb0de22f3440180cf0cca1f6c3ee87d90d3e0e845ac86670c161abc26580ff07160e141b88379070e123437b89d915e62b3456b8013036e06440c989d10456143c39084990ea614d434b866d00ea275c4ed81db03d2071c5608ac3158e2b3c5698ad915ba02045918b29165e2cd459d8b41168e08f401a804300b6081410d404380860844106403593b6270400189b9137a199c123821704f200d411b423d8d461a8419b834506762d9c4258b5f16d60fe45b18b4d16b62d545a7422b93a6000424689bf1376144c4a881ff891e27b45d641fb93c224cc21a84391086011c3a986970cda275c4ed81db042d07de4f089dd0db6007411c89e7021e274c4f1806113d207dc4ea80ff032a05ec0fd813483ef277400a866713c21b6c30581f70d62131c00e86b30f9e009c4f4823913ce043c4e9802113c6018429c89b9137a21ec2fd84df0ea2012c0e984b309720034336878b0a02276c19e82a306d20e0c21584570822106413e828907ea07fc1078195126610ec04b83b7010a09d4138420f8a4a01d42fd887b0a7200044df805917c21c342ec84dc83ff27a403782610876277c0ca870d00b107de4f489e113ba))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x2ec0498c1a834f028c0ca8c208043005408789d313ba1b844f18013046a1a7c000848d137e26ec30780210c0205640aa8153020e27144ea8055091e16d429b885f007e13fc32d85010996131c31f85230c862f3403a84dd018201b43ec85670ac2279c404853d0a8e0c2c0e987cf0d560484100837f06c1008600a810f13a62774370802713c6004c11a86a30d3e183c333860b00421acc35887cb0f9e132c26389e70402069c4ea80a301fe05ec09f81ad04fe07041c189d9023e0d8403d813504ae0c2c3c989c5091e17fc2d781a8834f278c4f3820113a61b8411a869f000212344df85370bf6217c01f81d303f60d841b28257031603244e28055091e2eb43ba8075100a157c2b087d90fb614f42a380c113be137408f86430f52096c04484990a4a09540d380d7109507ee42f85fb0a6e278c4f382010dc21a8c34f8001137e26ec30786670c1610ac20c841104fe276409a87930b62125c34084b90a0201d40fd865b0c7e148c5e684dd102e1ca437741fb8d46278c4f382010d3e10ac208827f0c1e182c4ec81350f2616c41c1803f10be17ec29b80a3036e07ec0cb86648403183c305831f064607f609a89d883f70e3421589e70dc2278c11a86a30d3e183c305841104fe276403d81350f2618540fb825b048907de4df89bb0cce18344ef815b0fb2144c39486c2826b19f4259868280f7275c348801c8043005408789d313ba1b8401389e3002608d44df89bb00421f2c42986f50e0a01ec4ea80a301fe019c16882d305b20e340d78017035a090c0cb819302f605dc0be89d1139614fc0fb8135094e14bc28988130ad620d42d183270f520d920fbc9d110a6278c00086a1137e26ec4e185e90bfe271412b836106c60c9c3d488351026144c24c80830b4104d64e887050dea214c3e586e113c608d400086a1137e26ec4e1804506c20d8c19387a9106a204c28984990b42056c09a81db13ae015424889c50a0202f426a855483b7056c0e888490fb2069a0e8c15b0e6e14944ed8501039e0736016849103cd069e307860d0fba20dc29a8075017e0c1a0adc6670c1a277c26b86c6826b214c3e580010d42270c12d825d00aa20244e287db010702f42aa407b8dfe276442986e113c608d429b85fb007e075c022807b06c20c944e586270b62199203dc7050dea214c11a89bf13760e341bc806700a2028c2368bca80cf0a0c333860d00ce0f9a010c9dd00260a0c08789d30dc2009c4f182350cce18344f3802113aa028c07f817b035a0b4415a80678572093c4ef87d904061b0a010c9e713ba004c14180150dc2009c4f18235137e26ec307860b0a6e17ec42f8021007e01141b183610eba0c8418f832313b6272c4ec833d068a16c438086f3092e2f3433f8be10cca12e434880a30c2a14044eb851300ea149426b884913be1f74041825b017e0b6415c40458dc2095c0c589c5091e1dd427f86ab100500fe42f80ff00f5008642f80150bf614dc4f389dd00260a0c370802713c608d44df89bb0c1e182c1c6802106420c7c19189cb13b216c438086f3092e2f3433f8be10cca12e434880a30c2a14044eb82b50a26096c26b89de80430e3421580150a6e043c4e989e70bf6217c0e989dd00260a0c370802713c608d4333860b08221f3c1cc86af1006202426380cf0fb21f6c4ef803f04b60afc14781a7061600845f0403f800226fc4eb801d09221a44280870b00ea144426e402793c6004c11a801513ba26fc4dd86670c161b6c29c8035004e08cc4f2810f047218044e989e702aa054c08389c513aa123c2da887b03a613fc2808be10cb22f7426584c7041e1764291862f0a261bc435980430eb61f3c259878b04fe104420f842b0242151c1888567061603040ed864313d1009e4ee86db006a14e44f18013046a199c305802713ca07c4037826507920f841ed83ed007e27a4022813507b22e24029805701fa03fc07c89d3002e27144e588730bee189c2d5403f93ba1b6c01a8013004e2794132806f13c607c41e483ed07c214e411a86a1001226fc4dd86670c16056c1ec86b317121ac442b89d3098e00fc03389d5014603fc0d78017035a090c1b08363032e064c0bb817d13a20c9c4e588330f5214fc40888130a261c8424c88490b4214d42ee84d70fd1019e42b853913c626fc4dd806706c20c9c0d283251396189c419881110262f342898c0b01121c84272875b095614d20d2c60f0c162764349868280cf14e407e80f901e627144e589d10bee190c605403f8a72278c417804306c2017c07e80ff138a27542fb8658804f00544ee86db13c6004c11a860f0cce1834305810f0472274c4f3802713d200fc35986b100861f3c03389d5014603fc499813f05a20e0c15782a906ca21ac19e8341096612841504067898e132c4f189e713a600fc02189e90db600d429c8235091a21ec2fd81d3039a019c0e889df034a095c0c580c906162714402848f175a1ae42af875b016212cc08f878b083e2e4a0e8c5fb10f6131c26589e90db600d44f18235091a1a8400483b703a2076c12b818b01920c2c4e28be1100a123c5d685db0d7a1f9a0edc9e3091a0d841b4805f01fa035c4e2820f091e2eb20e8c9e9076e21ec4f182350d4200244c4899f01fe265c1b087e706161aa20e6c53913a6279c0e9803513c608d412d82af13be104420f842b023e) ((.seq (ReplayFast.packedGroup 6 0x2774009828311d200844f48917021e274c45c86e111ce009c478891913c608d4480889f11be183c469866711ba1834467860b119a00244df89c3118e018447089df03aa243c20a84230852084415a82b9040623243318265052a23bc06b86c10d8602b448588d911f60da403a84d90fda1fcc1dc80fd01f203cc0f1889b1176241435788f5120e22a44e288b1139622cc46884cb09c6157c30a8897043615d405885c5114a22bc45088b7111d07564ee80130506002c03089df11c2231c46080cf11ee00542fd8537117a279c474802113d2245c08789d30dc2009c478891913c608d44808009137e26ec4e183f7122207544648663015a03f407c80f31152271445889cb1166123c5bb86150a02136c45d85c50e12135c44d88b70fe60ee435c85130abe086c48388ef01ae1bcc2ba80b1114a23ec46b88af1142076427f8411099607ee20f811e83b323d44f38915021e274c45c89dd0dc2239c44f88df0c1e234c33388dd0c1a233c30588cd0f9e0e6448286af1216132c44b888d1122236c468866b0cf5075611a80ff12660d9416881c588660ae2030c0150bf614dc4f3802113d2043c4e989dd0dc2009c4f18013046a096c14883b70476018421482d90cc6104420a87cf07320e841cb83f307e202b407e89c5091e140403a80c30d761af406b880706160da2061c9c1000626f43338249049607545e98236815b278c34f848d06ae0d94613825706160cf41a089d1138a276c24f848f0abe168c2ba853c8017043c4e989dd0dc2278c1bc800b0b6a24f4373802b1389002e21589e713ba004c141802113d2043c4e986e1004e278c34f848d138602b40c48185024e272c20d81c500aa007403d80c3138a12cc054854f0015071601089e913ce10ac4ee80130506005408789d3015a049c20d83f107e614dc2fd89e3070608440c48663030e06140ba836f071a0e1c06786e1004e08d44e08003000226e44de823b018a013402880470132021406e81d90e02131c4ec820b0a0a307c0e280750036306a0ecc057008e004c4f18235004e00844f489dd05060e3411d89df0dc2199c306860b01ce036c14d81d90d861fb435740e7867e035c4e8869b0bdd036e4ef89e9033e0df422b89c1137210ec1dc87090c6a18144e880db01cd076604c89df13d2067c1c083870bf60a0c37089c10d46000c4dc86a1137a183c333860d086610c414a829b13b61b04361813b00ea178427187f30f5e051410d85ef01721bcc10240c593be272c4ee828313d21b844f182350d461a7c350860f0cce183430582b9040610cc14a86c313b61fb409d86af0f5e16442ce84c70bde01e437984b30f2a1622056c379071a0e0422b842b019e00542fd853713ce27740098283004227a408789d30dc2009c4f182351382000c4dc89bd0cce18343058411082a1f3c1d086af098e030c11d80ad13be067c0ec80570132027460d833905f20ed411e843b09b62e4414d81450d8602ec06287f31291076600989e3046a009c01089e913ba0a0c1c689e70856105408789d308220e84061823b13be0e0c10888c906ea0e041c38457019e1b8435186a10c1e199c30682b9040610cc21882950d821b0c4ed85e10fe604ec47a87af0c6a07ea061c379071a1b8411a89c1000626e44de89d700aa0e8c00e89c50ee619ac07e89db052a0ae40288099013a033405d8c1a815b14dc2fd89e313a627a44f383830422198c34f842b08220e845ac86a3082a0fc45b38009072e2dcc3758b6f16d62d845ae8b5716a22d2c5a28b3f16722ccc5968b2707ea0fcc1b7837b06f20e3411a8af3159a2b5c4e08003000226e44de822b009a014402380570132027460d808505f2023c11d89df047a140426d84d700362b140088ac9159e2b4c56c8add0f1e2be457f8b0516162c4458b8b21163218544e580ad01bd006e0ec80c3003508f624789c50176300a11dc25b05220afa115c379071a0e044f489d313c608d435186a10c1e199c30682b50572096c2198431052a0a6c21b89df0d82276c36184d900ea138c09d87f3028e05143d78111093e01e4334870b000a18bc10d80fd005602f405b85a90aea095c2b480ca843727142a885608423028c49940cf802a17ec29b802113d2278c009823513ba0114067836106d2017c07f80f301ae196c32c89d10d36147c2f740cf93ba00544f185fb0a6e0114479810f13a6279c0e98013050600844f486e1046a1a8400483830856115c1c38381071a0dd420884150f9e0e644018809019e0ee40d388c90cb62f742ed819f0fce07ec4eb801d0cd6276c19e8b9483f700844f4819f13ba1b84333860b0f9e1abc26389e707ea043c4e983a111ee004c14189e31382000c4dc89bd137e26ec30681fb0132027460d833908760a4414d86c10da601d428981450de6030c102cc1f13b107ee00a810f137e270c00485c5116e00844f4819f118a22ec48389dd0dc2199c30587cf0d5e132c44b84c713ce0fdc48889d30732242c48283a1118222f448a8013050623a448b88b911ce009c478891913c608d4480889f11be183c46988dd0c1a233c46689c1000626e44de89bb056a0ae4101825b08660a5414c88ef11c21b0436988fb11b2276c03a85130ca204ec24f889b028e0514379859f0b2e164403c811111ae276445988a7115e19ac45088d11112222c45888a9005e) (ReplayFast.packedGroup 6 0x35c36187df00ea138427284e302760d8c1dc87af04ae01140a2853f0fe6086a030c6ff13b2278c056832513961c144f482350a6e17ec43486270b620114332865900c2039c5f540ad850627a44f18235015a27540a980a301fe06540d782d107060ae41b2829b01ad02b638286f513d21b844f182350a6e17ec434804501860de403085b50a8624f44e289d102aa00ac136406193c617ec29b8869008a1bd4370806102aa054c4e2865b0cb2123c2a985230a0101861be8379070621a438286f5050627a437089e3015a01844eb8055003a067c2f789c50cd6274413680b70661030e4f1836906c2097c06b40ad90d217ec29b89e913c608d435186a10c1e18341c1838d0476277c03080e70bde1b4c3d785530cb2028c15c8203052a0c1a030c5fb0a6e2f84332818d034d00660a98210801727740098283004227a400a810f13a61b8401389e3046a26fc4dd89e7001618040aa8153138a275402a848f0b6a14dc27f8501098e01d400c875d06420c7c19189db139627643798497024e144c26b89df019e0b6411d4019802a002c30089dd0dc2043c4e9815313aa14dc0aa89c5091e140403a84ff0d56131c2da8055020e05644f3802113d2009c4f18013046a00044df801903b201840cf80e70bb2148c1b2836909ba03e4022830b0caa086c40383b90d7a050c22582cf018a1102030c01500262774370810f004227a44f389d30016054c4ea860102aa271402a8537091e13fc26385b50032076428080750d56132c08381590506278c11a89bf1376198c0c480ad009e012407c89cb0c2a036c21482cf058e0b2416c8411082a024c1d0839707e60fc406184d909ae144c34d80d706d20c2c17c8807040a01840ce80948187277c12d8291076e030a06dc015021e274c005815313aa14dc0aa89c50b6a180433189e3002608d44ee86e1004227a44f3801900aa02b407c89cb0c2a03cc45988b1031223045f088c7091e13fc26381d911ee140403a889b0d5624142658897020e22d446488a902b2242c45f8915050623a448b88b911ce009c47889191202227c46f860f11a6199c46e860d119e182c46689bf137608ec15c88e113be1c2414a829b09b2135c1dc87f311b223bc06b88bb0a26241c47a855f043623ec34e86f30aea02c4452891111ae22bc450888c8033277400a810f13a6002c0a989d50a6e1b843008155138a123c27f86ab120a132c44b850100ea131c2da805502b2242c08389e700260a0c01089e91172009c4f18235113e237c4e086a30d3e000c4dc86a1137a183c306842b08ae0e041c6837b071e0db41b7823b13be136426b816f009a014402380570132027400c8663033e039c08b8205022604540ba818508360fcc1f88c1b010a0bfc06e862501b6276414a829b0de6276c09d85ef0f5d08164f389c1000626e44de8411082a078e1d08c1a822f015c02889c513d2278c11a83b5028610ec10d82f30556202a00cc15313aa279c4e08003000212344dc89bd137e26ec0c48411082a0e8408b83f307ea306c042801b011e004400c81c713b21bcc289861501be272a0b7c8bb13c608d44f4823b13be238447b889b13aa14dc4e285b5091e22d446488a9117e279c48a88e9122e239c47889191202183c469866711ba1834467860b119a1a8c35082b904060a5447780d70d8623644ed88fb077204ec48387af093e01e4334866b11ae1c2c468869d122201840cf85970b22167c46288a70ac2159c45788b306161fcc05888f303a62284460888a80c30ee44ea8537138a16d424789e717c2198c3f981890436105421b81428017279c4ee8013050600844f4810f13a6009c4f182350016275405180ff12660b441c182b9052a0a6c4ed80d70eba0d92005c9e713ba004c141802113d2005408789d30dc2009c4f18235137e26ec307860b0a6e17ec005875d06420c7c19189db1396276419e82950b621c04379807b092e19fc25c850100c205bc11d82b913be015c05184d909ae089c2898257061618544e285610cc616242c780c082df01d44e585b10a6e26fc4dd82d105b2084406784d70a26049e30a86630c0a1622067c9df04b60edc05f406193b201ec4f489db052a000c4dc89bd0c1e199c306845707120e3411d82b913be011c04c809d09ae086439d816f07721b0a005c02113d2277437089e3002608d400581d5138a01542da80150bf62774370853713c6004c11a802113d2002c0ea89c5091e140403a84ff0d56131c06789e70506043c4e98027000226fc0ec806102f606240c281270cc6067c07385d90a460da426e818b0616086c40383b90d7a051421082cf018a106a0ecc53713c608d402b80a306ca039c056866283ab278c07e825706ad0186460800b019e23dc00a85fb0a6e22f448a89dd00260a0c474802113d2245c08789d311721b84473802711e224644f182351202227c46f860f11a6199c46e860d119e182c46686a30d3e000400489bf1386018432b8655033e039c46488c511f60da41b2825703160c2c07c80f31152271448588f51162272c45989d1091e157c2b085ef0c8218d431d84ff0a02086c058858f0d3a1bcc34d85c51176132c3558075114a2284457891111ae1e5447788b7112e2414403889b09ba16241dc86bd0966241c470867b11a22242030c8c10016033c47b80150bf614dc45e89e7122a))))) ((.seq (ReplayFast.packedGroup 6 0xa0c4f3800513ca009c4f1823503e2018c119800b13d20eac1e7842d07d60fb420d836106d2015c0e2400b93c607c429b828313ce08d4005842d07da10441b0805f01fe03e432986291395002e4f282330506199c3068bef079e0f1c4ef87e504ca1d8436189d70d36124438584c709fd00164f18013046a2774333860b0dc2043c4e9802113d2002c35986b10f961f3c26589e7040200144ea8153014603fc0ca81af02f606640e0838313a2047c0ea8357138a1dd424785ff0a8206a2002c02113d22774333860b002a1b8400586b30f96279c06189e3040223dc35884cb112e1f3c4818915098e23ac48b810f13a622e4473802711e2246400982351202227c46f860f11a6237430688cf119a1a8c34f8001137e14dc2fd88bf000a075445489c500aa123c2da850100ea226c01c815902a6041c48588c9116a025413f88d513b204d43c9807b092e067c2ec85230d02231445d84dd0cd21a4405688db13b6234447d836906ca0a5418580f901e623b447a8311043622c445980b10afe15dc45288a11186196445788930fda242204ac075138a123c2fd89e313ce08044f489d3046a27043518003000226e44de8009137e183c33380c5033e176429184dd015a0da41b2830b05fe0be402b80f300920c444e880b10bde18d405381870129029e0538410818b27142da848f0bf614dc4f389d317c2198c3fc81890622104405880a7883e048201cc89b13c608d44f489e7040207544e285b5115222fc06188f7112e240c48a88eb122e274c45c88e711e22464480860f11a6199c46e860d119e182c4668001001226fc4e18039033e176429188c51176137405688fb06d20d94053818b061603fc07c80f304fe242c47a83110ac2086c46488b1139622cc4e888d513b211f4058858f0b2a229431a81351776234445088af0b8a15fc33488b71186196446d89db0fda0a5448488ed1125030e48883f7121d02b619f80d7067a27444ed87270bdd029e29189e9033e27144f189e70402274c11a89c10d46000c4dc89bd0012183c333836906ca0c2c17f82f900ae03cc18889d1016217bc31a8019030e012404acc1b103a106c377842900c30a6c15c40498092015c14c809505920ae201cc9c50b6a278c4f38201046a183c305806106d20d9401c830b01fe03e413f83110cc6272c4ec857f026901864e285b50d3e000424689bf13760cfc06b833d0682274429289db093e168c2d085dd09ba1c9c28985bf0ad6199429e87f9062100e64e285b513ce274c4f1836906ca0c2c07f83110cc602c40c4801983f61042002c9e313ce08044e9842b06f200e4002805f0b6a16c42a180c9138a272c4e8815500562aba002c9d313c6279c100842b007227a41c1801911920e3c1bf837d071a0e241c084570bf614dc47b88971206245447589171172239c4788919046a227c351869f0c1e182c002815902aa041c48589c5116a123c28080751136018413f88d513b204d43c984970d0219a434888db13b6234419e829511f623b403d819f118a10ec21e812d076e0ee420683f7114a238448488c10242244406182da80f7271424785fb0a6e2f8433187f90afe0c42030c5fb0a6e05544e2848f0a0201d4083803913ce270434f8003137226f4333860d0822106c11d81130312061c0e989df0cc61fe43f68b91033e158410d86c30182050c14d85ef076a10bc15c82bf0e4e011c04c89db042e306c0ef81dd05dd00e62fd853713ce0e8c03d87f913b2074c5c9400593c6274c4f489e707060064464838b06ee0dfc22b85fb0a6e080447b88971206245447589171172239c4788919113e1a8c34f860f0cce18343058061033e2314053827f050a23544ec81350f26125c34084b90cd21a4428088db13b6234403a85d90a460cf414a80cf113623ec21d88ed087a0eac1db83b9081a0fdc48588e112121b0c4608125023e244439d8105026e001445b88a50ca2030c07e8257005602b404c80388187176445d88bf13c6240430788d30cce237430688cf0c16233445489c50162228c18885670616163c2cc88f3115e22cc44540a793d2067c1c7838d0702115c21585fb0a6e279c4e9823513821a7c00189b9137a199c3068411083608ec0ba818703a60fcc4ef87f90fda1afc361807509c6176414d82b9057e014402380570132021404780a704ae02b40a2814708760bc405c8109183600440e482ee815b0dfc1bc89d31382000c4dc89bd076a306c0548123026e034a053c5d9033e0e3c1c4838113821a7c00189b9137a271410d83110ac2051405880c1076a10bc2f78c1b0e4e0bfc17789db03ba085a030c9e313a6279c1c1801907160ddc1bf842b0bf614dc1008af3159a2b5c351869f091a0024307860b17c2198c3fc8189024a104420c811f0202040c13f828507e22dcc4ec8ae116ce1bac09a8b6f0f2615fc2c18b6b0c2a1a045b08b19097219a428089db00ea0c4414a80cf014e02a426b8ac116b22b0c5ae8ac716ae2b3c5a88ad316962b645a28add167e2b9c59c8b33165a2c9c5908b1716222c2c5828aff15f22bc43c78ae9033a00e601c8094801700844f48015021e274c4ee86e1004e278c00982350d461a8430786670c1a182c141800b0f961bfc35789d9015a0c944e5806113aa054c05180ff032a06bc0e182d107060f9c15c824f052a0a6c4ef86c113b6) ((.seq (ReplayFast.packedGroup 6 0x275405181b90449016e4f1823513ca1b7c4eb8303004a0d8419380ad064a272c268853700b6021c24a405b93c608d44f286df13ae0c0c0128361064e080442c80ad064a272c3138833102216c429b86cf13be09ac4df89bb018a2f342fb865d138a028c0158068804b1b3c4ef89e504d6014c02b8068803f0084005800513ca009c4f18013046a2774333860b03e21acc5c484e90d62274c26584c702b202544ea80a301fe033c1b08363064e02b400f89e90756005c1f083ce803f278c19289cb064e275407f80a313ca05640f882350d3e1a8406483e107aa0fac0d78243035a065c0c989d102fa1ea429f801f074600743be84ab096615642d0401f8146270400189b9137a099415b8161056a09dc10a820902f2016c047801f004a0042064c9cb03e227944df89bb0c1e2fbc1e389df02b6099403689d7127a032400e40cf93c6275407f80a313ca274c0ac81f10d3e1a844df89bb0c1e0e0c1f6837f035e090c00b81ad17de0f1c1e789d113d205dc0be89df02b6099409989cb00da24f41d1801d0246144c3be84b3016215ac2c6409593ca056426389e303e214dc030845907b60f8c1f583ed019e27a41d580d3064e02b419289cb0c4e16c406d80fd01fe0d6c04a89c501bb17dc4f4860f0cce1964331881f033e1bbc14d843a81b7278c11a860f0c1a0d8c113834101ae0cfc4ed829b13a2127c343866b13ae099415b82bf00a2081c0f240d393c608d41b0836900ae025419e80d713b60a6c39382b704ba277a067c53713ca05644f181f1046a1a7c35080c50bee27143be80fd07460d841b1826500560c9c37380cb04da2fe405580a513a202f44e587a90c8616843138bbc818b278c062836100be03fc07c86530c4e272a062c85913c626fc4dd8327040202b419289cb0c4e20cc40885b1179d02b6307860b03f9018629b84c713ca26fc4dd860f0cce18345f783c7079e277c13283ab076224f44f486bf10b2056c03684e50073154c5e74021801600144f280270026278c00a89dd050600e413586cf0dbe277c4eb83af060600844ea80a302be0182010c6a10d3e1b7c4f189e513ae0c0c3bf86cf13be134413586f50e0a025437f89d9050608d429b802106c20d8c19289cb0c4e16c405689e901ce08ec1f58bef17b205a433140ad8a6e278c4f286df13ae0c0c36789df075e09ac14181d710b201f432e85fd014601865db8068804327941f6838d17de08ec0b4802113d100e600a89e30016277437a8705012a1bfc4ec86b700260a0c00289e5004e08d4333860b03e21abc26489d302b200e41b08363064e0c7c19289cb015a275405180c513d2005c06b82d100c103164e581f10dea1c1404a89e5137e26ec062826504ba275c49e801d02b60326259866b0a26276c30d83430b1215ac4e840c593aa028c4f289d302b21c1437a8009137e26ec4e183e705a20fac0d78243035a2fbc1e4819713a205f40ad81330282144c2e188130ad61842056c9e303e20a0c4f282350d3e1a8431385b1015a17dc3be83a304ca03144f483ab01ae0f2414d83eb057d031629b87050dea1adc4f289bf1376075c42c865d106a028c40983e70a260fac5f7815a815b16c431385370e0a1bd44df89bb0c1e183403e89e9067a0d0406b80e7067e276c4e8849f0d0e168c25c856b0a021494289409580be03f407f80f901e627144ea89cb13a217dc29b86270bde198a01cc9e50992274c0ac81f10e0a1bd41418235001226fc4dd86670c1a270c1c183ed071a2fbc4ef803913aa028c07f81af0486005c10181ad032e27444f486c302ee05f40ad87e50fc6272c28983cf0ad6204c08685c30c2100e60f889e50992274c0ac83ed17de277c35080090cce183401c85e509ca2f5a01cc53703e227940ac83ed17de277c37a86a10012199c306803913ae24f400e84910cd62e4428089db09ae154c03e89e907560a543f5873b0d8501f60eb88590cc900e61bc838d07da27940ac87050dea26fc4dd826507ce0f2402880a307561b9c4f4800d90b22f2a005c00513ca009c4f18013046a2774333860b13ce002c1ec820104d61b3c36f84d113be275c35683af060601741e883eb07da091402b83608017279c00289e5004e004c4f189dd0d3e1a84307860b0506002c18f83230eba0c844ec89db13961d8424b867f097a12e4006869113ae0c0c3bf803900f61b3c4ef8bef02b2058c0b489d3178a271203dc9e5002a27740318233078d00e611a83e307d60fb415a82bf00a2015c0f3821306c5002e4ee80130506279c00289e513c6002c4ea80a302be00e413586cf0342277a01cc00513ca27540af89e301fe004c0518027046a199c30681f100c60d841c183ed071a005c5f783cf057227a44ef83b10549002e4f3800513ca278c009823513ba1a7c350800b0bfa17b42fb89d3138a0e6407e830506c201f43be83ed075e0f1c4ef86d104ca0e8a005c0150a6e2774009828313ce00144f2802713c608d4005826b0d9e1b7c4ef89d7060600e44f48883052208ec1f5838d17b20d841b4805f01ae06ec32d40398d421a7c36f89e313ca275c181877f0d9e277c268826b0a6e08d4010836100ae017c07f80f90342194c4e581590c3a274a010c53713ca183c30683ed071a2fbc15f816305260a3c4e289db091e16d42b0813b0a1217743d280c08017005429b89dd0026) (ReplayFast.packedGroup 6 0x279c2088be90f12272c2d987bc81c306540c8811b13d227442d68c1481b71f3c1cc8802810f21d400789bf13760a34391871b0e42276c28981cf010e27442d6879b0f7d034e370804504ae01362ff89c4806f1da44f088750a721b8400787510df61d4c34d89e7181a00d4351869f0d4226fc4dd85b90bf6011460b87bd0f121e4406289e9006e27441aa804d0f5a2714389871d061e144c402861500ca199201bc5fb0d361b844df89bb0bde199430a85830a2614942988505091e1aac0a489c480171b844f080350a7221d40078c0d13b208b43a886fb0ea61a6c4f389d3001600dc02f805b13aa03c407b80fb13a2272c4e2848f0ece17fc067cc2916fa2ea42af859b0b0212fa02dc05f10ea14e42fd805901e203dc4e889cb018a008201bc9d30016278429c8875001e30344ec86e10ea21bf44f38035006e1e2418e832b065a272c2d987c10f7a30a44e281550056016c4ea817b023606cc0de842300d209b4064c39713a2105c3cd83ef13d1016e2d986e113c200d429c8875001e30344ec822d0ea21bec3a9869b0bf6074c06289e9004227441aa805a818b26fc4dd8721179a00fe28986150cc900de4e9800b13c221d429c86e1001e1d4437d86fd13ce30343a980350d42002401f89d502a605ec01b89e9032a06cc0de8423089a104420a87cf07320e5c1d083f100d2200c40685e9012b0ee43f387190e2610ec3ac89da80d3270400189b9137a1d9c4e2802b1546008c05c80bb0f0100de4f389d502f6054c4f080350002276411688750a72003c3a887530d361a844df89bb1386272414687230e361c844ed8513039e021c4e885ad0c9a1e6c013806916fa169c2f48036810f022c4ed89e713aa05ec0a989c10006064401d81b30446108c10b821d082210541a8834f069209ec1cb83a110320fec20182dc80d3279c4ea817b02a600d443a8539001e16b4326879b004e2df401289c5032200ac0d981bd04d900fe4e9800b13c221d429c86e1001e1d4437d86fd0ea61a6c4f38c0d006a270400189b9137a16e42fd805903a6054c00d89e9032a00fc4e8805b074e0d344e2802b04da06f420e81b70822105404b809b03c5016e4e889e110ea14e4370800f0ea21bec2fd87530d3616e402c89e9032a00d402689c5005602dc13681bd01d62ffc0db404d93c221d429c86e1001e1d4437d85fb0ea61a6c2dc80590d46000435089bf091e1d9c5be850109fe1eb403a85250d561c4c26e898d100500fe43a85fb0a7216e402c89d3006a054c00d89e9032a279c0e989d9045a003c351869f0bde1994010862f00261e440df80e3185213340288950804316e429c85ef0cca27a405982a300b206540a98035001e26fc4dd86150a261c5c292871d0a56277c28083b7039e00b42478347008e11441a987c10af60d442d1401b93ce21d40e985b9001e1a8c34f89bf13761c845e685130cca1854009879101c630a44e2802b12a1002e00586e113c200d429c8875001e30344ec822d0ea21bec3a9869b13ce012c00d89d501fe054c0bd836b00420d644f088750a72003c3a887530d3600d400086a1137e26ec4e189c90e361c844ed8513068627442d6864d004e169c01285e90bfe00de04189c4804f16b44ec86a30d3e15ac2b889cb0f2200bc3e480e10ece038c4e2802b127100964e88001137e168c2d384a50a0201d42ee84dc803721d429c85b90bf6016412f898b06d6006c010c9e9067a0cfc0ab401b90ea16e402c89a5001e1a8c34f80010d4226fc4dd89c30e361c845e689db0a2619941a186150b7e27443c885a70f9226043b385548017278443a85390dc2003c3a886fb0dfa1d4c34d89e7181a00d4351869f137e26ec1c183790016006c4ea815302f606c40ca81970322046c4f489d10e4216b428987bf16fa1f044e2878901f600ac01b879080371b8401a88750a72003c2dc85fb00b2006c00fc0f101ee03ec4e889cb138a17bc2478767185219942bf855e803721d42dc805902a6279c0e9837b06f2115c1c189d9001e270400189b9137a004c00d8789065630a43de87c1138a046c01581b704da2a8c04b809b13a202ec059879b0f4627a41518c1b0879006e43a85b900b2054c4f381d306f210ac4e08003137226f44df89bb082210543e78399072e0e844018767138a00ac011826d1546274405c80bb0bde004433282df0c2a0b7428983f10e4227a2009c9d913ce003c351869f13960cb401780df0f22029461489c480170dbc1c3842b07061b844f08035000214e443a800f181a276411687510df61bf44f387531382000c4dc89bd0096002c4ea80ff02a605ec0d681b1082210540268051008e025c04d8195031e0e5c1d0820d13d2307c13d831b051a01cc00d8c1880170de4215869b137e26ec2dc85fb00b2097c4d3828b02a6200c3b387b9138a00ac13680cd13a226042f785a70b4219942df84990a25001600a89dd137e26ec333860b13c6004c002847f091211dc235848b13ca27544f389e90dc2043c29b85fb0f9600fc4e9815d0d66271437f86f50e0a075c022815513b2003432f85b10a8624f431689cb13a200ac19280a5005e2734557400593c6004c11a89dd0cce182c013800513ca002c010801f04d61b3c36f84d113be275c35683af060601743e883d113a60f841f183eb07da05640128361064e02b406d89e900b6))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x1b8411c800b021e0014333860b003e275404a86b30d62132c064835f01f6013406740c98f9e274c4f389d502f6054c05180f9027e06b42ff827f038227144ec81a5023e1e1c05289ca812b005408789d313ba1b8411c89e7003e27540bd81530016028c002805b0ed200d443a8539013e199c306860b05061d1406980e103620b4421184110f9e036c35784e5010e032200fc00500b61da400a89dd0dc208e44f388750a72003c005810f13a61a8400486670c1616e42fd81d3012a1d6c35884c70212266c4c4899f01ae305c402801f133a20f438687e6821317ec2dc8769006a21d429c8241041e0164280870d091e27141878257100a019460b40d7854e16e443a80a31336267c0a980e1182e20140db8999133a20f4226843b13d10256370887513ce1da42fd80db0a72074c2dc8035013e26fc4dd86670c1a0a0c37d87450dee1bc4069841113b2305c2138429012a013c02b801f041609045ee81e10a26098c29180c98d82277a04ac6e110ea279c2fd80db0a72074c141841108461bc43a286fb0b7200d4007809f0d461a844df89bb01ae27a4040824117ba17bc28989d10a4614a41aa850500f21eb435589b3100502060a980c880b72774370823913ce00d40028875001e002c08789d30102016c3c4810913aa054c0bd8113034a09fc04a411393ce27540bd81530f1221d400782830dee276404ac31d06560cb44e585b30f7a30a43e089c5023603ec04a81b0821300144ee86e10472279c02d8789010200d443a8539001e002c04f810f13a6199c30585b90bf61ef461487c103a61d944e28155005604243ad86b1034a131c13f831d0656044c07d80950191044e15385b904820164422870d0e1e27a44ef89db033e096c1db835304a2113c21d4109801e279c3c485b91852271443a87c10f7a17ec37080350a720a0c37d87450dee1bc44ec831d0656042400f80ef02620902084c9c5005605544f3887503a616e400789bf13760254064824117ba2c1c2f7851313d227442948649076602dc1aa807901d62fea064c0a3023606da04ac9c5005605544f381bd08460ecc064806880b7020400a89dd0dc208e44f38035000a21d429c800f0016027c08789d30cce182c02d89d50146054c0bd80950eb61acc35882a70996033c2ff87fd138a038407d802b036204fc0de82d1055e09fc065886b13b2029424b89ca819f275429c800f01f2017c07880f701f627444e589c5091e1d9c06740f98f9e21d400786e10a721d6c15389d313ce27540bd81530146027c34f848d035a04fc0e082d1055e09fc08f886b13b212b424b8501139614f405283110ece271204ac9d313ce27540bd815301461b8401a809f1382000c4dc89bd050603e42ff89c501f600ac0d681bd05a2108c01180cb019a104420a82eb017202ec1cb801105be0b741f8809481f30a0c4e989e713aa05ec0a986e1006a21d429c80f900be03ec082c9c5091e1d9c27f80db0abe132c058801881f30a0c4f389d502f6054c0518875013e06b407982d10129016e040801513ba1b8411c89e7000a21d429c800f0016027c08789d3000212344df86670c1616e42fd81d301f21d6c35986b10f9e132c26381091312041402d80fb0a221c340ff89c4821317ec4f380350a72083c02c85010e1a1c3c01684ad0922277c4ed878b04b6094413f84250821041643a800f0dc214e44e980f90eb6279c2fd81d3021227a438881048213274c0a980a313ce1b8401a88750a721a7c24680f3032a09fc0db89d90f1606f40e08423092e12b4092811f0832272c29e85010206029405783f100d20c42082c153131221d400785390eb617ec01a8001137e183c30587150e42006c4ca8681095a27b428040f98bf616e443a85390dc226fc4dd86fb0de203e400f824117ba17bc28989d10a4603bc280848f1389007e2fd85b910ea14e4007801e81f31bc43a286fb050614e44f388750bf6074c2dc86e1006a003c04f89bf1376035c4f480f304822f740cf85ef0a26274429185290a0201e4016848f06a200ec4e28155016e273c13640f393ce028c0a98195036e06f42118411082a0e5c1d080db07e201a206bc5b913ce21d44df89bb051a2f34583825b0272028c4d1815305820b4421481b7082a046c4d0884a81032774370823913ce00d400288750a72003c005809f021e274c333860b008602044ea80a302a605ec07f81ad03820b441c1836b01ae1d6c35986b1054e1f3c09f84cb023e0abc13f897f10d627640d284ad0962125c3dd89cb014a27142ff855e81af027c3a280d7012b27a4146808784b6098a021c9f10085020600a8539021e274c4ee86e10472279c00288750bf6074c2dc800b13362f741208035001e027c4df89bb0cce182c043875b0d6214b4263820f0a261404388870d0e1e12b424789e913be276c3c589c504b60cf44d8827f01fa02041b540878a7216e42fd899b0482263c43a8bdd136e003c04f86e1137e26ec37d87450de2144c58385ef0a4614a44f489d10a0a01e406b829501e61aac1b5880908ae26d421d400b802a043c4e989dd0dc200144f0800f0a7208e443a80350ea61d4460689e70d361bf437d89d9045a002c3b4803713aa054c0bd80d301c206c4211844d01ce1f3c1cc80db101a17a42ff89c501f60254043883d0f121f1a04ac00f0d42002404a89e881cf) ((.seq (ReplayFast.packedGroup 6 0x67c07880f913be1c243f087df0da6194428980b30de61a6c14a89d90d8210ec195831f00ea116c22584550f7a051420b82b90972086c05d8099013a306a07cc9e9027208ec1db8aba81e31e8c1aa89d081bf0e8c0fb883f04b6020440283eb075e0f4a05ac6e113a621dc4f385fb01b60e8c29b81d30506027c4e08003137226f44df89bb0cce183406b84110842109c214845b0102277c0fb87090fc21f7c36989e90a26067c379869b0ca2276436080b300ea0a540a28147057210fc05c81010132027460f408184b604e415f404d91e60054087800510ee17ec29b85b900aa2f7432c851f13a6279c0e9862f118224544ee800b050623a45f088c9117e007c478809f11721b844738919113e237c00489bf1376199c306860b13861d943b388d113ae22ac4e281550056016c47089df03ee1c243f087df0da6245c4f487ef0fee241c45d85c50a26030c0cf89050d5e242c45b86f30d36231432884cb11ae276436080b3112e01d414a889b173a22cc026832d0f120c7c45880810196111c094843f080a047a040c8ff11f223bc30788d30cce237430688cf0c16233405588a300ee1f0405a85970b22236c45388af112901de47c84b30cde1edc46d88fd00ed01364f3805b03ee27a44ef86d30e121f7c0cf865101660a543068667137e26ec289869b0d8201d43f0876513ae1d9c4e2802b02aa270400189b9137a013404c809d01022a8c06580bb0152081460d845b087d02064f4841d088e0544102843b05e2051203bc60f11a6199c46e860d119e182c46680a5015622c4451858b110e15b4456405b8eca275c3b389c50056055412d8139049a0afa026c76513ae1d9c4e2802b02aa279c4df89bb0cce183402689df03ee1c243f087df0da627a4289819f0d36194436080b300ea0a5415c8429059e0b2c20881470222032a026c9c5005605540264055802a17ec29b800510ee007c005810f13a62774370869f091a183c333860b02a6015435986b10f961f3c26584c713ce074c040805b0ed201da040c53713a617ec43b89e703a6028c2dc80f101ee03ec4e889cb138a123c3b3855f0162047c166808104fe02564ec8787015902064e287670166279c43b85b9013e035c15c806b052a1e6c4f4405b8a6e274c2fd88770f96279c0e987cf00aa054c04f86e10d3e1234307860b00b601de040827f13b202b434a87890f0e1a044e5853d006212b428080770621020637083a30a6e274c2fd887713ce074c02a80a30b72027c04082d108460ae415a8411027209943c4820100d6277c40287bd0fb21a3c4f4829513b5020637083a30a6e274c2fd887713ce074c0a980a30b72027c0db8081032a065c03589e90cca035c00c8c13014a096c4e5861503ed016e29b89d30bf621dc0e981530c1e182c3b287670fde275c4e2805b04fe276405686950f121e1c34089cb006201de05280df0256047a02dc9c5005614dc2fd887703a6054c05186670c1a016c4ef86c300ee06f416883b30572274414b80b280ef054c05185fb0a6e21dc2dc81b7010206540cb89e9012a199202ac5fb0a6e21dc2dc89d30dc21a7c24680550f961bd438280f900ee1da40a48803138a26342478bab0abe032606080c90a7903e607880f713a2272c064c5ef181101de3e58153014617ec29b88770b721b84350800901f20e8c401880f04ca269c4c689a907ce0b441f582cf01920f4c31681770346043403e89cb028e1f9c3c2807709b503e638286f50f960a0c0a980a30bf614dc43b85b9013e1b844df89bb0eca1d9c07c89d7138a00ac06780c90c5a05dc03e8665139627a42f787850baa20d44ed8607179219bc289852900f1033e3b289d70ece27140158283013e06f416883b300ce0ae44e889e9052a02ca064c6f502a6028c2fd853710ee16e404f86e1010206dc0648195032e096c4f4866507ce20942a982d303a2212a02ac28313a6054c05185fb0a6e21dc2dc809f0dc2279c0e980cf0f120154082876901a60e8c03587bd010212e416884ff056a1aac132880280ab14dc4e985fb10ee074c14180a30b72027c37080f101f627444e280b300aa123c3b3855f09fe036c03580b109961aac3cd811f100627a4166826517c9041629b85fb10ee074c14180a30b72027c37080f9074601ac04082d105720ad409c826513be200c40282030d561f6427f89e90972129414a807880d71e243e487c50d2a01aa07cc5370bf621dc0e981530146199c30687650ece275c4e2805b0056277c06481bd05a20ecc079c2b90406274436180b30fb20a544f440c982a6028c0db81950191033e29b89d30bf621dc4f381d30506054c2dc86e101ae03ec067876901a6052406d86ab082213fc21184b901021efa06bc53713a617ec43b89e703a616e43708104819f14dc2fd887713ce074c141809f0dc2033c1d180db01e6304c208825b08460322067c5370bf621dc4f381d30506028c04f86e10cce18343b2876713ae03cc4f4805b13be1f6436180c905a2080a064c9e913be1f640a980a30bf614dc43b85b9010206dc0cb86650a3e02560fb8603109d016e4e2802b02a6028c026c25b049a0ad200fc00b021e274c4ee86e1000a003c11c8875006a279c02d8769003e0d743c487bd0f8e017c2dc85ad0b6e16cc4ea89d1138a272c0a9817b010202dc01580a515d5007e02d801513ba) (ReplayFast.packedGroup 6 0x15e08789d3006627540bd89dd000a002c00f80550cce182c37087cb0d66012443389c50b6e17fc06d805680931c1414188670f9627540a980a3013e1b843b287670ed2033c02489d7138a090c07d802b13a206b40d780b302ee05f40ca89cb13d21e14033883505a6204c0fb825b04a1015608789d3006627540a9800b0146007c4ee809f0dc20014333860d0c16279c0bd80550d661ac43e784cb098e016c1d1806901f606b40e082d10846047c05280ab139616cc04a827f01020ae420889df0f12080403b84b30f66039c4f487ed05361b0a03bc587184618c2034c9d313aa279c0bd81530d3e12344e2848f0b6e17fc2af853d0162025408f827f0382107c20881b1032a046c4f4885b00d5016e3e789d313aa279c0bd815301461d943b3876913ae271407d802b035a1e340de81c10152029409289cb02060254034827f063a04fa02ac10f13a600cc4ea89e702f6054c00580a3003e277404f86e1000a199c306828300920e8c02a89c501f606b40e182d101020ae44ef82030d861b043ef87e10fb201d44f4819500b501564ee86e1000a043c4e9800b013e007c01989e7050601241d189d502f6054c05186670c1a123c2db85ff00aa216c4f481950362070c16880810572277c14a829b01661b0c36089d10fbe1f8403a80c1028a02dc4a44055802a27743708005021e274c005809f003e00cc4f3828300920e8c4ea817b02a6028c06d8077097612dc2db85b309fe27144e580a500a901de4ee86e1021e274c002800b013e007c01989e70506012406d83a313aa05ec0a980a30cce183402b80fb035a070c168842301020ae415a841113be09940358203100a046c36087df0fc21f6403a89e900b7051414a80b702ad015e00a89dd0dc20e8c0058283021e274c01989d502a6028c00f809f000a00044df86670c162714247855f175202c402a86af09fe140c085852f00ea177415c82b509ba030413280b3052a0a1c402405585061b8426586ab023e200c1668265056901264ea817b02a6028c333860d0eca1d9c3b4805b13ae27144ef80fb005606b40de82d104da03ca019c01f0016005408789d313ba1b8400286670c1616e443b85370bf601545f0865917ba00cc35986b10f961f3c26584c713ce074c317809504fe01243b480770822015c20f8155020e072c09040778ed20e8c4f386a3000200244df89bb0c1e199c3c4820100d61ef425c850100ea148c2ec84dd0a2604244a4830f100a20fc35c89e90dde0fdc40e404993ba199c30580150dc200cc35987cb13ce002c002810f10ee17ec29b85b900aa2f7432c86b1098e274c0e9862f012a09fc26587cf17c2007c04f889f11be012403b815902aa041c40289c50bb6123c2af80b11752029c060859700d501de4f3809504fe14dc4e985fb10ee074c2dc809f0dc21a8c35080570f120804035832b065a1ef406f84b3097219bc4f4850113b6067c0788523052a1eb42cb85910b162524055811f08920b34026843b0756201202bc6e1074614dc4e985fb10ee279c0e9809f0cce1834208801901ae10a422d80a90102277c0fb86d313d2013440286c304ca0a6c15f404d93d2067c4e08003137226f42ed83b90ca202cc14a82b9087610fc04c809d09a501264f388770bf614dc2dc8bdd0cb2274c0e9862f012a09fc3f787ff1216274c3b389c502aa2424455876511a223cc43b85fb0a6e16e45ee865913ce074c31788c1112e240c48a88eb17c2232445f88f11172239c48c8009137e199c30689c300b623844ef81f70d861afc369891713d20a6c02c80750bb2138c061819f11da1c9c44d88bb0b8a231432888db116e012402b80f501de03f415c88b1116610a41668411023e1e24026404993d2067c46288ed13ce030c48b876513ae1d9c4e2802b13a6055445588d111e6230444b8903122a23ac47888b9123201243c48201015a0cb4458878d0156013445985930b3e162c25987c0809b23fc47c804d0f821a5446b8076809b183c469866711ba1834467860b119a1edc07885970b22167425f88fb114e22bc24b88d7110901264f4876513ae1d9c4e2802b13a605544f389c1000626e44de84110032107420f842908b602a45518125057202ec09b8099013a306c21f4033800a16e443b80150bf614dc02a865917c2007c4ee800b013e1b844df89bb0506147c01986f5001a154c02c85ef13d2148c294864913a2140425c801d00f20d4407c86d313bd00ce00285b910ee00542fd853700aa196428f8bdd17c2007c005810f13a627743708033020a277400a8005021e002c00f88770b7201545f085fb0a6e2f7432c851f0066013402b804f13a6279c0e98283013e1b844e08003137226f44df89bb0cce1834305876700b627144ef81f702aa03bc38487e10fbe1b4c4f489d10fde144c0cf80b30d5e1a6c14a84cb0d820ae403a8455059e0b1c1668145009210fc04980c70176306c1d0811e8067279c2fd853710ee16e44e986e10ed2034c01980b481a7034c3b486e10f1201ac3de84b909fe140435585d9029227142b081098b2e0302026c0050b7221dc00a85fb0a6e015432c851f17ba2f8400f800b021e274c4ee86e1009a0416082803382b2055401941058dc2274c43b89e70bf6036c1d1853703a60a0c2dc809f1382000c4dc89bd137e26ec333860d016a1e2403580df13d2))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x1fac25c80210d8a1ef43e489df06b203e2014c9d30df227844f282650a6e08cc37f89d9045e1c1c05182b505a20fac16580290bee271407d802b061e033406583c9078e04f408c816c80531be44f089e504ca1bfc4ec822f0e0e028c15a83eb0a6e08cc38286f5005200d41878bd90792277c1d583b113d21c2430b807c806b14dc34f848d138a123c5d685610abe177406440298df2278437f89d9045e1c1c05182b507d614dc4f282330dea0c4c0108bd9079214044ef83ab09ae27a42a9807c8033005429b80050b72002c4f289dd137e26ec307860d13ce006437186cf0dbe1b6c26889df13ae278409c83af050608c415f845507d60b6400f826917b205640b1816913a62714247850900ea02fc01189db17da198c337819b0d0e04ec295869b0c3d008e00089bf0bb2148c26e401f93ca277c1d785370b720c4c18789c5091e17dc2b085090bba030403a80bf016500664f380150a6e002c4f2800513ba199c306823300c6007400f828304620994014801910c627a41d583cd07d60afc04080550536277c26c86c08033007c4f38023005200d40518015000a007400589e504ca277414180630a6e16e44df89bb00322e7c26485ed091e141432c865b138a148c311861d061e187c4e5807b0de610b44ec832d0821006600f89e7004600a401a80a3002a001400e800b13ca099411889dd0506018c29b82330cce18344e985eb0996131c00c85e50bee13944e2830f02d60fac15f808100aa00fe36389de8033274c00e89e504ca08c44f385370b722f7432d81d300320c3c0b5842d08b20f741f58411023e020403582e913be1c24369883f0099006629b89d313ce074c2dc848d138a123c5d685610abe176408480b100d6006201ac015000a007400589e504ca08c44ee828300c614dc11985b90cce183401a82b5061e0fac4e283cd091e17dc1d783ab076213fc4ef89e90d86131c431869b006500a600a8005003a002c4f2801f04ca008c4f3806313ba14dc11985b9137e26ec037874d0df61d1437883cd07b600fc02484c90bda141401486590a46187a024c015000a00744ee853713ca08cc2dc89bf137617ac2658045138a00ac18783b3009101162478044807f00744f282650a6e08cc03783cd07d610b437b89d90e8a1d3400782310506279c2dc86670c1a028c4cd898904c60b043df80e713be1b0c02a883f02f6063436089d30cca13ac5cf401f80460054002801d13ce002c03189dd0a6e279411985b9137e26ec306860b13c22c0c007806f0dfa1bec37b86f110fe2764116803300560c3c1e783db07c6007c01e805900fe0c5c2f6851313b617ac38b84f313be19ec1308250803f002c4f289e100de00544f3806313ba14dc11983cf07b610b4002887f160616e44df89bb003e274c5f48b9f099217b44e5848f0a0a18741d985250cca274431a8512806714dc34f848d137e26ec4e2848f0bee2dec4a4855f0a021774060853d0a4a17bc01f4023802a001400e89e70016018c4ee853713ca08cc2dc86670c1a0c4c0108b9f13a617ac26580230506146c132807b07b60f741ef83eb006600d415f808100a2028c4ef8b9100aa218c39a86c70d8601d427283b117da074c321864b023e27440608145076602dc058856680ab277c4f286a10012199c30689e905360eac3f586c28067131c265853700422e7c189801d13ca08cc2dc89bf13761d343a286f1006601144e2802b04da012603f89d10a2617bc04484990482139429a40458a6e16e424689bf137617dc5d6824117ba148c289402393ba0054005853700422e7c2f584c70626001400e89e700c6279411985b90002123435089bf1376270c4f08b030046003c03786f70de221fc01e83cf00b227141ed85e5005609b403f89d10a2617bc24c85310cba00c424d8579010616a200ec9d70d32007201ac00b178201ea019c0210a36028c14189e713a605ec18985b913ca1a7c35080090cce1834007803500de1d343a2899b1312264c1e78779085a0f741f585f71306104408f80870f1225f44ef86c30f82159c3f5879b0181008e4ee8015001614dc0108b9f0bd6131c4e9831313c21bf437b86f1003e2762010c3130d3e1a84248848f0ef1007e4f380150016018c4ee853713ca08cc4f0806f079e10b45f489cb006a08b41ee83db08b2001443f800f160616e44e08003137226f40bd84110f12012c18e832b0f82046c00f85ed0bee17ac4e284cb01f600ac06681250046146200fc87f0a6e16e435186a1018a27a401080f10f5a1c7c21d400b800a00544ee86670c161b8408789d30016007c01989d50146054c02a87cb10ce1acc35780490746019c16882cb05a60b64114805700d205dc0be89cb0f0a20d402285ff138a03ec01581af02361f243e284b3180e02ac2c3404593aa028c12189d1016608a437083a30506219c3e5880f100609941d8804513d2065414a8017157a1e8c3e240458dc20e8c3e588671006099440787050dea027c4df89bb0f36204c41d88390f921f1428984bd0956011404481da80d308a44ea81b1035a065408d80ff01ee27a413389ca80af2774002800b003e00cc4ea80a300aa199c30586e10f961acc357810f13a6012403382d102a605ec15d805680cf1b841d1828310ce1f2c04f86670c1a019c1f38081057227a413289df0536200c02dc4e50d81) (ReplayFast.packedGroup 6 0x183c333860d0c16057c0278b89003a0f6427486b10072274c2638029014608c4132801700a60f841f58243056e274409c80b313be0a5c14a86c113d2135c42a806d0f36144c409864d1095014e00e89e50d3e1234333860d079a0f1c1d783ab07620c4c0f8830f13be27a44e286bf091e16dc272831109b2252429e80c10f36099a00bc01d13ca0994051815f001e14e4037886d0eb60f3415383e108b20f8c1f482430452274400b89e90e2a1e6c4ef8053062607c43cb40538e2a27940af80a304862744059806f0a72007413282310d4200240e78055039a140402985d10fd1005e12189d10452065400b88470362018c3e040538146090c4e880b310da08c44df89bb0e221c843cd85131026193442789af032a094402981ae80ab01d435d80be8053278429c8028809f002c4f2815f003200144ee86670c161b8c36786df0db613444ef89d713c21ab409c83af014608c402e82b707d60f3201cc0150a6e00142dc800b13ca057c00c89dd0cce182c5c4801d07b213a435889d310de131c01480a304620994027804d07b60fac15b813900aa00e44bc805680ab277c333860d0bca1394363805480af14dc014813910de00742dc89e502be00e44e280fb0056032c1d980a513a2272c0598627052a0b9c4f4403993be14dc4df89bb0c1e123c5bb850100aa135c0368038809b279413284c7079a01841d783ab07620c4c18789df13d201343948032809f00744f2826510de274c29b85b902be1a7c246800f00de266c3ad83cd08b20f6c1f1804f06260c3c3de89c50f0a123c2fb853d0abd013e00e899313362794037800f04ca21bc2dc815f0d3e1a8402785f7138a1de407d802b01961ef40528056809f0a9c43785370b7226fc4dd804f13be1c5438987170e1a27a44ed85530a260654332843b0c6a0d444e8404f803a264c4c482310a6e265c0218501005a123c025c2510766055a021c001137e01d45cc40299702278200cc00b13ca243448c8005002a227c4ee88df0c1e234c33388dd0c1a233c30588cd0032232c4ea815f117a00a437186cf0dbe1b6c26886a711ca238c4ef88d113ae23c44f08899120a04e41d78283014608c447682bf120e23a416883eb05b2090c1148bd9079a22cc4e88313061e0c0c059804b11ea22a44e288ff017e23f42478075113a010c48989e70dfe01a43cb88d7097a12cc337850911b617c42f388b913a622ec0bb817d021a22c44e588c3116a1e1413388f90f8a16242c3891713d220842b68557032a244445688a7118a2212021c9c5091e27541cc840913a6272c2a285f10abd00a600589e5003227540af800513ba270400186670c16007401486f90d6e1c1c37f870513c21abc4ec80a30462099426483e713a60b4422a83eb05aa090c4e880b30096010c42a8829104e20844f4819507560a5400b81b1035e0f341e48abd087e05c40bb804f073a0e5417d831905ba0cd4201833307fa07e4106404393ca27540af824313a208a4021831303e201a43e2806382ee015e3c289ca809702cc4f080a302361e8c3cd89e907562e92021c9e502be0f245ec83ab0762277c4f487090f36204c326884e80530054002801d0016279400c89d502be27744f3806300520a0c051823104ca010c15a82d107d6090c2048229079a0f1c4e889cb075e0eac1d8831303e20c3c4f4804d138a1e6c34d848f07361c2c28b84c716f617aa021c01d13ca099411889d501460a0c4f3815f0d4200244df89bb0cce1834037874d0df61d1437883cd07c210b41f58243081208a413189d11396277c02680b30d82136426b87eb17ca144c3cd856b0c9a212c2d186031032128420d87890b1100a600a800b13ce018c002801d13ca00644ea815f13ba270400189b90d4226f400486670c162784007853900de1bf437d86f70de22764116802902f605cc0c0817f0306274c26486af0086178c2e385f1138a03ec015830f079e0f8422c83db07c60fa406683b3017602f44e880b300961d4c43089e90fd606540d78097009a09840e7829d03da2c5421f404d8cce183436189de8097274405989e100de14e400e804b13be0a7c13081cf04a2092424880750a0d012e4e889cb0b6627844df89bb13921c6438b89e90a2606542b588470b1a12842d24043939616cc4e989d913ce00744f289d502be270400189b9137a00244df89bb138613fc282802d095a123c4e280fb061e0f3c1f0842d07b60f9406580cd0766152c05c89d10b9a16342c385d30ad61e2428985c1083602240978c1f035d00a64f289e100de003c4f389d502be00a41e683e1085a06c45f48411032a046c4e5878913d2010c43085b30f8101263c489e1001e012c3e0402993ca278403789d502be09840f789df079e27241f0846913d1006600589e5000a00544ee853700321be438386ff13c2276411780290dc61b3c36f84d113be275c04083eb05b2007c5ec8bef02b205a44e98621175d00a64ee80190df2278437f89d9045e001443787050dea1c1c35b80150a6e16e400589e5137e26ec333860b0466007435782650996132401480490bca17dc27289c500560c3c02683db07d601fc15f80810a26056c02a404d93ca199c30683c917de0ec435f89de809300744f0886f0a6e16e44f286a1001226fc4dd86670c1a2ebc02c865b001a20c42a989e90a4618f432483ab0a02))) ((.seq (ReplayFast.packedGroup 6 0x2dc36080e504b607d4128401793aa16e443c85370bf6196428f8bdd17c226fc4dd800313c2027c23b847308c227a43218bcd03ee274434d800b138a055400987691006201435587d900ca13fc25c87be802700744e2802b04b6183430583b303e60de402081cf04a2073434c8252801711cc23b8879091e1d9c0b385010d7a2012001c9d50b72196428f86f1160e01644f484611605000608789d3000e001443c801d13ba199c305815300021f2c11c87070dfe1bd438280290d5e276404f80a30912121423789e9000617a42ff84e5003e271407d801104b6052c168800b0b5a16cc4e889cb032205dc2fd81b48017028c12d814b0586271401580fb00161da4009814f01421e5a009c13904b626fc4dd84ab0d3219bc4ed81cf03d600ec4e8879b073e1682008c6670c1a00fa005c9c50056028c0a9825b02960b2c16983b300a627444e580b30f36094434c8c108007028c5e3880310121d9c3b487d9138a277c015825b02960b2c169804a8003043c4e98153000e001443c801d13ba279c0bd847908f6118c4f089e90a721bdc4ec80030002017c2d685b70b6627444e289cb016e00ac01780a5139a0342000c9dd000a005400e800710f2043c4e9815313ce11e423d846313d2278429c86f713b2000c37d86f1001e1d4c005828d0e36276c0e789bf13761c84289822d0e46272437e8475002617fc4e280fb00021da407087bf0f3a1e6c4e8803b016e085c11080e4800317fc4e280fb0bd22774002801d000e21e408789d302a6279c23c847b08c627a44f0853913b2000c146800f0ea61c6c4ed81cf045a1c8c0bd86670c16006400081bd043e13cc35787fd01c200443df4013803a276c0e789d9045a27a44f3817b02a6005c3e786ab09fe141424780750086271401185e101f620143b48019037a107410f84131032213c08d80118f3a06d4023821680072784146800f0ea61c6c4ed81cf045a1c8c3c4832d139616cc0248c290f661e743cd89c50ed2274401583b30076087c10b4001803e271401580fb01161c6c4ed81cf0002276411687210e46003c4f3817b02a6270400189b9137a00640de8151043e035407180eb03e6004c012864d0f36009c00d8c150b4e1d940c8803b016e07a40da821d038e025c04d81f9010a023c048823f0daa0042012c0fb0116276c4e08001137226f44dd89d1032200ec05b81b5042e087425180e9012e026c3ce834903f212fc2b780850f8216145ef401b805603ec04589db039e2764116800f13ce05ec0a989c1000626e44de879b004e30542d38765032200ec05b81e9036a08740a281c70035007e4e280010d42270c0414019938a00ac1d980cd13a202f4326879b004e169a00bc08b003a276c0e789d9045a279c0bd81531382000c4dc89bd100620243b287670ed21f7442087db107a271402180fb0056140425284b7002e06f40a8821f03e607a40e38019032200ec05b81b5043a051400dc097013607e40398c1c803300744e880270049005e3b389c50ed20ecc0a68aa2801727644f3847b13c214e423189e908f2054c43c85b90bf606ac01b80c500360cb44e54007800a00544ee86670c16002c4f28019002e27542dc8537000e1b8c36786df0db613444ef89d713c21ab409c83af04620174018886f0fa2274c0ac83cd07b60f8c1f483eb003e0adc0288251016627441d9848f0bee142432d8075004500c64eb89e10462277c09c89d50b721a7c004860f0c1a182c4f387d70bda00c422c83e307d20fac00f82b7057e014413f825113b2276c34a8681094212bc34380750f32066a018c9d50bda27944ef83af0a6e0f341e8816306262714247855f0a12172403a80230cc5001e00a801713aa14dc00285b90032002c4f289dd0c1e199c306860b171208cc00e83d90d6613a4358886f0052132c263804d08b20f6c1ee83e307d20fac003803313be00c401a83ab076227a435f806d09ca016201ac9df003a279401482650462131c26589d50a6e1a8400486670c1a00d42f284e50d7e1b1c3f5403593aa21bc4e985b91382000c4dc89bd0c1e2ebc32d80590c5a189c415808d00da1cac393811f024a272c05689e9056e0afc4ed80af0202040c140819f0132021421f843b05c20c641a582dc8063277c333860d00b600c2019c01d13ca099411889d313aa14dc09c83af01020adc0288035138a0c3c019403593aa21bc29b85b9091e17dc280865b00621aec2ec80428067275443785b9138a0ecc02989d113961e1431380950cba09fc32185ef0c8a20cc4f48815087d00c64ea886f13a614dc2dc869f091a26fc4dd860f0cce2ebc5ee865b0c5a189c411811f139614f437780a50a2600d42f789c50c7a00840608566800f00744f2802904ca131c26589d510de274c29b82330b7226fc4dd800f00de1d6c018800713be1c5c38680450a262714015807e806327542dc853710de003c3ad803913d227940378029003a0c4c0f8830f182e1ef44e2803301e220ac06e400793aa21bc29b800f0eb6007411885b9009e17dc27989c500560ecc03f89d1016609444d68031000e014c4e587850c4e20ca029c0a5023900c64ea848d137e26ec2f785130cba14c4313882b0062126c4d581a4809f08c44ea853700b21c3c4ed81cf00aa0734280403993aa26fc4dd8164802f006400589e5000a00544ee89bf1376) (ReplayFast.packedGroup 5 0x4ee86670c160054002800700021b8437186cf0dbe1b6c26889e513be275c4f083af04621214239847f08ce121c4ea89e713d216e400186ad00ba1f444e98159001217dc4e2802b061e0f2c1ed83e3009500264ea85370b7226fc4dd860f0cce196432d862b1056208c5e6863f0dde211402187c500421422001c9d50a6e27a44eb89df13ca1a8400489bf13761bd438281d7001a19742fe85e50bda17dc31388250aa61fa44e989c513962134015830f00a61cdc0f980d88003001c002801513ba199c305801d00022e2435986b113a6131c00189e507b213a400b815910e200a44ea847f04e6119c2dc853713d2002c2fb84e5138a0044015830f075e0f2c1ed83b300a627444e586430b75002e4ea85370b7226fc4dd860f0cce196432d800d1056208c31f806d0dde211402187c500421402001c9bf1376183c33388790f96279c001809f08f611cc23089d513d216e429b85fb17c22f743218bcd03ee274400589c502aa003c3b48805108220e4377400f803a2714015825b04da004c0f988410e5a20144ed876504a1000e4f0800f157d000600a8005003a001c4ee848d137e26ec333860b0002279400b89d50b7214dc44082330006279c37c86b70e0e1bfc37a870500521abc4ec823104e6119c26489e913a600340eb85e50bee13cc272865d138a004431388250aa600ac1878139075e272c029802f043e0b2c0f9849b057a011c00c87370a56276c25f869904a100664f486a10012213442587e90f3a1e6460280708007005c4ea88810a6e16e400e89bf137611cc22e89e1160627a437d86f70de2000c390803d13b22f342f68513138a19744e9802b061e0d9a00bc475090a00a44f34001802a001400e800713ba1a8400486670c1a043c43c89d3000227542dc85370bf62f8432c851f002e279c3e586f50052149c0eb88310aa601642f7809f139627a4291863d0a5219244e880ed08ce11ac2808bc71006202425c802d091e1da41dc87c100f227143f383550076))))))))))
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
def cut : Nat := 0x8000000000200000000000000001000000080000000000000
private def rows0 : List C6Projection.Row := [((.pin 0 0), 0x2),
((.pin 0 1), 0x82),
((.pin 12 0), 0x1a),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 0), 0x10),
((.pin 7 1), 0x90),
((.low 1 [2, 3, 5, 9, 17, 33]), 0x2041081101201401802003),
((.up 2 [1, 4, 34]), 0x8a02402803),
((.up 2 [1, 6, 10]), 0x2a03402803),
((.up 2 [1, 10, 18]), 0x4a05402803),
((.low 2 [4, 6, 10, 18, 34, 66]), 0x2082102202402803004005),
((.low 3 [4, 7, 11, 19, 35, 67]), 0x20c2182302602c03804007),
((.up 4 [3, 8, 12]), 0x3204404807),
((.up 4 [3, 8, 36]), 0x9204404807),
((.up 4 [2, 8, 12]), 0x3204404805),
((.up 4 [2, 8, 20]), 0x5204404805),
((.up 4 [2, 8, 36]), 0x9204404805),
((.up 4 [8, 12, 20]), 0x5206408809),
((.up 4 [8, 12, 36]), 0x9206408809),
((.up 4 [8, 20, 36]), 0x920a408809),
((.cycle [4, 8, 68, 72]), 0x12222408809),
((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.cycle [6, 8, 70, 72]), 0x1222340880d),
((.up 7 [8, 3, 23]), 0x5e04407807),
((.up 7 [8, 3, 39]), 0x9e04407807),
((.up 7 [8, 15, 23]), 0x5e07c0880f),
((.up 7 [8, 15, 39]), 0x9e07c0880f),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.low 7 [5, 3, 15, 23, 39, 71]), 0x21c2382702e03c03c05006),
((.cycle [7, 8, 71, 72]), 0x12223c0880f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.endpt 6 0), 0x87903),
((.up 8 [7, 6, 72]), 0x1220440780d),
((.up 8 [7, 4, 72]), 0x12204407809),
((.up 8 [7, 16, 72]), 0x1220840880f),
((.up 8 [7, 24, 72]), 0x1220c40880f),
((.up 8 [6, 4, 72]), 0x12204406809),
((.up 8 [6, 16, 72]), 0x1220840880d),
((.up 8 [6, 24, 72]), 0x1220c40880d),
((.up 8 [4, 16, 72]), 0x12208408809),
((.up 8 [4, 24, 72]), 0x1220c408809),
((.up 8 [4, 40, 72]), 0x12214408809),
((.up 8 [16, 24, 72]), 0x1220c410811),
((.up 8 [16, 40, 72]), 0x12214410811),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x2201401802002203806008),
((.cycle [8, 16, 72, 80]), 0x14224410811),
((.cycle [8, 24, 72, 88]), 0x16224418811),
((.cycle [8, 40, 72, 104]), 0x1a224428811),
((.up 10 [12, 14, 26]), 0x6a0740c815),
((.up 10 [12, 2, 26]), 0x6a0640a805),
((.up 10 [12, 26, 74]), 0x12a0d40c815),
((.low 10 [9, 14, 2, 26, 42, 74]), 0x4504a03403805409004),
((.endpt 9 0), 0x8a903),
((.up 11 [12, 15, 27]), 0x7c0c817),
((.up 11 [12, 27, 43]), 0x15c0c817),
((.up 11 [12, 27, 75]), 0x25c0c817),
((.up 11 [3, 27, 43]), 0x15c0b807),
((.up 11 [27, 43, 75]), 0x25c2b817),
((.up 12 [11, 10, 76]), 0x640b815),
((.up 12 [10, 16, 76]), 0x840c815),
((.up 12 [28, 44, 76]), 0x1641c819),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x2301601c0200320580a008),
((.up 13 [14, 15, 77]), 0x13607c0e81b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 13 [14, 29, 77]), 0x1360ec0e81b),
((.up 13 [14, 45, 77]), 0x13616c0e81b),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x2341681d01e03806c0900a),
((.cycle [13, 14, 77, 78]), 0x13a26c0e81b),
((.cycle [13, 15, 77, 79]), 0x13e26c0f81b),
((.cycle [13, 29, 77, 93]), 0x17626c1d81b),
((.cycle [13, 45, 77, 109]), 0x1b626c2d81b),
((.endpt 12 0), 0x8d903),
((.up 14 [13, 10, 6]), 0x3a06c0a80d),
((.low 14 [16, 10, 6, 30, 46, 78]), 0x2382702e03c0400740a00c),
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
((.up 18 [22, 26, 2]), 0x6a0b412805),
((.up 18 [22, 26, 50]), 0xca0d416825),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.low 18 [17, 22, 26, 2, 50, 82]), 0x2482903203405809411004),
((.endpt 17 0), 0x92903),
((.up 19 [20, 23, 27]), 0xbc14827),
((.up 19 [20, 27, 3]), 0xa413807),
((.up 19 [20, 27, 51]), 0x19c14827),
((.up 19 [20, 27, 83]), 0x29c14827),
((.up 19 [23, 27, 51]), 0x19c17827)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.up 19 [23, 27, 83]), 0x29c17827),
((.up 19 [27, 3, 51]), 0x19c13807),
((.up 19 [27, 51, 83]), 0x29c33827),
((.up 20 [19, 18, 24]), 0x620a413825),
((.up 20 [18, 52, 84]), 0x1521a414825),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.low 20 [19, 18, 24, 4, 52, 84]), 0x2502a03403005209812008),
((.low 20 [19, 18, 24, 28, 4, 84]), 0x2502a01c03005209812008),
((.low 20 [19, 18, 24, 28, 4, 52]), 0x2501a01c03005209812008),
((.endpt 19 2), 0x94907),
((.endpt 19 11), 0x94919),
((.low 21 [23, 17, 29, 5, 53, 85]), 0x2542a83503a05c0ac1100a),
((.low 21 [22, 17, 29, 5, 53, 85]), 0x2542a83503a0580ac1100a),
((.endpt 20 12), 0x9591b),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.endpt 21 19), 0x96929),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 31, 7, 55, 87]), 0x25c2b83703e0600bc1500e),
((.low 23 [24, 21, 19, 31, 7, 87]), 0x25c2b81f03005e0a81300e),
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
((.up 24 [32, 8, 56]), 0xe210418811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 25 [26, 27, 29]), 0xec1a833),
((.up 25 [26, 27, 57]), 0x1cc1a833),
((.up 25 [26, 27, 89]), 0x2cc1a833),
((.cycle [25, 26, 27, 28]), 0xe41a833),
((.up 26 [25, 30, 18]), 0x7a0d419825),
((.up 26 [25, 30, 10]), 0x7a0d419815),
((.up 26 [25, 30, 58]), 0xea0f41a833),
((.up 26 [25, 18, 10]), 0x6a0cc12815),
((.up 26 [25, 18, 58]), 0xea0d419825),
((.up 26 [28, 30, 18]), 0x7a0e41a825),
((.up 26 [28, 30, 58]), 0xea0f41c835),
((.up 26 [28, 18, 58]), 0xea0e41a825),
((.up 26 [30, 18, 58]), 0xea0f41a825),
((.up 26 [30, 10, 58]), 0xea0f41a815),
((.up 26 [18, 10, 58]), 0xea0d412815),
((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014),
((.low 26 [25, 30, 18, 10, 58, 90]), 0x2682d03a03c06a0c812014),
((.low 26 [25, 28, 18, 10, 58, 90]), 0x2682d03a03806a0c812014),
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014),
((.cycle [26, 30, 58, 62]), 0xfa1d41e835),
((.endpt 25 19), 0x9a929),
((.endpt 25 21), 0x9a92d),
((.up 27 [28, 19, 59]), 0x1dc1c827),
((.up 27 [25, 31, 19]), 0xfc19827),
((.up 27 [25, 31, 11]), 0xfc19817),
((.up 27 [25, 31, 59]), 0x1dc1f833),
((.up 27 [25, 31, 91]), 0x2dc1f833),
((.up 27 [25, 19, 59]), 0x1dc19827),
((.up 27 [25, 11, 91]), 0x2dc19817),
((.up 27 [31, 19, 11]), 0xfc13817),
((.up 27 [31, 19, 59]), 0x1dc1f827),
((.up 27 [31, 11, 91]), 0x2dc1f817)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.up 27 [31, 59, 91]), 0x2dc3b83f),
((.low 27 [25, 31, 19, 11, 59, 91]), 0x4d85b07607c0c813016),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x4d85b07607c0e013016),
((.low 27 [28, 25, 31, 11, 59, 91]), 0x4d85b07607c0e019016),
((.low 27 [28, 25, 31, 19, 11, 91]), 0x4d85b03e0700c813016),
((.low 27 [28, 25, 31, 19, 11, 59]), 0x4d83b03e0700c813016),
((.cycle [27, 31, 59, 63]), 0x1fc3b83f),
((.endpt 26 11), 0x9b919),
((.endpt 26 19), 0x9b929),
((.up 28 [27, 26, 32]), 0x1041c835),
((.up 28 [27, 26, 20]), 0xe41a829),
((.up 28 [27, 26, 12]), 0xe41a819),
((.up 28 [27, 26, 60]), 0x1e41c835),
((.up 28 [27, 26, 92]), 0x2e41c835),
((.up 28 [27, 32, 12]), 0x1041c819),
((.up 28 [27, 32, 60]), 0x1e420839),
((.up 28 [27, 20, 12]), 0xe414819),
((.up 28 [27, 20, 60]), 0x1e41c829),
((.up 28 [27, 12, 60]), 0x1e41c819),
((.up 28 [27, 12, 92]), 0x2e41c819),
((.up 28 [27, 60, 92]), 0x2e43c839),
((.up 28 [26, 20, 60]), 0xf20e41a829),
((.up 28 [32, 20, 60]), 0xf21041c829),
((.up 29 [31, 13, 61]), 0xf60fc1d81b),
((.up 30 [29, 32, 26]), 0x820f41d835),
((.up 30 [29, 32, 62]), 0xfa1041e83b),
((.up 30 [29, 26, 62]), 0xfa0f41d835),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 14]), 0x820f41a81d),
((.up 30 [32, 26, 62]), 0xfa1041e835),
((.up 30 [32, 26, 94]), 0x17a1041e835),
((.up 30 [32, 22, 62]), 0xfa1041e82d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.up 30 [32, 14, 62]), 0xfa1041e81d),
((.up 30 [32, 62, 94]), 0x17a1f42083d),
((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [26, 14, 62]), 0xfa0f41a81d),
((.up 30 [26, 62, 94]), 0x17a1f41e835),
((.cycle [30, 32, 62, 64]), 0x1021f42083d),
((.cycle [30, 32, 94, 96]), 0x1822f42083d),
((.up 31 [32, 29, 27]), 0x1041f83b),
((.up 31 [32, 27, 23]), 0x1041f82f),
((.up 31 [32, 27, 15]), 0x1041f81f),
((.up 31 [32, 27, 63]), 0x1fc2083f),
((.up 31 [32, 27, 95]), 0x2fc2083f),
((.up 31 [32, 23, 63]), 0xfe1041f82f),
((.up 31 [27, 23, 63]), 0x1fc1f82f),
((.up 31 [27, 15, 63]), 0x1fc1f81f),
((.up 31 [27, 63, 95]), 0x2fc3f83f),
((.cycle [31, 32, 95, 96]), 0x1822fc2083f),
((.up 32 [31, 30, 96]), 0x1821041f83d),
((.up 32 [31, 16, 96]), 0x1821041f821),
((.up 32 [31, 64, 96]), 0x1822042083f),
((.up 32 [30, 16, 96]), 0x1821041e821),
((.up 32 [24, 64, 96]), 0x18220420831),
((.low 32 [30, 28, 24, 16, 64, 96]), 0x280300400410780e018020),
((.low 32 [31, 28, 24, 16, 64, 96]), 0x2803004004107c0e018020),
((.low 32 [31, 30, 28, 16, 64, 96]), 0x2803004004107c0f01c020),
((.low 32 [31, 30, 28, 24, 64, 96]), 0x2803004004107c0f01c030),
((.low 32 [31, 30, 28, 24, 16, 96]), 0x2803002083e0780e018020),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x2802002083e0780e018020),
((.endpt 31 7), 0xa0911),
((.endpt 31 11), 0xa0919),
((.endpt 31 19), 0xa0929),
((.endpt 31 21), 0xa092d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.endpt 31 25), 0xa0935),
((.endpt 31 26), 0xa0937),
((.up 34 [36, 38, 50]), 0xca13424845),
((.up 34 [36, 38, 2]), 0x9a12422805),
((.up 34 [36, 50, 2]), 0xca12422805),
((.low 34 [33, 36, 42, 50, 2, 98]), 0x5106206409011421004),
((.endpt 33 12), 0xa291b),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 51]), 0xce13c24847),
((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [36, 43, 51]), 0xce15c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.up 35 [36, 51, 3]), 0xce12423807),
((.cycle [35, 36, 43, 44]), 0xb215c24847),
((.up 36 [35, 34, 44]), 0xb212423845),
((.up 36 [35, 44, 52]), 0xd216424847),
((.up 36 [34, 44, 52]), 0xd216424845),
((.up 36 [44, 52, 100]), 0x1921a42c849),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x290320340580a012422008),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x290320340580a012423008),
((.low 36 [35, 34, 40, 52, 4, 100]), 0x2903203405009211822008),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x2903202c05009211822008),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x2901a02c05009211822008),
((.cycle [36, 44, 52, 60]), 0xf21a42c849),
((.endpt 35 11), 0xa4919),
((.endpt 35 19), 0xa4929),
((.endpt 35 22), 0xa492f),
((.endpt 35 31), 0xa4941),
((.up 37 [38, 39, 45]), 0xb613c2684b),
((.up 37 [38, 39, 53]), 0xd613c2684b),
((.low 37 [39, 33, 45, 53, 5, 101]), 0x2943283505a09c12c2100a),
((.low 37 [38, 33, 45, 53, 5, 101]), 0x2943283505a09812c2100a)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.endpt 36 12), 0xa591b),
((.up 38 [37, 34, 54]), 0xda13425845),
((.up 38 [37, 34, 6]), 0x9a12c2280d),
((.up 38 [34, 46, 54]), 0xda17426845),
((.up 38 [46, 54, 6]), 0xda1742680d),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.low 38 [37, 40, 46, 54, 6, 102]), 0x2983303605c0a01342500c),
((.up 39 [37, 35, 47]), 0xbe13c25847),
((.up 39 [37, 47, 7]), 0xbe13c2580f),
((.up 39 [35, 47, 55]), 0xde17c27847),
((.up 39 [47, 55, 7]), 0xde17c2780f),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 47, 55, 7, 103]), 0x29c3383705e0a013c2500e),
((.low 39 [40, 37, 35, 55, 7, 103]), 0x29c3383705009e1282300e),
((.low 39 [40, 37, 35, 47, 7, 103]), 0x29c3382f05009e1282300e),
((.endpt 38 19), 0xa7929),
((.endpt 38 22), 0xa792f),
((.endpt 38 31), 0xa7941),
((.endpt 38 35), 0xa7949),
((.up 40 [39, 36, 8]), 0xa213c24811),
((.up 40 [39, 48, 8]), 0xc214427811),
((.up 40 [39, 56, 8]), 0xe214427811),
((.up 40 [38, 36, 8]), 0xa213424811),
((.up 40 [38, 48, 8]), 0xc214426811),
((.up 40 [36, 48, 8]), 0xc214424811),
((.up 40 [36, 56, 8]), 0xe214424811),
((.up 40 [48, 56, 8]), 0xe218428811),
((.low 41 [42, 45, 33, 57, 9, 105]), 0x548690720b414c21012),
((.endpt 40 0), 0xa9903),
((.endpt 40 12), 0xa991b),
((.endpt 40 20), 0xa992b),
((.up 43 [44, 59, 11]), 0xee1642b817)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 43 [44, 59, 107]), 0x1ae1dc2c857),
((.up 43 [35, 59, 107]), 0x1ae1dc2b847),
((.up 43 [35, 11, 107]), 0x1ae15c23817),
((.low 43 [41, 47, 35, 59, 11, 107]), 0x2ac3583b05e0ae14823016),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.low 43 [44, 41, 47, 35, 59, 11]), 0x2ac1d82f0580ae14823016),
((.cycle [43, 44, 47, 48]), 0xc217c2c857),
((.endpt 42 11), 0xab919),
((.endpt 42 21), 0xab92d),
((.endpt 42 25), 0xab935),
((.endpt 42 31), 0xab941),
((.endpt 42 35), 0xab949),
((.up 44 [43, 48, 36]), 0xc21642b849),
((.up 44 [43, 48, 60]), 0xf21842c857),
((.up 44 [43, 48, 12]), 0xc21642b819),
((.up 44 [43, 36, 60]), 0xf21642b849),
((.up 44 [43, 36, 12]), 0xb215c24819),
((.up 44 [48, 36, 60]), 0xf21842c849),
((.up 44 [48, 36, 12]), 0xc216424819),
((.up 44 [48, 60, 12]), 0xf21842c819),
((.up 44 [48, 60, 108]), 0x1b21e430859),
((.up 44 [36, 60, 12]), 0xf216424819),
((.low 44 [42, 48, 36, 60, 12, 108]), 0x5606c0780c016424018),
((.low 44 [43, 42, 48, 60, 12, 108]), 0x5606c0780c01642b018),
((.cycle [44, 48, 60, 64]), 0x1021e430859),
((.endpt 43 12), 0xac91b),
((.up 45 [46, 47, 13]), 0xbe1742d81b),
((.up 45 [41, 61, 13]), 0xf616c2981b),
((.up 45 [37, 61, 13]), 0xf616c2581b),
((.up 46 [45, 38, 62]), 0xfa1742d84d),
((.up 46 [48, 38, 62]), 0xfa1842e84d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.up 46 [48, 38, 14]), 0xc21742681d),
((.up 46 [48, 38, 110]), 0x1ba1842e84d),
((.up 46 [48, 62, 14]), 0xfa1842e81d),
((.up 46 [48, 62, 110]), 0x1ba1f43085d),
((.up 46 [38, 62, 14]), 0xfa1742681d),
((.up 46 [38, 62, 110]), 0x1ba1f42e84d),
((.cycle [46, 48, 62, 64]), 0x1021f43085d),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 63]), 0xfe1842f857),
((.up 47 [48, 43, 111]), 0x1be1842f857),
((.up 47 [48, 39, 63]), 0xfe1842f84f),
((.up 47 [48, 39, 111]), 0x1be1842f84f),
((.up 47 [48, 63, 15]), 0xfe1842f81f),
((.up 47 [48, 63, 111]), 0x1be1fc3085f),
((.up 47 [43, 39, 63]), 0xfe17c2b84f),
((.up 47 [43, 39, 111]), 0x1be17c2b84f),
((.up 47 [43, 63, 111]), 0x1be1fc2f857),
((.up 47 [39, 63, 111]), 0x1be1fc2f84f),
((.cycle [47, 48, 63, 64]), 0x1021fc3085f),
((.cycle [47, 48, 111, 112]), 0x1c237c3085f),
((.up 48 [47, 46, 112]), 0x1c21842f85d),
((.up 48 [47, 44, 16]), 0xc217c2c821),
((.up 48 [47, 44, 112]), 0x1c21842f859),
((.up 48 [46, 44, 112]), 0x1c21842e859),
((.up 48 [46, 16, 112]), 0x1c21842e821),
((.up 48 [44, 16, 112]), 0x1c21842c821),
((.low 48 [46, 44, 40, 64, 16, 112]), 0x2c0380400610b816028020),
((.low 48 [47, 44, 40, 64, 16, 112]), 0x2c0380400610bc16028020),
((.low 48 [47, 46, 40, 64, 16, 112]), 0x2c0380400610bc17028020),
((.low 48 [47, 46, 44, 64, 16, 112]), 0x2c0380400610bc1702c020),
((.low 48 [47, 46, 44, 40, 16, 112]), 0x2c03803085e0b816028020),
((.low 48 [47, 46, 44, 40, 64, 112]), 0x2c0380400610bc1702c050)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.low 48 [47, 46, 44, 40, 64, 16]), 0x2c02003085e0b816028020),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919),
((.endpt 47 13), 0xb091d),
((.endpt 47 14), 0xb091f),
((.endpt 47 19), 0xb0929),
((.endpt 47 25), 0xb0935),
((.endpt 47 26), 0xb0937),
((.endpt 47 31), 0xb0941),
((.endpt 47 35), 0xb0949),
((.endpt 47 37), 0xb094d),
((.endpt 47 38), 0xb094f),
((.endpt 47 42), 0xb0957),
((.up 49 [53, 57, 113]), 0x1c61cc35863),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c8350660c818c21022),
((.endpt 48 0), 0xb1903),
((.endpt 48 12), 0xb191b),
((.endpt 48 40), 0xb1953),
((.up 50 [49, 54, 58]), 0xea1b432863),
((.up 50 [49, 54, 34]), 0xda19431845),
((.up 50 [49, 54, 18]), 0xda19431825),
((.up 50 [49, 58, 18]), 0xea19431825),
((.up 50 [49, 34, 18]), 0xca18c22825),
((.low 50 [52, 54, 58, 34, 18, 114]), 0x2c83903a06c0d019422024),
((.up 51 [49, 55, 19]), 0xde19c31827),
((.up 51 [49, 35, 19]), 0xce18c23827),
((.low 51 [52, 55, 59, 35, 19, 115]), 0x2cc3983b06e0d019c23026),
((.endpt 50 2), 0xb3907),
((.up 52 [51, 56, 36]), 0xe21a433849),
((.up 52 [51, 60, 36]), 0xf21a433849),
((.up 52 [51, 36, 20]), 0xd219c24829),
((.up 52 [50, 56, 36]), 0xe21a432849)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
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
((.up 53 [54, 55, 49]), 0xde1b435863),
((.up 53 [55, 49, 61]), 0xf61bc35863),
((.up 53 [49, 61, 37]), 0xf61ac3184b),
((.up 54 [53, 62, 38]), 0xfa1b43584d),
((.up 54 [56, 62, 38]), 0xfa1c43684d),
((.up 54 [56, 62, 22]), 0xfa1c43682d),
((.up 54 [56, 62, 118]), 0x1da1f43886d),
((.up 54 [56, 38, 22]), 0xe21b42682d),
((.up 54 [56, 38, 118]), 0x1da1c43684d),
((.up 54 [56, 22, 118]), 0x1da1c43682d),
((.up 54 [50, 62, 38]), 0xfa1b43284d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.up 54 [38, 22, 118]), 0x1da1b42682d),
((.low 54 [53, 56, 50, 62, 22, 118]), 0x2d83b03e0700da1a83202c),
((.endpt 53 48), 0xb6963),
((.up 55 [56, 53, 39]), 0xe21bc3584f),
((.up 55 [56, 51, 63]), 0xfe1c437867),
((.up 55 [56, 51, 39]), 0xe21bc3384f),
((.up 55 [56, 63, 39]), 0xfe1c43784f),
((.up 55 [56, 63, 23]), 0xfe1c43782f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.up 55 [56, 63, 119]), 0x1de1fc3886f),
((.up 55 [56, 39, 23]), 0xe21bc2782f),
((.up 55 [56, 39, 119]), 0x1de1c43784f),
((.up 55 [53, 63, 39]), 0xfe1bc3584f),
((.up 55 [53, 39, 23]), 0xde1ac2782f),
((.up 55 [51, 63, 39]), 0xfe1bc3384f),
((.up 55 [51, 63, 23]), 0xfe1bc3382f),
((.up 55 [51, 39, 23]), 0xde19c2782f),
((.up 55 [63, 39, 23]), 0xfe1bc2782f),
((.up 55 [63, 39, 119]), 0x1de1fc3784f),
((.up 55 [63, 23, 119]), 0x1de1fc3782f),
((.cycle [55, 56, 63, 64]), 0x1021fc3886f),
((.cycle [55, 56, 119, 120]), 0x1e23bc3886f),
((.up 56 [55, 54, 24]), 0xe21bc36831),
((.up 56 [54, 52, 120]), 0x1e21c436869),
((.up 56 [52, 24, 120]), 0x1e21c434831),
((.low 56 [54, 52, 64, 40, 24, 120]), 0x2e03c0400710d81a028030),
((.low 56 [55, 52, 64, 40, 24, 120]), 0x2e03c0400710dc1a028030),
((.low 56 [55, 54, 64, 40, 24, 120]), 0x2e03c0400710dc1b028030),
((.low 56 [55, 54, 52, 40, 24, 120]), 0x2e03c03886e0d81a028030),
((.low 56 [55, 54, 52, 64, 40, 120]), 0x2e03c0400710dc1b034050),
((.low 56 [55, 54, 52, 64, 40, 24]), 0x2e02003886e0d81a028030),
((.endpt 55 1), 0xb8905),
((.endpt 55 2), 0xb8907),
((.endpt 55 7), 0xb8911),
((.endpt 55 11), 0xb8919),
((.endpt 55 13), 0xb891d),
((.endpt 55 14), 0xb891f),
((.endpt 55 19), 0xb8929),
((.endpt 55 21), 0xb892d),
((.endpt 55 22), 0xb892f),
((.endpt 55 25), 0xb8935)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.endpt 55 26), 0xb8937),
((.endpt 55 31), 0xb8941),
((.endpt 55 35), 0xb8949),
((.endpt 55 37), 0xb894d),
((.endpt 55 38), 0xb894f),
((.endpt 55 42), 0xb8957),
((.endpt 55 47), 0xb8961),
((.endpt 55 49), 0xb8965),
((.endpt 55 50), 0xb8967),
((.up 57 [61, 49, 41]), 0xf61cc31853),
((.up 58 [57, 60, 26]), 0xf21d439835),
((.up 58 [57, 62, 26]), 0xfa1d439835),
((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 62, 122]), 0x1ea1f43c875),
((.up 58 [60, 50, 26]), 0xf21d432835),
((.up 58 [60, 26, 122]), 0x1ea1e43a835),
((.up 58 [62, 50, 26]), 0xfa1d432835),
((.up 58 [62, 26, 122]), 0x1ea1f43a835),
((.cycle [58, 60, 62, 64]), 0x1021f43c875),
((.up 59 [60, 57, 27]), 0x1e43b873),
((.up 59 [60, 63, 43]), 0xfe1e43b857),
((.up 59 [60, 63, 27]), 0x1fc3c877),
((.up 59 [60, 51, 27]), 0x1e43b867),
((.up 59 [60, 43, 27]), 0x1e43b857),
((.up 59 [60, 27, 123]), 0x3dc3c877),
((.up 59 [57, 63, 27]), 0x1fc3b873),
((.up 59 [63, 51, 27]), 0x1fc3b867),
((.up 59 [63, 43, 27]), 0x1fc3b857),
((.up 59 [63, 27, 123]), 0x3dc3f877),
((.up 59 [51, 43, 27]), 0x1dc33857),
((.up 59 [43, 27, 123]), 0x3dc3b857),
((.up 60 [58, 44, 124]), 0x1f21e43a859)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.up 60 [64, 52, 124]), 0x1f22043c869),
((.up 60 [52, 44, 124]), 0x1f21e434859),
((.up 60 [44, 28, 124]), 0x1f21e42c839),
((.low 60 [58, 64, 52, 44, 28, 124]), 0x2f03e0400790e81a02c038),
((.low 60 [59, 64, 52, 44, 28, 124]), 0x2f03e0400790ec1a02c038),
((.low 60 [59, 58, 52, 44, 28, 124]), 0x2f03e03c8760e81a02c038),
((.low 60 [59, 58, 64, 44, 28, 124]), 0x2f03e0400790ec1d02c038),
((.low 60 [59, 58, 64, 52, 28, 124]), 0x2f03e0400790ec1d034038),
((.low 60 [59, 58, 64, 52, 44, 124]), 0x2f03e0400790ec1d034058),
((.low 60 [59, 58, 64, 52, 44, 28]), 0x2f02003c8760e81a02c038),
((.endpt 59 7), 0xbc911),
((.endpt 59 11), 0xbc919),
((.endpt 59 14), 0xbc91f),
((.endpt 59 19), 0xbc929),
((.endpt 59 25), 0xbc935),
((.endpt 59 26), 0xbc937),
((.endpt 59 31), 0xbc941),
((.endpt 59 35), 0xbc949),
((.endpt 59 37), 0xbc94d),
((.endpt 59 38), 0xbc94f),
((.endpt 59 42), 0xbc957),
((.endpt 59 47), 0xbc961),
((.endpt 59 55), 0xbc971),
((.up 61 [62, 63, 57]), 0xfe1f43d873),
((.up 61 [62, 63, 53]), 0xfe1f43d86b),
((.up 61 [62, 63, 45]), 0xfe1f43d85b),
((.up 61 [62, 63, 29]), 0xfe1f43d83b),
((.up 61 [62, 63, 125]), 0x1f61fc3e87b),
((.up 61 [62, 45, 125]), 0x1f61f43d85b),
((.low 61 [63, 57, 53, 45, 29, 125]), 0x2f43e83f07b0e41a82d03a),
((.low 61 [62, 57, 53, 45, 29, 125]), 0x2f43e83e07b0e41a82d03a),
((.endpt 60 12), 0xbd91b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.endpt 60 40), 0xbd953),
((.endpt 60 48), 0xbd963),
((.up 62 [61, 58, 54]), 0xfa1ec3a86d),
((.up 62 [61, 58, 30]), 0xfa1ec3a83d),
((.up 62 [61, 54, 46]), 0xfa1ec3685d),
((.up 62 [61, 54, 30]), 0xfa1ec3683d),
((.up 62 [61, 46, 30]), 0xfa1ec2e83d),
((.up 62 [54, 30, 126]), 0x1fa1f43683d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x2f83f04007d0e81b02e03c),
((.low 62 [61, 58, 54, 46, 30, 126]), 0x2f83f03e87a0e81b02e03c),
((.low 62 [61, 64, 54, 46, 30, 126]), 0x2f83f04007d0f41b02e03c),
((.low 62 [61, 64, 58, 46, 30, 126]), 0x2f83f04007d0f41d02e03c),
((.low 62 [61, 64, 58, 54, 30, 126]), 0x2f83f04007d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x2f83f04007d0f41d03605c),
((.endpt 61 19), 0xbe929),
((.endpt 61 25), 0xbe935),
((.endpt 61 26), 0xbe937),
((.endpt 61 31), 0xbe941),
((.endpt 61 35), 0xbe949),
((.endpt 61 37), 0xbe94d),
((.endpt 61 47), 0xbe961),
((.endpt 61 55), 0xbe971),
((.endpt 61 59), 0xbe979),
((.up 63 [61, 59, 55]), 0xfe1ec3b86f),
((.up 63 [61, 59, 47]), 0xfe1ec3b85f),
((.up 63 [61, 55, 47]), 0xfe1ec3785f),
((.up 63 [61, 55, 127]), 0x1fe1fc3d86f),
((.up 63 [61, 47, 31]), 0xfe1ec2f83f),
((.up 63 [61, 47, 127]), 0x1fe1fc3d85f),
((.low 63 [64, 59, 55, 47, 31, 127]), 0x2fc3f84007f0ec1b82f03e),
((.low 63 [64, 61, 55, 47, 31, 127]), 0x2fc3f84007f0f41b82f03e),
((.low 63 [64, 61, 59, 47, 31, 127]), 0x2fc3f84007f0f41d82f03e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.low 63 [64, 61, 59, 55, 31, 127]), 0x2fc3f84007f0f41d83703e),
((.low 63 [64, 61, 59, 55, 47, 127]), 0x2fc3f84007f0f41d83705e),
((.endpt 62 11), 0xbf919),
((.endpt 62 19), 0xbf929),
((.endpt 62 25), 0xbf935),
((.endpt 62 26), 0xbf937),
((.endpt 62 31), 0xbf941),
((.endpt 62 35), 0xbf949),
((.endpt 62 38), 0xbf94f),
((.endpt 62 42), 0xbf957),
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
((.up 64 [60, 56, 48]), 0x1021e438861)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.up 64 [60, 56, 32]), 0x1021e438841),
((.up 64 [60, 56, 128]), 0x2022043c871),
((.up 64 [60, 48, 32]), 0x1021e430841),
((.up 64 [60, 48, 128]), 0x2022043c861),
((.up 64 [56, 48, 32]), 0x1021c430841),
((.up 64 [56, 48, 128]), 0x20220438861),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803),
((.up 68 [72, 76, 84]), 0x2a448889),
((.up 68 [72, 76, 100]), 0x32448889),
((.up 68 [72, 84, 100]), 0x1922a448889),
((.up 70 [72, 78, 86]), 0x15a2744888d),
((.up 70 [72, 86, 102]), 0x19a2b44888d),
((.low 70 [69, 66, 78, 86, 102, 6]), 0x3305609c11a2284200c),
((.up 71 [72, 79, 87]), 0x15e27c4888f),
((.up 71 [72, 79, 103]), 0x19e27c4888f),
((.up 71 [72, 87, 103]), 0x19e2bc4888f),
((.low 71 [69, 67, 79, 87, 103, 7]), 0x3385709e11e2284300e),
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
((.up 72 [80, 104, 8]), 0x1a228448811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.up 72 [88, 104, 8]), 0x1a22c448811),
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
((.up 75 [76, 107, 11]), 0x35c4b817),
((.low 75 [73, 79, 67, 91, 107, 11]), 0x3585b09e12e24843016),
((.cycle [75, 91, 107, 123]), 0x1ee35c5b897),
((.up 76 [75, 74, 80]), 0x2844b895),
((.up 76 [75, 74, 68]), 0x25c4a889),
((.up 76 [75, 74, 92]), 0x2e44b895),
((.up 76 [75, 74, 12]), 0x25c4a819),
((.up 76 [75, 80, 12]), 0x2844b819),
((.up 76 [75, 68, 92]), 0x2e44b889),
((.up 76 [75, 68, 12]), 0x25c44819),
((.up 76 [75, 92, 12]), 0x2e44b819),
((.up 76 [74, 80, 12]), 0x2844a819),
((.up 76 [74, 68, 92]), 0x2e44a889),
((.up 76 [74, 68, 12]), 0x25444819),
((.up 76 [74, 92, 12]), 0x2e44a819),
((.up 76 [80, 108, 12]), 0x36450819),
((.up 76 [68, 108, 12]), 0x36444819),
((.up 76 [92, 108, 12]), 0x3645c819),
((.low 76 [74, 80, 68, 92, 108, 12]), 0x6c0b814025044018)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.low 76 [75, 80, 68, 92, 108, 12]), 0x6c0b814025844018),
((.low 76 [75, 74, 68, 92, 108, 12]), 0x6c0b812c25044018),
((.low 76 [75, 74, 80, 92, 108, 12]), 0x6c0b81402584a018),
((.low 76 [75, 74, 80, 68, 108, 12]), 0x6c0a012c25044018),
((.low 76 [75, 74, 80, 68, 92, 12]), 0x5c0a012c25044018),
((.low 76 [75, 74, 80, 68, 92, 108]), 0x6c0b81402584a088),
((.up 77 [78, 79, 13]), 0x13e2744d81b),
((.up 77 [78, 93, 13]), 0x1762744d81b),
((.up 77 [78, 109, 13]), 0x1b62744d81b),
((.up 77 [79, 93, 13]), 0x17627c4d81b),
((.up 77 [79, 109, 13]), 0x1b627c4d81b),
((.up 77 [93, 109, 13]), 0x1b62ec4d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x3685d09e13826c4908a),
((.up 78 [77, 80, 74]), 0x1422744d895),
((.up 78 [77, 80, 110]), 0x1ba2844e89b),
((.up 78 [77, 74, 70]), 0x13a26c4a88d),
((.up 78 [77, 74, 94]), 0x17a2744d895),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.low 78 [80, 74, 70, 94, 110, 14]), 0x3705e0a013a2504601c),
((.up 79 [77, 75, 71]), 0x13e26c4b88f),
((.up 79 [77, 75, 95]), 0x17e27c4d897),
((.up 79 [77, 75, 111]), 0x1be27c4d897),
((.up 79 [77, 71, 95]), 0x17e27c4d88f),
((.up 79 [77, 71, 111]), 0x1be27c4d88f),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b),
((.low 79 [80, 75, 71, 95, 111, 15]), 0x3785f0a013e2584701e),
((.up 80 [79, 76, 72]), 0x2844f891),
((.up 80 [79, 72, 96]), 0x1822844f891),
((.up 80 [78, 72, 96]), 0x1822844e891),
((.up 80 [76, 72, 96]), 0x30450891),
((.up 80 [76, 72, 112]), 0x38450891)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.up 80 [72, 96, 112]), 0x1c230450891),
((.up 81 [82, 65, 113]), 0x1c629451883),
((.up 82 [84, 86, 90]), 0x16a2b4548a5),
((.up 82 [84, 86, 18]), 0x15a2a452825),
((.up 82 [84, 90, 18]), 0x16a2a452825),
((.up 82 [86, 90, 18]), 0x16a2b452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x3905a0ac14a28842024),
((.low 82 [81, 84, 90, 66, 114, 18]), 0x3905a0a814a28842024),
((.up 83 [84, 87, 19]), 0x15e2a453827),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x3985b0ae14e28843026),
((.low 83 [84, 81, 91, 67, 115, 19]), 0x3985b0a814e28843026),
((.up 84 [83, 82, 92]), 0x1722a4538a5),
((.up 84 [83, 82, 116]), 0x1d22a4538a5),
((.up 84 [92, 116, 20]), 0x1d22e454829),
((.up 84 [68, 116, 20]), 0x1d22a444829),
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 92, 68, 116, 20]), 0x3a05c0a914c29044028),
((.low 84 [83, 82, 88, 92, 116, 20]), 0x3a05c0b015229852028),
((.low 84 [83, 82, 88, 92, 68, 20]), 0x2e0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 116]), 0x3a05c0b015229852088),
((.up 85 [86, 87, 93]), 0x1762bc568ab),
((.up 85 [86, 87, 21]), 0x15e2b45582b),
((.up 85 [86, 93, 21]), 0x1762b45582b),
((.up 85 [87, 93, 21]), 0x1762bc5582b),
((.low 85 [86, 81, 93, 69, 117, 21]), 0x3a85d0ac1562884502a),
((.up 86 [85, 82, 94]), 0x17a2b4558a5),
((.up 86 [85, 82, 118]), 0x1da2b4558a5),
((.up 86 [85, 94, 70]), 0x17a2b45588d),
((.up 86 [85, 94, 118]), 0x1da2f4568ab),
((.up 86 [82, 94, 70]), 0x17a2b45288d),
((.up 86 [82, 94, 118]), 0x1da2f4568a5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.up 86 [82, 70, 118]), 0x1da2b45288d),
((.up 86 [94, 70, 118]), 0x1da2f45688d),
((.up 86 [70, 118, 22]), 0x1da2b44682d),
((.low 86 [88, 82, 94, 70, 118, 22]), 0x3b05e0b015a2904602c),
((.low 86 [85, 88, 94, 70, 118, 22]), 0x3b05e0b015a2a84602c),
((.low 86 [85, 88, 82, 70, 118, 22]), 0x3b0580ad1542904602c),
((.low 86 [85, 88, 82, 94, 70, 22]), 0x2f0580ad1542904602c),
((.up 87 [85, 83, 95]), 0x17e2bc558a7),
((.up 87 [85, 95, 119]), 0x1de2fc578ab),
((.up 87 [85, 95, 23]), 0x17e2bc5582f),
((.up 87 [83, 95, 71]), 0x17e2bc5388f),
((.up 87 [83, 95, 119]), 0x1de2fc578a7),
((.up 87 [83, 95, 23]), 0x17e2bc5382f),
((.up 87 [83, 71, 119]), 0x1de2bc5388f),
((.up 87 [95, 71, 119]), 0x1de2fc5788f),
((.up 87 [95, 119, 23]), 0x1de2fc5782f),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x3b85f0b015e2984702e),
((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e),
((.low 87 [88, 85, 83, 71, 119, 23]), 0x3b8580af1542984702e),
((.low 87 [88, 85, 83, 95, 119, 23]), 0x3b85f0b015e2a85302e),
((.low 87 [88, 85, 83, 95, 71, 23]), 0x2f8580af1542984702e),
((.cycle [87, 88, 95, 96]), 0x1822fc588af),
((.up 88 [87, 86, 72]), 0x1622bc56891),
((.up 88 [87, 84, 72]), 0x1622bc54891),
((.up 88 [87, 96, 72]), 0x1822c457891),
((.up 88 [87, 72, 120]), 0x1e22c457891),
((.up 88 [86, 84, 72]), 0x1622b454891),
((.up 88 [86, 96, 72]), 0x1822c456891),
((.up 88 [86, 72, 120]), 0x1e22c456891),
((.up 88 [84, 96, 72]), 0x1822c454891),
((.up 88 [84, 72, 120]), 0x1e22c454891),
((.up 88 [96, 72, 120]), 0x1e230458891)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.low 89 [91, 93, 81, 73, 121, 25]), 0x3c85d0b616628849032),
((.low 89 [90, 91, 81, 73, 121, 25]), 0x3c85b0b416628849032),
((.low 89 [90, 91, 93, 81, 73, 121]), 0x3c85d0b61682cc51092),
((.up 90 [92, 82, 122]), 0x1ea2e45a8a5),
((.up 90 [94, 82, 122]), 0x1ea2f45a8a5),
((.low 90 [89, 92, 94, 82, 122, 26]), 0x3d05e0b816a2c852034),
((.low 90 [89, 92, 94, 82, 74, 26]), 0x2f05c0b51642904a034),
((.cycle [90, 92, 94, 96]), 0x1822f45c8b5),
((.up 91 [92, 123, 27]), 0x3dc5c8b7),
((.up 91 [89, 75, 27]), 0x2dc59897),
((.up 91 [89, 123, 27]), 0x3dc5b8b3),
((.up 91 [95, 83, 27]), 0x2fc5b8a7),
((.up 91 [95, 75, 27]), 0x2fc5b897),
((.up 91 [95, 123, 27]), 0x3dc5f8b7),
((.up 91 [83, 75, 27]), 0x2dc53897),
((.up 91 [83, 123, 27]), 0x3dc5b8a7),
((.up 91 [75, 123, 27]), 0x3dc5b897),
((.up 92 [91, 90, 76]), 0x2e45b8b5),
((.up 92 [91, 96, 76]), 0x3045c8b7),
((.up 92 [91, 84, 76]), 0x2e45b8a9),
((.up 92 [91, 76, 124]), 0x3e45c8b7),
((.up 92 [90, 96, 84]), 0x1822e45a8a9),
((.up 92 [90, 96, 76]), 0x3045c8b5),
((.up 92 [90, 96, 124]), 0x1f23045c8b5),
((.up 92 [90, 84, 76]), 0x2e45a8a9),
((.up 92 [90, 84, 124]), 0x1f22e45a8a9),
((.up 92 [90, 76, 124]), 0x3e45c8b5),
((.up 92 [96, 84, 76]), 0x3045c8a9),
((.up 92 [96, 84, 124]), 0x1f23045c8a9),
((.up 92 [96, 76, 124]), 0x3e4608b9),
((.up 92 [96, 76, 28]), 0x3045c839),
((.up 92 [84, 76, 124]), 0x3e45c8a9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.up 92 [76, 124, 28]), 0x3e45c839),
((.up 93 [94, 95, 77]), 0x17e2f45d89b),
((.up 93 [94, 89, 77]), 0x17a2ec5989b),
((.up 93 [94, 85, 77]), 0x17a2ec5589b),
((.up 93 [94, 77, 125]), 0x1f62f45d89b),
((.up 93 [95, 85, 77]), 0x17e2ec5589b),
((.up 93 [95, 77, 125]), 0x1f62fc5d89b),
((.up 93 [85, 77, 125]), 0x1f62ec5589b),
((.low 93 [94, 95, 89, 85, 125, 29]), 0x3e85f0bc1762c85503a),
((.up 94 [93, 96, 90]), 0x1822f45d8b5),
((.up 94 [93, 96, 86]), 0x1822f45d8ad),
((.up 94 [93, 96, 126]), 0x1fa3045e8bb),
((.up 94 [93, 96, 30]), 0x1822f45d83d),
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
((.low 94 [93, 90, 86, 78, 126, 30]), 0x3f05e8ba1682b04e03c),
((.low 94 [93, 96, 90, 78, 126, 30]), 0x3f0600bd1742d04e03c),
((.up 95 [96, 93, 91]), 0x1822fc5d8b7),
((.up 95 [96, 93, 87]), 0x1822fc5d8af),
((.up 95 [96, 93, 127]), 0x1fe3045f8bb),
((.up 95 [96, 93, 31]), 0x1822fc5d83f),
((.up 95 [96, 91, 87]), 0x1822fc5b8af),
((.up 95 [96, 91, 79]), 0x1822fc5b89f),
((.up 95 [96, 91, 127]), 0x1fe3045f8b7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.up 95 [96, 87, 79]), 0x1822fc5789f),
((.up 95 [96, 87, 127]), 0x1fe3045f8af),
((.up 95 [96, 87, 31]), 0x1822fc5783f),
((.up 95 [96, 79, 127]), 0x1fe3045f89f),
((.up 95 [96, 79, 31]), 0x1822fc4f83f),
((.up 95 [96, 127, 31]), 0x1fe3045f83f),
((.up 95 [93, 87, 127]), 0x1fe2fc5d8af),
((.up 95 [87, 79, 127]), 0x1fe2fc5789f),
((.low 95 [93, 91, 87, 79, 127, 31]), 0x3f85f8ba16c2b84f03e),
((.cycle [95, 96, 127, 128]), 0x2023fc608bf),
((.up 96 [95, 94, 128]), 0x2023045f8bd),
((.up 96 [95, 128, 32]), 0x2023045f841),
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
((.up 100 [116, 68, 36]), 0x1d232444849),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a0680c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x360680c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x3a06c0d019231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x3a06c0d019231862088),
((.low 102 [101, 98, 110, 118, 70, 38]), 0x3b06e0cd1943104604c),
((.low 102 [101, 104, 98, 118, 70, 38]), 0x3b0680cd1943104604c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.low 102 [101, 104, 98, 110, 70, 38]), 0x370680cd1943104604c),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x3b06e0d019a3286204c),
((.low 103 [101, 99, 111, 119, 71, 39]), 0x3b86f0cf1943184704e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x378680cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x3b86f0d019e3286304e),
((.low 103 [104, 101, 99, 111, 119, 71]), 0x3b86f0d019e3286308e),
((.cycle [103, 104, 119, 120]), 0x1e23bc688cf),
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
((.up 105 [106, 107, 109]), 0x1b635c6a8d3),
((.up 106 [108, 110, 122]), 0x1ea3746c8d5),
((.up 106 [108, 122, 74]), 0x1ea3646a895),
((.up 106 [110, 122, 74]), 0x1ea3746a895),
((.low 106 [105, 110, 98, 122, 74, 42]), 0x7a0dc1aa34862094),
((.low 106 [105, 108, 98, 122, 74, 42]), 0x7a0d81aa34862094),
((.low 106 [105, 108, 110, 98, 74, 42]), 0x6e0d81aa34862094),
((.low 106 [105, 108, 110, 98, 122, 42]), 0x7a0dc1b0354690c4),
((.cycle [106, 108, 110, 112]), 0x1c23746c8d5),
((.cycle [106, 110, 122, 126]), 0x1fa3d46e8d5),
((.up 107 [111, 123, 75]), 0x1ee37c6b897),
((.up 107 [111, 75, 43]), 0x1be35c4b857),
((.up 107 [123, 75, 43]), 0x1ee35c4b857),
((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.low 107 [108, 105, 111, 99, 123, 75]), 0x3d86f0d81ae34863096),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 112]), 0x1c23646b8d5),
((.up 108 [107, 106, 100]), 0x1b235c6a8c9),
((.up 108 [107, 106, 124]), 0x1f23646b8d5),
((.up 108 [107, 106, 76]), 0x3646b8d5),
((.up 108 [107, 106, 44]), 0x1b235c6a859),
((.up 108 [107, 100, 124]), 0x1f23646b8c9),
((.up 108 [107, 124, 76]), 0x3e46c8d7),
((.up 108 [106, 112, 100]), 0x1c23646a8c9),
((.up 108 [106, 112, 124]), 0x1f23846c8d5),
((.up 108 [106, 112, 76]), 0x3846c8d5),
((.up 108 [106, 100, 124]), 0x1f23646a8c9),
((.up 108 [106, 100, 76]), 0x3646a8c9),
((.up 108 [106, 124, 76]), 0x3e46c8d5),
((.up 108 [106, 76, 44]), 0x3646a859),
((.up 108 [112, 100, 76]), 0x3846c8c9),
((.up 108 [100, 124, 76]), 0x3e46c8c9),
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
((.up 110 [106, 102, 126]), 0x1fa3746a8cd)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.up 110 [106, 102, 78]), 0x1ba3546689d),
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
((.up 111 [112, 107, 47]), 0x1c237c6b85f),
((.up 111 [112, 103, 127]), 0x1fe3846f8cf),
((.up 111 [112, 103, 79]), 0x1c237c6789f),
((.up 111 [112, 103, 47]), 0x1c237c6785f),
((.up 111 [112, 127, 79]), 0x1fe3846f89f),
((.up 111 [112, 127, 47]), 0x1fe3846f85f),
((.up 111 [112, 79, 47]), 0x1c237c4f85f),
((.up 111 [109, 107, 103]), 0x1be36c6b8cf),
((.up 111 [109, 107, 127]), 0x1fe37c6d8d7),
((.up 111 [109, 107, 47]), 0x1be36c6b85f),
((.up 111 [109, 103, 127]), 0x1fe37c6d8cf),
((.up 111 [107, 103, 127]), 0x1fe37c6b8cf),
((.up 111 [107, 103, 79]), 0x1be35c6789f),
((.up 111 [107, 127, 79]), 0x1fe37c6b89f),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f),
((.up 111 [103, 127, 79]), 0x1fe37c6789f),
((.up 111 [103, 127, 47]), 0x1fe37c6785f),
((.low 111 [112, 109, 103, 127, 79, 47]), 0x3f8700df1b43384f05e),
((.low 111 [112, 109, 107, 127, 79, 47]), 0x3f8700df1b43584f05e),
((.up 112 [111, 110, 104]), 0x1c237c6e8d1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.up 112 [111, 110, 128]), 0x2023846f8dd),
((.up 112 [111, 110, 80]), 0x1c237c6e8a1),
((.up 112 [111, 110, 48]), 0x1c237c6e861),
((.up 112 [111, 104, 48]), 0x1c237c68861),
((.up 112 [110, 104, 128]), 0x2023846e8d1),
((.up 112 [110, 104, 48]), 0x1c237468861),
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
((.up 116 [120, 100, 84]), 0x1e23a4648a9),
((.up 116 [120, 100, 52]), 0x1e23a464869),
((.up 116 [120, 84, 52]), 0x1e23a454869),
((.up 116 [124, 100, 84]), 0x1f23a4648a9),
((.up 116 [124, 100, 52]), 0x1f23a464869),
((.up 116 [124, 84, 52]), 0x1f23a454869),
((.up 116 [100, 84, 52]), 0x1d232454869),
((.low 116 [115, 114, 124, 100, 84, 52]), 0x3e0748e61c832054068),
((.low 116 [115, 114, 120, 100, 84, 52]), 0x3c0748e61c832054068),
((.low 116 [115, 114, 120, 124, 84, 52]), 0x3e0780e91cc39054068),
((.low 116 [115, 114, 120, 124, 100, 52]), 0x3e0780e91cc39064068)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.up 117 [118, 113, 85]), 0x1da3ac718ab),
((.up 118 [120, 126, 102]), 0x1fa3c4768cd),
((.up 118 [120, 126, 86]), 0x1fa3c4768ad),
((.up 118 [120, 102, 86]), 0x1e23b4668ad),
((.up 118 [120, 102, 54]), 0x1e23b46686d),
((.up 118 [120, 86, 54]), 0x1e23b45686d),
((.up 118 [126, 102, 54]), 0x1fa3b46686d),
((.up 118 [126, 86, 54]), 0x1fa3b45686d),
((.low 118 [117, 114, 126, 102, 86, 54]), 0x3f0768ea1c83305606c),
((.low 118 [117, 120, 114, 126, 86, 54]), 0x3f0780ed1d43905606c),
((.low 118 [117, 120, 114, 126, 102, 54]), 0x3f0780ed1d43906606c),
((.cycle [118, 120, 126, 128]), 0x2023f4788ed),
((.up 119 [120, 127, 103]), 0x1fe3c4778cf),
((.up 119 [120, 127, 87]), 0x1fe3c4778af),
((.up 119 [120, 127, 55]), 0x1fe3c47786f),
((.up 119 [120, 103, 87]), 0x1e23bc678af),
((.up 119 [120, 103, 55]), 0x1e23bc6786f),
((.up 119 [120, 87, 55]), 0x1e23bc5786f),
((.up 119 [127, 103, 87]), 0x1fe3bc678af),
((.up 119 [127, 103, 55]), 0x1fe3bc6786f),
((.up 119 [127, 87, 55]), 0x1fe3bc5786f),
((.up 119 [103, 87, 55]), 0x1de33c5786f),
((.low 119 [117, 115, 127, 103, 87, 55]), 0x3f8778ea1cc3385706e),
((.low 119 [120, 117, 115, 127, 87, 55]), 0x3f8780ef1d43985706e),
((.low 119 [120, 117, 115, 127, 103, 55]), 0x3f8780ef1d43986706e),
((.cycle [119, 120, 127, 128]), 0x2023fc788ef),
((.up 120 [119, 116, 128]), 0x2023c4778e9),
((.up 120 [119, 116, 104]), 0x1e23bc748d1),
((.up 120 [119, 116, 56]), 0x1e23bc74871),
((.up 120 [118, 116, 56]), 0x1e23b474871),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x400788ec1d034058070),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x400788ee1d034058070)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.low 120 [119, 118, 128, 104, 88, 56]), 0x400788ee1d834058070),
((.low 120 [119, 118, 116, 104, 88, 56]), 0x3c4770ec1d034058070),
((.low 120 [119, 118, 116, 128, 88, 56]), 0x400788ee1d83a058070),
((.low 120 [119, 118, 116, 128, 104, 56]), 0x400788ee1d83a068070),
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
((.up 123 [124, 127, 59]), 0x1fe3e47b877),
((.up 123 [124, 107, 91]), 0x1f23dc6b8b7),
((.up 123 [124, 107, 59]), 0x1f23dc6b877),
((.up 123 [127, 107, 91]), 0x1fe3dc6b8b7),
((.up 123 [127, 107, 59]), 0x1fe3dc6b877),
((.low 123 [121, 127, 115, 107, 91, 59]), 0x3f87b8f21cc3585b076),
((.low 123 [124, 121, 115, 107, 91, 59]), 0x3e07b8f21cc3585b076),
((.low 123 [124, 121, 127, 115, 91, 59]), 0x3f87c0f71e43985b076),
((.up 124 [123, 122, 128]), 0x2023e47b8f5),
((.up 124 [123, 122, 116]), 0x1f23dc7a8e9),
((.up 124 [123, 122, 60]), 0x1f23dc7a879),
((.up 124 [123, 128, 116]), 0x2023e47b8e9),
((.up 124 [123, 128, 60]), 0x2023e47b879),
((.up 124 [123, 116, 60]), 0x1f23dc74879),
((.up 124 [122, 128, 116]), 0x2023e47a8e9),
((.up 124 [122, 128, 60]), 0x2023e47a879),
((.up 124 [122, 116, 92]), 0x1f23d4748b9),
((.up 124 [122, 116, 60]), 0x1f23d474879)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows32 : List C6Projection.Row := [((.up 124 [122, 92, 60]), 0x1f23d45c879),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x4007c8f41d03605c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x4007c8f61d03605c078),
((.low 124 [123, 122, 116, 108, 92, 60]), 0x3e47b0f41d03605c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x4007c8f61e83605c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x4007c8f61e83a05c078),
((.low 124 [123, 122, 128, 116, 108, 60]), 0x4007c8f61e83a06c078),
((.low 124 [123, 122, 128, 116, 108, 92]), 0x4007c8f61e83a06c0b8),
((.up 125 [126, 127, 109]), 0x1fe3f47d8db),
((.up 125 [126, 127, 93]), 0x1fe3f47d8bb),
((.up 125 [126, 109, 61]), 0x1fa3ec6d87b),
((.up 125 [127, 109, 61]), 0x1fe3ec6d87b),
((.up 125 [127, 93, 61]), 0x1fe3ec5d87b),
((.low 125 [126, 121, 117, 109, 93, 61]), 0x3f07d8f21d43685d07a),
((.low 125 [126, 127, 121, 117, 93, 61]), 0x3f87e0fb1e43a85d07a),
((.up 126 [125, 128, 122]), 0x2023f47d8f5),
((.up 126 [125, 128, 110]), 0x2023f47d8dd),
((.up 126 [125, 122, 94]), 0x1fa3ec7a8bd),
((.up 126 [125, 110, 94]), 0x1fa3ec6e8bd),
((.up 126 [128, 118, 110]), 0x2023f4768dd),
((.up 126 [128, 110, 62]), 0x2023f46e87d),
((.up 126 [122, 118, 94]), 0x1fa3d4768bd),
((.up 126 [122, 110, 62]), 0x1fa3d46e87d),
((.up 126 [122, 94, 62]), 0x1fa3d45e87d),
((.up 126 [118, 110, 94]), 0x1fa3b46e8bd),
((.low 126 [125, 128, 118, 110, 94, 62]), 0x4007e8fa1d83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0x4007e8fa1e83b05e07c),
((.up 127 [125, 123, 111]), 0x1fe3ec7b8df),
((.up 127 [125, 123, 95]), 0x1fe3ec7b8bf),
((.up 127 [125, 123, 63]), 0x1fe3ec7b87f),
((.up 127 [123, 119, 111]), 0x1fe3dc778df),
((.up 127 [123, 119, 95]), 0x1fe3dc778bf)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows32OK : C6Projection.checkRows cut rows32 = true := by decide +kernel
private def rows33 : List C6Projection.Row := [((.up 127 [123, 111, 95]), 0x1fe3dc6f8bf),
((.up 127 [123, 111, 63]), 0x1fe3dc6f87f),
((.up 127 [119, 111, 95]), 0x1fe3bc6f8bf),
((.up 127 [119, 111, 63]), 0x1fe3bc6f87f),
((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e),
((.low 127 [128, 125, 119, 111, 95, 63]), 0x4007f8fa1dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e),
((.low 127 [128, 125, 123, 119, 95, 63]), 0x4007f8fa1ec3b85f07e),
((.low 127 [128, 125, 123, 119, 111, 63]), 0x4007f8fa1ec3b86f07e),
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
((.up 128 [120, 112, 96]), 0x2023c4708c1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows33OK : C6Projection.checkRows cut rows33 = true := by decide +kernel
private def rows34 : List C6Projection.Row := [((.up 128 [120, 96, 64]), 0x2023c460881),
((.low 128 [127, 126, 124, 120, 112, 64]), 0x4047f0fc1f03c070080),
((.extra 17 [9, 10, 11, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a834c660cb194),
((.extra 18 [9, 10, 11, 17, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a8348660cb194),
((.extra 19 [9, 10, 11, 17, 18, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a6348660cb194),
((.extra 21 [9, 10, 11, 17, 18, 19, 20, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6a8d41a6348660cb194),
((.extra 35 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 37 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 38 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 42 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
((.extra 54 [9, 10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b0f41e03bc770ec1d63a8748e71cc394720e31c43806f8de1b836c6d0d91ae3586a8d41a6348660cb194),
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
((.dbl 22 0), 0xd782e),
((.dbl 24 0), 0xd9832),
((.dbl 24 1), 0xd98b2),
((.dbl 25 1), 0xda8b4),
((.dbl 26 1), 0xdb8b6),
((.dbl 27 0), 0xdc838),
((.dbl 27 1), 0xdc8b8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows34OK : C6Projection.checkRows cut rows34 = true := by decide +kernel
private def rows35 : List C6Projection.Row := [((.dbl 29 0), 0xde83c),
((.dbl 29 1), 0xde8bc),
((.dbl 30 0), 0xdf83e),
((.dbl 30 1), 0xdf8be),
((.dbl 31 0), 0xe0840),
((.dbl 31 1), 0xe08c0),
((.dbl 33 1), 0xe28c4),
((.dbl 34 1), 0xe38c6),
((.dbl 35 1), 0xe48c8),
((.dbl 36 1), 0xe58ca),
((.dbl 37 0), 0xe684c),
((.dbl 37 1), 0xe68cc),
((.dbl 38 0), 0xe784e),
((.dbl 38 1), 0xe78ce),
((.dbl 40 1), 0xe98d2),
((.dbl 41 0), 0x1d5),
((.dbl 42 0), 0xeb856),
((.dbl 42 1), 0xeb8d6),
((.dbl 43 0), 0xec858),
((.dbl 43 1), 0xec8d8),
((.dbl 45 0), 0xee85c),
((.dbl 45 1), 0xee8dc),
((.dbl 46 0), 0xef85e),
((.dbl 46 1), 0xef8de),
((.dbl 47 1), 0xf08e0),
((.dbl 51 0), 0xf4868),
((.dbl 51 1), 0xf48e8),
((.dbl 53 0), 0xf686c),
((.dbl 53 1), 0xf68ec),
((.dbl 54 0), 0xf786e),
((.dbl 54 1), 0xf78ee),
((.dbl 55 0), 0xf8870)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows35OK : C6Projection.checkRows cut rows35 = true := by decide +kernel
private def rows36 : List C6Projection.Row := [((.dbl 55 1), 0xf88f0),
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
((.dbl 62 1), 0xff8fe),
((.dbl 63 0), 0x100880),
((.nth 11 17 31), 0xc114a10412819),
((.nth 11 17 35), 0xc914a12412819),
((.nth 11 18 31), 0xc114e10413819),
((.nth 11 19 26), 0x16e2a414819),
((.nth 11 19 47), 0xe115218414819),
((.nth 11 19 59), 0xf91521e414819),
((.nth 11 19 61), 0xfd1521f414819),
((.nth 11 21 35), 0xc915a12416819),
((.nth 11 24 42), 0xd716615c19819),
((.nth 11 25 35), 0xc916a1241a819),
((.nth 11 26 31), 0x1822dc20819),
((.nth 11 26 35), 0x1922dc24819),
((.nth 11 26 42), 0x1ae2dc2b819),
((.nth 11 26 47), 0x1c22dc30819),
((.nth 11 26 59), 0x1f22dc3c819),
((.nth 11 29 31), 0xc117a1041e819),
((.nth 11 29 42), 0xd717a15c1e819),
((.nth 11 29 59), 0xf917a1e41e819),
((.nth 11 30 47), 0xe117e1841f819)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows36OK : C6Projection.checkRows cut rows36 = true := by decide +kernel
private def rows37 : List C6Projection.Row := [((.nth 11 31 42), 0xd718215c20819),
((.nth 11 31 47), 0xe118218420819),
((.nth 11 31 51), 0xe91821a420819),
((.nth 11 31 54), 0xef1821bc20819),
((.nth 11 31 59), 0xf91821e420819),
((.nth 11 35 42), 0xd719215c24819),
((.nth 11 35 47), 0xe119218424819),
((.nth 11 35 61), 0xfd1921f424819),
((.nth 11 37 59), 0xf919a1e426819),
((.nth 11 38 42), 0xd719e15c27819),
((.nth 11 38 59), 0xf919e1e427819),
((.nth 11 42 46), 0xdf1ae17c2b819),
((.nth 11 42 47), 0xe11ae1842b819),
((.nth 11 42 51), 0xe91ae1a42b819),
((.nth 11 42 54), 0xef1ae1bc2b819),
((.nth 11 42 59), 0xf91ae1e42b819),
((.nth 11 42 60), 0xfb1ae1ec2b819),
((.nth 11 46 59), 0xf91be1e42f819),
((.nth 11 47 51), 0xe91c21a430819),
((.nth 11 47 53), 0xed1c21b430819),
((.nth 11 47 54), 0xef1c21bc30819),
((.nth 11 47 55), 0xf11c21c430819),
((.nth 11 47 59), 0xf91c21e430819),
((.nth 11 47 60), 0xfb1c21ec30819),
((.nth 11 47 61), 0xfd1c21f430819),
((.nth 11 47 62), 0xff1c21fc30819),
((.nth 11 47 63), 0x1011c220430819),
((.nth 11 53 59), 0xf91da1e436819),
((.nth 11 54 59), 0xf91de1e437819),
((.nth 11 55 59), 0xf91e21e438819),
((.nth 17 31 47), 0x708c114a18420825),
((.nth 17 47 55), 0x788e114a1c430825)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows37OK : C6Projection.checkRows cut rows37 = true := by decide +kernel
private def rows38 : List C6Projection.Row := [((.nth 18 31 55), 0x788c114e1c420827),
((.nth 19 31 47), 0x708c115218420829),
((.nth 20 31 60), 0x7d8c11561ec2082b),
((.nth 22 31 47), 0x708c115e1842082f),
((.nth 26 31 47), 0xe11822dc30841),
((.nth 26 31 55), 0xf11822dc38841),
((.nth 26 31 59), 0xf91822dc3c841),
((.nth 30 47 55), 0x788e117e1c43083f),
((.nth 31 35 42), 0x6b8c918215c24841),
((.nth 31 35 47), 0x708c918218424841),
((.nth 31 37 47), 0x708cd18218426841),
((.nth 31 42 47), 0x708d71821842b841),
((.nth 31 47 54), 0x778e11821bc30841),
((.nth 31 47 55), 0x788e11821c430841),
((.nth 31 47 58), 0x7b8e11821dc30841),
((.nth 31 47 59), 0x7c8e11821e430841),
((.nth 31 47 60), 0x7d8e11821ec30841),
((.nth 31 47 62), 0x7f8e11821fc30841),
((.nth 31 54 55), 0x788ef1821c437841),
((.nth 31 55 59), 0x7c8f11821e438841),
((.nth 31 58 59), 0x7c8f71821e43b841),
((.nth 35 37 47), 0x708cd19218426849),
((.nth 35 47 61), 0x7e8e11921f430849),
((.nth 35 47 62), 0x7f8e11921fc30849),
((.nth 37 47 55), 0x788e119a1c43084d),
((.nth 38 47 59), 0x7c8e119e1e43084f),
((.nth 47 55 58), 0x7b8f11c21dc38861),
((.nth 47 55 59), 0x7c8f11c21e438861),
((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b),
((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows38OK : C6Projection.checkRows cut rows38 = true := by decide +kernel
private def rows39 : List C6Projection.Row := [((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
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
((.pair 38 0 62 0), 0x1fc3383f04e),
((.hole 5), 0x8304600c),
((.firstc false 2 5), 0x15f20d),
((.stayc false 3 1), 0x1692bf),
((.stayc false 4 1), 0x1732d3),
((.hole 10), 0x8584b016),
((.stayc false 5 1), 0x17d2e7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows39OK : C6Projection.checkRows cut rows39 = true := by decide +kernel
private def rows40 : List C6Projection.Row := [((.incc false 5 2 10), 0xbf173a17),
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
((.hole 27), 0x8e05c038),
((.incc false 13 4 27), 0xe81c5a39),
((.incc false 13 5 27), 0xe89c6a39),
((.stayc false 14 4), 0x1da3a1),
((.stayc false 14 5), 0x1db3a3),
((.hole 30), 0x8f85f03e),
((.stayc false 15 4), 0x1e43b5),
((.incc false 15 5 30), 0xf29daa3f),
((.incc false 15 6 30), 0xf31dba3f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows40OK : C6Projection.checkRows cut rows40 = true := by decide +kernel
private def rows41 : List C6Projection.Row := [((.hole 33), 0x91062044),
((.stayc false 16 4), 0x1ee3c9),
((.stayc false 16 5), 0x1ef3cb),
((.stayc false 16 6), 0x1f03cd),
((.incc false 16 6 33), 0xf81e5a45),
((.hole 34), 0x91863046),
((.incc false 17 5 34), 0xfc9eea47),
((.incc false 17 6 34), 0xfd1efa47),
((.incc false 17 7 34), 0xfd9f0a47),
((.hole 36), 0x9286504a),
((.stayc false 18 5), 0x2033f3),
((.stayc false 18 6), 0x2043f5),
((.incc false 18 6 36), 0x1021f9a4b),
((.stayc false 18 7), 0x2053f7),
((.incc false 18 7 36), 0x1029faa4b),
((.hole 39), 0x94068050),
((.incc false 19 6 39), 0x107203a51),
((.incc false 19 7 39), 0x107a04a51),
((.incc false 19 8 39), 0x108205a51),
((.hole 40), 0x94869052),
((.stayc false 20 6), 0x21841d),
((.stayc false 20 7), 0x21941f),
((.incc false 20 7 40), 0x10ca0ea53),
((.stayc false 20 8), 0x21a421),
((.incc false 20 8 40), 0x10d20fa53),
((.hole 43), 0x9606c058),
((.incc false 21 7 43), 0x111a18a59),
((.incc false 21 8 43), 0x112219a59),
((.incc false 21 9 43), 0x112a1aa59),
((.stayc false 22 7), 0x22d447),
((.stayc false 22 8), 0x22e449),
((.stayc false 22 9), 0x22f44b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows41OK : C6Projection.checkRows cut rows41 = true := by decide +kernel
private def rows42 : List C6Projection.Row := [((.stayc false 23 7), 0x23745b),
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
((.incc false 26 10 53), 0x12c24da6d),
((.stayc false 27 8), 0x2604ad),
((.stayc false 27 9), 0x2614af),
((.stayc false 27 10), 0x2624b1),
((.stayc false 28 8), 0x26a4c1),
((.stayc false 28 9), 0x26b4c3),
((.stayc false 28 10), 0x26c4c5),
((.stayc false 29 8), 0x2744d5),
((.stayc false 29 9), 0x2754d7),
((.stayc false 29 10), 0x2764d9),
((.hole 60), 0x9e87d07a),
((.stayc false 30 9), 0x27f4eb),
((.incc false 30 9 60), 0x13fa74a7b),
((.stayc false 30 10), 0x2804ed),
((.hole 63), 0xa0080080),
((.stayc false 31 10), 0x28a501),
((.incc false 31 10 63), 0x14527fa81),
((.capc false), 0x515)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows42OK : C6Projection.checkRows cut rows42 = true := by decide +kernel
private def rows43 : List C6Projection.Row := [((.hole 1), 0x81042004),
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
((.hole 14), 0x8784f01e),
((.stayc true 7 3), 0x2dd5a7),
((.stayc true 7 4), 0x2de5a9),
((.incc true 7 4 14), 0x16f2d3a1f),
((.incc true 7 5 14), 0x16fad4a1f),
((.hole 16), 0x88851022),
((.incc true 8 4 16), 0x1742dda23),
((.incc true 8 5 16), 0x174adea23),
((.incc true 8 6 16), 0x1752dfa23),
((.stayc true 9 4), 0x2f25d1),
((.stayc true 9 5), 0x2f35d3),
((.stayc true 9 6), 0x2f45d5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows43OK : C6Projection.checkRows cut rows43 = true := by decide +kernel
private def rows44 : List C6Projection.Row := [((.stayc true 10 4), 0x2fc5e5),
((.stayc true 10 5), 0x2fd5e7),
((.stayc true 10 6), 0x2fe5e9),
((.stayc true 11 4), 0x3065f9),
((.stayc true 11 5), 0x3075fb),
((.stayc true 11 6), 0x3085fd),
((.stayc true 12 4), 0x31060d),
((.stayc true 12 5), 0x31160f),
((.stayc true 12 6), 0x312611),
((.stayc true 13 4), 0x31a621),
((.stayc true 13 5), 0x31b623),
((.stayc true 13 6), 0x31c625),
((.hole 28), 0x8e85d03a),
((.stayc true 14 5), 0x325637),
((.incc true 14 5 28), 0x192b1aa3b),
((.stayc true 14 6), 0x326639),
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
((.stayc true 19 7), 0x35969f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows44OK : C6Projection.checkRows cut rows44 = true := by decide +kernel
private def rows45 : List C6Projection.Row := [((.stayc true 20 5), 0x3616af),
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
((.hole 49), 0x99072064),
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
private theorem rows45OK : C6Projection.checkRows cut rows45 = true := by decide +kernel
private def rows : List C6Projection.Row := (((((rows0 ++ rows1) ++ (rows2 ++ (rows3 ++ rows4))) ++ ((rows5 ++ (rows6 ++ rows7)) ++ (rows8 ++ (rows9 ++ rows10)))) ++ (((rows11 ++ (rows12 ++ rows13)) ++ (rows14 ++ (rows15 ++ rows16))) ++ ((rows17 ++ (rows18 ++ rows19)) ++ (rows20 ++ (rows21 ++ rows22))))) ++ ((((rows23 ++ rows24) ++ (rows25 ++ (rows26 ++ rows27))) ++ ((rows28 ++ (rows29 ++ rows30)) ++ (rows31 ++ (rows32 ++ rows33)))) ++ (((rows34 ++ (rows35 ++ rows36)) ++ (rows37 ++ (rows38 ++ rows39))) ++ ((rows40 ++ (rows41 ++ rows42)) ++ (rows43 ++ (rows44 ++ rows45))))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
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
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 6 16 good prog cert
  simp at hi
end Case0

end C6R7Projected
open C6R7Projected
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h42 h27 h76 h97
  have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = false := Bool.eq_false_iff.mpr (fun e => h42 ((C6Projection.modelSeenZ z d' w' 42 (by decide)).mp e))
  have m27 : Higher.Six.model (C6Projection.ofZ z) d' w' 27 = true := (C6Projection.modelSeenZ z d' w' 27 (by decide)).mpr h27
  have m76 : Higher.Six.model (C6Projection.ofZ z) d' w' 76 = true := (C6Projection.modelSeenZ z d' w' 76 (by decide)).mpr h76
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  apply Case0.close hs hc sub
  intro k hk
  change (0x8000000000200000000000000001000000080000000000000 : Nat).testBit k = true at hk
  rw [show (0x8000000000200000000000000001000000080000000000000 : Nat) = (2^84) ||| ((2^55) ||| ((2^153) ||| ((2^195)))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl <;> simp [m42,m27,m76,m97]
