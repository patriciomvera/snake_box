import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H2_R1_H1_R1_H1_R1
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
def rootWords : List Nat := [0x2,0x82,0x1a,0x9a,0x62,0xe2,0x10,0x90,0x10601c02803,0x2041081101201401802003,0x10a20c02803,0x2a02402803,0x4a05402803,0x8a05402803,0x2082102202402803004005,0x4e03c03803,0x8e03c03803,0x8e09c03803,0x20c2182302602c03804007,0x5204404807,0x9204404807,0x5204404805,0x9204404805,0x5206408809,0x9206408809,0x920a408809,0x12222408809,0x9606c05803,0x3a04406805,0x5a04406805,0x9a04406805,0x5a0740880d,0x9a0740880d,0x9a0b40880d,0x2182302602c03803405004,0x1222340880d,0x86903,0x3e04407807,0x5e04407807,0x9e04407807,0x5e07c0880f,0x9e07c0880f,0x9e0bc0880f,0x21c2382702e03c03c05006,0x12223c0880f,0x87903,0x1220440780d,0x12204407809,0x1220840880f,0x1221440880f,0x12204406809,0x1220840880d,0x1220c40880d,0x1221440880d,0x12208408809,0x1220c408809,0x1220c410811,0x12214410811,0x12214418811,0x2201401802002203806008,0x14224410811,0x16224418811,0x1a224428811,0x3605c09803,0x6606c09803,0x640a805,0xd40c815,0x2540c815,0x740a805,0xd40e815,0x2540e815,0xd40a805,0x2540a805,0x2541a815,0x2282501a01c03005409004,0x2540c815,0x1d41a815,0x8a903,0xae0dc0c817,0xae07c0b807,0xae0dc0b807,0x12e15c1b817,0x22c2582b03603c05c09006,0x22c2581b01e03005c09006,0xee15c1b817,0x8b903,0xe40c809,0x2301601c0200320580a008,0x13607c0e81b,0x1360ec0e81b,0x13616c0e81b,0x1360ec0f81b,0x2341681d01e03806c0900a,0x13a26c0e81b,0x13e26c0f81b,0x17626c1d81b,0x1b626c2d81b,0x8d903,0x8d915,0x7a0740d80d,0x2382702e03c0400740a00c,0x7e07c0d80f,0x23c2782f03e04007c0b00e,0x820840f811,0x820840e811,0x820840c811,0xc210410811,0xc609c11803,0xc60cc11803,0x6a0b414825,0x5a0a412805,0xca0b414825,0x14a0b414825,0x6a0a412805,0xca0d414825,0x14a0d414825,0xca0a412805,0x6a0b412805,0xca0d416825,0x14a0d416825,0xca0d412805,0x2482903203405809411004,0x2482903203405009411004,0x2482903202c05009411004,0x2482901a02c05009411004,0x92903,0x9290d,0x6e0bc14827,0x5e0a413807,0x14e0bc14827,0x6e0a413807,0xce0dc14827,0x14e0dc14827,0xce0a413807,0x14e19c14827,0x14e0dc17827,0x24c2983303605c09c11006,0x24c2983303605009c11006,0x24c2981b02e05009c11006,0x720dc14827,0x93903,0x93917,0x9391b,0x720a413825,0xd20e414827,0xd20e414825,0x1521a41c829,0x2502a0340380600a412008,0x2502a0340380600a413008,0x2502a03403005209812008,0x2502a01c03005209812008,0x2501a01c03005209812008,0x94911,0x760bc1682b,0xd60bc1682b,0x1560ec1782b,0x1561ac1782b,0x2542a83503a0580ac1100a,0xda1ac1682b,0x7a0b415825,0x7a0b41580d,0xda0f41682b,0xda0b41580d,0x7a0b41280d,0xda0f416825,0x15a1b41e82d,0x2582b03603c0600b41200c,0x2582b03603c05a0a81200c,0x2582b03603c0600b41500c,0x2582b03603005a0a81200c,0x2582b03603c0600b415024,0x2582b01e03005a0a81200c,0xfa1b41e82d,0x96929,0x7e0bc15827,0xde0fc1782b,0xde0fc17827,0x25c2b83703e0600bc1300e,0x25c2b83703e0600bc1500e,0x25c2b83703005e0a81300e,0x25c2b83703e0600bc15026,0xfe1bc1f82f,0x97929,0x620bc14811,0x820c417811,0xe20c417811,0x620b414811,0x820c416811,0xe20c416811,0x820c414811,0xe20c414811,0xe210418811,0xe60dc1a833,0x7a0d419815,0x7a0d412815,0x2682d03a03c0700d412014,0x2682d03a03c0700d419014,0x2682d03a03c0700d419024,0x820f41c835,0x9a929,0x9a92d,0x7e0dc19827,0xee0fc1b833,0xee0dc19827,0x7e0dc13817,0xee0fc1b827,0xee0dc13817,0x16e1dc1b827,0x26c2d83b03e06e0c813016,0x26c2d83b03e0700dc13016,0x26c2d83b03806e0c813016,0x820fc1c837,0xf21dc1c837,0x820e41b835,0xf20e41b835,0x820e41b829,0x820e41b819,0xf21041c837,0x820e41a829,0x820e41a819,0xf21041c835,0xf20e41a829,0x820e414819,0xf21041c829,0x1721041c829,0xf21041c819,0x1721e420839,0x2702e03c03906c0d014018,0x9c903,0x7e0f41d81b,0xf60f41d81b,0x7e0ec1581b,0xf60fc1d81b,0x820f41d835,0x820f41d82d,0xfa1041e83b,0x820f41a82d,0x820f41a81d,0xfa1041e835,0x17a1041e835,0x820f41681d,0xfa1041e82d,0x17a1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0xfa0f41681d,0x2782f03e03d0740d01601c,0x820fc1d837,0x820fc1d82f,0xfe1041f83b,0x820fc1b82f,0x820fc1b81f,0xfe1041f837,0x17e1041f837,0x820fc1781f,0xfe1041f82f,0xfe1041f81f,0x17e1fc2083f,0xfe0fc1d82f,0xfe0fc1b82f,0x17e1fc1f837,0xfe0fc1781f,0x27c2f83f03f0740d81701e,0x9f903,0x820fc1e839,0x820fc1e821,0x820fc1c821,0x820f41c821,0xa00410780e018020,0xa004107c0e018020,0xa004107c0f018020,0xa004107c0f01c020,0xa004107c0f01c030,0x5002083e0780e018020,0x5002083e0780e018020,0xa0907,0xa0911,0xa091d,0xa091f,0xa0929,0xa092d,0xa092f,0xa0935,0xa0937,0x13424845,0x19424845,0x12422805,0x13422805,0x19422805,0x16424845,0xae13c24847,0xce13c24847,0x9e12423807,0xce15c24847,0xae12423807,0xae13c23807,0x28c3183305609c11c21006,0xa3903,0xd212423845,0xb212423809,0xd212423809,0x19212423809,0xd212422809,0x19212422809,0xd216424809,0x290320340580a012422008,0x290320340580a012423008,0x2903203405009211822008,0x2903202c05009211822008,0x290320340580a012423044,0x2901a02c05009211822008,0xa4905,0xa4907,0xa4911,0xa4919,0xa491d,0xa491f,0xa4929,0xa492d,0xa492f,0xa4937,0xa4941,0xb613c2684b,0xd613c2684b,0x2943283505a09c12c2100a,0x2943283505a09812c2100a,0xa5903,0xa591b,0xa5927,0xba13425845,0xda1742684b,0xda1342580d,0x19a1b42684b,0xda1742680d,0x2983303605c0a01342200c,0x2983303605c0a01342500c,0x2983303605009a1282200c,0x2983302e05009a1282200c,0x2983303605c0a013425044,0x2981b02e05009a1282200c,0xa692d,0xa692f,0xa6941,0xa6949,0xbe13c25847,0xde13c25847,0x9e12c2380f,0xde17c2784b,0xbe13c2580f,0xde13c2580f,0xde17c27847,0xde13c2380f,0x19e1bc27847,0x29c3383705e0a013c2300e,0x29c3383705e0a013c2500e,0x29c3383705009e1282300e,0x29c3382f05009e1282300e,0x29c3383705e0a013c25046,0x29c1b82f05009e1282300e,0xfe1bc2f84f,0xa7911,0xa792d,0xa792f,0xa7941,0xa7949,0xa794d,0xa213c26811,0xa213c24811,0xc214427811,0xe214427811,0xa213424811,0xc214426811,0xe214426811,0xc214424811,0xe214424811,0xe218428811,0x16c2b853,0x1cc2b853,0x2a43483905a0ac14c21012,0xa9903,0x17429845,0x1d42e853,0x1d429845,0x1d42e845,0x5506a0740b816022014,0x5506a0740b814822014,0x5506a0740b014822014,0x5506a0740b816029014,0x5506a05c0b014822014,0x5506a0740b816029044,0x5503a05c0b014822014,0x1842e859,0xaa949,0xaa94d,0xbe15c29847,0xee17c2b853,0xee15c29847,0xae14c23817,0x1ae15c29847,0xee15c29817,0x1ae1dc2b853,0xee17c2b847,0x1ae17c2b847,0x2ac3583b05e0b015c23016,0x2ac3583b05e0b015c29016,0x2ac3582f0580ae14823016,0x2ac3583b05e0b015c29046,0x2ac1d82f0580ae14823016,0xfe1dc2f857,0xab937,0xab949,0x1842c857,0x1642b849,0x1e42c857,0x3642c857,0xf21842c857,0xf21642b849,0x1842c849,0x1e430859,0x1842c819,0x36430859,0x1e42c849,0x16424819,0x3642c849,0x1e42c819,0x3643c859,0xf21842c849,0xf61742d81b,0xf617c2d81b,0xf616c2981b,0xf616c2581b,0x2b43683d05e0b816c2904a,0x1842e85b,0x1742d84d,0x1f42e85b,0x1842e84d,0x1f43085d,0x1842e81d,0x3743085d,0xfa1842e84d,0x1f42e84d,0x1742681d,0x3742e84d,0x1f42e81d,0x3743e85d,0x1ba1f42e84d,0xc217c2d857,0xc217c2d84f,0xfe1842f85b,0xc217c2b84f,0xfe1842f857,0xc217c2b81f,0x1be1842f857,0xfe1842f84f,0x1be1842f84f,0xfe1842f81f,0x1be1fc3085f,0xbe16c2b84f,0xfe17c2d857,0xfe17c2b84f,0xbe15c2781f,0xfe17c2b81f,0x1be1fc2f857,0xfe17c2781f,0x1be1fc2f84f,0x1c237c3085f,0x580700610b816028020,0x580700610bc16028020,0x580700610bc17028020,0x580700610bc1702c020,0x2c03803085e0b816028020,0x580700610bc1702c050,0x5803085e0b816028020,0xb0905,0xb0907,0xb0911,0xb0919,0xb091f,0xb0929,0xb092d,0xb092f,0xb0935,0xb0937,0xb0941,0xb0949,0xb094d,0xb094f,0xb0955,0xb0957,0xb095b,0x1c619c32863,0x1c61ac32863,0x1c61cc32863,0x1c61ac33863,0x1c61cc33863,0x1c61cc35863,0x2c41c8350660c818c21022,0x1ca38c32863,0xb1903,0xb191b,0xb1925,0xb1927,0xb192b,0xb193d,0xb193f,0xb1947,0xb194b,0xb1953,0xda1a432863,0xea1b432863,0xda19431825,0x2c83903a06c0d019422024,0xb2941,0xb2949,0xb2961,0xde1a433863,0xee1bc33863,0xde19c31847,0xde19c31827,0xee19c31847,0xce18c23827,0x2cc3983b06e0d019c23026,0xb3949,0xb3961,0xf21c434867,0xe21a433849,0xf21a433849,0xd219c24829,0xf21c434865,0xe21a432849,0xf21a432849,0xd219424829,0xf21c434849,0xf21c434829,0x1d21e438869,0xe21a424829,0x1d21c434849,0x1d21c434829,0xf21a424829,0x1d21e434849,0x1d21e434829,0x1d21a424829,0x1e23a438869,0xde1b435863,0xf61b435863,0xda1ac3184b,0xda1ac3182b,0xf61bc35863,0xde1ac3184b,0xf61ac3184b,0xf61ac3182b,0xd618c2582b,0xfa1c43686b,0xe21b43584d,0xe21b43582d,0xfa1b43584d,0xfa1b43582d,0xda1ac2682d,0xfa1c436865,0xe21b43284d,0xe21b43282d,0xfa1c43684d,0xfa1c43682d,0x1da1f43886d,0xe21b42682d,0x1da1c43684d,0x1da1c43682d,0xfa1b43284d,0xfa1b43282d,0xfa1b42682d,0x1da1f43684d,0x1da1b42682d,0x2d83b03e06d0d41902602c,0x2d83b03e0700da1a83202c,0x2d83b03e0700da1a83204c,0x1e23b43886d,0xb6903,0xb6927,0xb6963,0xe21bc3584f,0xe21bc3582f,0xfe1c437867,0xe21bc3384f,0xe21bc3382f,0xfe1c43784f,0xfe1c43782f,0x1de1fc3886f,0xe21bc2782f,0x1de1c43784f,0x1de1c43782f,0xfe1bc3584f,0xfe1bc3582f,0xfe1bc3384f,0xfe1bc3382f,0xde19c2782f,0xfe1bc2782f,0x1de1fc3784f,0x1de1fc3782f,0x1de1bc2782f,0x2dc3b83f06f0d41982702e,0x2dc3b83f0700de1a83302e,0x1e23bc3886f,0xb794b,0xb7963,0xe21bc36869,0x1e21c43786d,0x1e21c437869,0x1e21c436869,0x5c0780710d81a028030,0x5c0780710dc1a028030,0x5c0780710dc1b028030,0x5c0780710dc1b034030,0x5c0780710dc1b034050,0x5c03886e0d81a028030,0xb8905,0xb8907,0xb8911,0xb891d,0xb891f,0xb8929,0xb892d,0xb892f,0xb8935,0xb8937,0xb8941,0xb8949,0xb894d,0xb894f,0xb8955,0xb8957,0xb8961,0xb8965,0xee1d439863,0xf61dc39863,0xee1cc31853,0xf61cc31853,0xf61cc31833,0x2e43c83d0760e81cc29032,0xb9961,0x1e43a873,0xf21d439835,0x1f43a873,0x1d439835,0x1f43c875,0xfa1e43a835,0x1e43a865,0x1e43a835,0x3d43c875,0x1f43a865,0x1f43a835,0x3d43e875,0x3d43a835,0x2e83d03e0780ea1c832034,0x1f23d43c875,0xba917,0xba96d,0xfe1e43b873,0xf21dc39857,0xf21dc39837,0xfe1e43b867,0xfe1e43b857,0xfe1e43b837,0x1ee1fc3c877,0xf21dc33857,0xf21dc33837,0xf21dc2b837,0x1ee1e43b857,0x1ee1e43b837,0xfe1dc39857,0xfe1dc39837,0xee1cc2b837,0xfe1dc33857,0xfe1dc33837,0xfe1dc2b837,0x1ee1fc3b857,0x1ee1fc3b837,0x1ee1dc2b837,0x2ec3d83f0770e41982b036,0x2ec3d83f0780ee1c833036,0xbb903,0xbb963,0xbb96f,0xf21dc3a839,0x1f21e43b875,0xf21dc34839,0x1f21e43a869,0x1f21e434859,0x1f21e434839,0x5e07c0790e81a02c038,0x5e07c0790ec1a02c038,0x2f03e03c8760e81a02c038,0x5e07c0790ec1d02c038,0x5e07c0790ec1d034058,0x5e03c8760e81a02c038,0xbc919,0xbc929,0xbc92d,0xbc92f,0xbc941,0xbc949,0xbc94d,0xbc94f,0xbc955,0xbc957,0xbc961,0xbc971,0xfe1f43d873,0xfe1f43d86b,0xfe1f43d85b,0xfe1f43d83b,0x1f61fc3e87b,0x1f61f43d873,0x1f61f43d86b,0xfe1ec3585b,0xfe1ec3583b,0x1f61fc3d85b,0x2f43e83f07b0e41a82d03a,0xbd91b,0xfa1ec3a83d,0xfa1ec3683d,0x1fa1f43d86d,0x1fa1f43683d,0x5f07e07d0e81b02e03c,0x2f83f03e87a0e81b02e03c,0x5f07e07d0f41b02e03c,0x5f07e07d0f41d02e03c,0x5f07e07d0f41d03603c,0x5f07e07d0f41d03605c,0xbe92d,0xbe92f,0xbe941,0xbe949,0xbe94d,0xbe94f,0xbe957,0xbe961,0xbe971,0xbe979,0xfe1ec3b86f,0xfe1ec3b83f,0xfe1ec3783f,0x1fe1fc3d86f,0xfe1ec2f83f,0x1fe1fc3d83f,0xfe1dc3783f,0x1fe1fc3b86f,0x1fe1fc3783f,0x2fc3f83f87a0ec1b82f03e,0x5f87f07f0ec1b82f03e,0x5f87f07f0f41b82f03e,0x5f87f07f0f41d82f03e,0x5f87f07f0f41d83703e,0x5f87f07f0f41d83705e,0xbf92d,0xbf92f,0xbf937,0xbf941,0xbf949,0xbf94d,0xbf94f,0xbf957,0xbf961,0xbf971,0xbf979,0xbf97d,0x21441803,0x21c41803,0x2a448889,0x32448889,0x1922a448889,0x15a2744888d,0x19a2744888d,0x19a2b44888d,0x3305609c11a2284200c,0x15e27c4888f,0x19e27c4888f,0x19e2bc4888f,0x3385709e11e2284300e,0x12223c46811,0x12223c44811,0x14224447811,0x16224447811,0x1a224447811,0x12223444811,0x14224446811,0x16224446811,0x1a224446811,0x14224444811,0x16224444811,0x1a224444811,0x16228448811,0x1a228448811,0x1a22c448811,0x340580a012223846088,0x13625449883,0x2d44e895,0x3545a895,0x2d44a815,0x3505a09c12a24842014,0x3646a895,0x2dc4f897,0x35c4f897,0x35c5b897,0x2dc4b817,0x35c4b817,0x1ae2dc4f897,0x1ae2dc4b817,0x3585b09e12e24843016,0x2e45b897,0x3646b897,0x3644b895,0x6c0b814025044018,0x6c0b814025844018,0x6c0b812c25044018,0x6c0b81402584a018,0x6c0a012c25044018,0x5c0a012c25044018,0x6c0b81402584a088,0x3e46c8b9,0x13e2744d81b,0x1762744d81b,0x1b62744d81b,0x17627c4d81b,0x1b62ec4d81b,0x3685d09e13826c4908a,0x13a26c4a88d,0x17a2744d895,0x1ba2744d895,0x1ba2744d88d,0x1ba2f44e89b,0x3705e0a013a2504601c,0x17e27c4d897,0x1be27c4d897,0x17e27c4d88f,0x1be27c4d88f,0x1be2fc4f89b,0x3785f0a013e2584701e,0x2844f891,0x1c22844f891,0x2844e891,0x1c22844e891,0x38450891,0x1c629451883,0x16a2b4548a5,0x15a2a452825,0x16a2a452825,0x16a2b452825,0x3905a0ac14a28842024,0x3905a0a814a28842024,0x16e2bc548a7,0x15e2a453827,0x16e2a453827,0x16e2bc53827,0x3985b0ae14e28843026,0x3985b0a814e28843026,0x398570a814e28843026,0x1722dc548a7,0x15229c52889,0x1d22a4538a5,0x1d22a453829,0x3a05c0b015229044028,0x3a05c0b015229844028,0x3a05c0a914c29044028,0x3a0580a914c29044028,0x2e0580a914c29044028,0x3a05c0b015229852088,0x1762bc568ab,0x3a85d0ae1562884502a,0x1da2b4558a5,0x1da2c45682d,0x1da2b45282d,0x3b05e0b015a2904602c,0x3b05e0ad1542904602c,0x3b05e0b015a2a84602c,0x3b0580ad1542904602c,0x3b05e0b015a2a85202c,0x2f0580ad1542904602c,0x17e2bc558a7,0x1de2bc558a7,0x1de2bc5388f,0x3b85f0b015e2984702e,0x3b85f0b015e2a84702e,0x3b8580af1542984702e,0x3b85f0b015e2a85302e,0x2f8580af1542984702e,0x1622bc56891,0x1622bc54891,0x1e22c457891,0x1622b454891,0x1e22c456891,0x1e22c454891,0x1762dc5a8b3,0x3c85d0b616628849032,0x3c85b0b416628849032,0x1722dc5a8b3,0x16a2cc52895,0x1ea2d459895,0x17a2d452895,0x1ea2f45a895,0x1ea2d452895,0x3d05e0b816a2904a034,0x3d05e0b51642904a034,0x3d05c0b51642904a034,0x3d05e0b816a2c84a034,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x1f23d45c8b5,0x1fa3d45e8b5,0x16e2cc53897,0x17e2dc4b837,0x1ee2dc53897,0x16e29c4b837,0x3d85f0b816e2984b036,0x3d85c0b71642984b036,0x3d85f0b816e2c84b036,0x3d85f0b816e2c853036,0x1722dc5a8a9,0x2e45b8b5,0x1f22e45b8b5,0x2e45b8a9,0x1f22e45b8a9,0x3e45c8b7,0x2e45a8a9,0x1f22e45a8a9,0x3e45c8b5,0x3e45c8a9,0x2e454839,0x1f22e454839,0x3e45c839,0x17e2f45d89b,0x17a2ec5589b,0x17e2ec5589b,0x1f62fc5d89b,0x1f62ec5989b,0x1f62ec5589b,0x3e85f0bc1762c85503a,0x1fa2f45d8b5,0x1fa2f45d8ad,0x1fa2f45d83d,0x17a2d45689d,0x1fa2f45a8ad,0x1fa2f45a89d,0x1fa2f45a83d,0x1fa2f45689d,0x1fa2f45683d,0x1fe2fc5d8b7,0x17e2ec5b83f,0x1fe2fc5d8af,0x1fe2fc5d83f,0x1fe2fc5b8af,0x17e2dc5783f,0x1fe2fc5b89f,0x1fe2fc5b83f,0x1fe2fc5789f,0x1fe2fc5783f,0x7f0bf16c2b84f03e,0x7f0bf1742b84f03e,0x7f0bf1742d84f03e,0x38c62883,0x38c63883,0x38c65883,0x38c69883,0x38c41843,0x1ae33c648c7,0x1b234464849,0x1d234464849,0x1d236464849,0x3a06c0c918c31044048,0x3a0680c918c31044048,0x360680c918c31044048,0x3a06c0d019231862048,0x3a06c0d019231862088,0x1f23a46c8c9,0x1ba3446684d,0x1da3746684d,0x1ba3344684d,0x3b06e0d019a3104604c,0x3b06e0cd1943104604c,0x3b0680cd1943104604c,0x370680cd1943104604c,0x3b06e0d019a3286204c,0x3b06e0d019a3286208c,0x1fa3b46e8cd,0x1de37c6784f,0x3b86f0cf1943184704e,0x3b86f0d019e3184704e,0x3b8680cf1943184704e,0x378680cf1943184704e,0x3b86f0d019e3286304e,0x3b86f0d019e3286308e,0x1a233c66891,0x1a233c64891,0x1c234467891,0x1e234467891,0x1a233464891,0x1c234466891,0x1e234466891,0x1c234464891,0x1e234464891,0x1e238468891,0x3c0700d119c33064050,0x3746c8d5,0x3d46e8d5,0x3746a895,0x3d46a895,0x1f23d46c8d5,0x1ee37c6b897,0x1ee37c6b857,0x1be35c4b857,0x3d86f0d71a43184b056,0x3d86c0d71a43184b056,0x3786c0d71a43184b056,0x3d86f0d81ae34863056,0x1fe3dc6f8d7,0x3646b8d5,0x1c23646b8c9,0x1f23846c8d7,0x3846c8d7,0x1f23646b8c9,0x3646b8c9,0x3e46c8d7,0x1f23646b859,0x3846c8d5,0x3646a8c9,0x3e46c8d5,0x1f23846c8c9,0x3846c8c9,0x3e4708d9,0x1f23846c859,0x3e46c8c9,0x1f236464859,0x36464859,0x3e46c859,0x3e0700d91ac35064058,0x1be3746d89b,0x1f63746d89b,0x1f637c6d89b,0x1c23746d8cd,0x1fa3846e8db,0x1fa3746d8cd,0x1c23746a8cd,0x1fa3846e8d5,0x1fa3846e8cd,0x1c23746689d,0x1fa3846e89d,0x1fa3846e85d,0x1fa3746689d,0x1fa3746685d,0x3f0700dd1a83304e05c,0x3f06e8da1a83304e05c,0x3f0700dd1b43504e05c,0x3806e8da1a83304e05c,0x3f0700dd1b43506605c,0x2023f4708dd,0x1c237c6d8d7,0x1c237c6d8cf,0x1fe3846f8db,0x1c237c6b8cf,0x1fe3846f8d7,0x1c237c6b89f,0x1c237c6b85f,0x1fe3846f8cf,0x1c237c6789f,0x1c237c6785f,0x1fe3846f89f,0x1fe3846f85f,0x1fe37c6d8d7,0x1fe37c6d8cf,0x1fe37c6b8cf,0x1fe37c6b89f,0x1fe37c6b85f,0x1fe37c6789f,0x1fe37c6785f,0x3f86f8da1ac3384f05e,0x3f8700df1b43584f05e,0x3806f8da1ac3384f05e,0x1c237c6e8d1,0x1c23746c8d1,0x1c236468861,0x400708dc1b034050060,0x400708de1b034050060,0x400708de1b834050060,0x400708de1b836050060,0x3846f0dc1b034050060,0x400708de1b836068060,0x400708de1b8360680a0,0x39471863,0x39c71863,0x3ac71863,0x3cc71863,0x1ee39c718a7,0x1f23c4748c9,0x1f23c4748a9,0x1f23c474869,0x1e23a4648a9,0x1e23a464869,0x1e23a454869,0x1f23a4648a9,0x1f23a464869,0x3e0748e61c832054068,0x3c0748e61c832054068,0x3e0780e91cc39054068,0x3e0780e91cc39064068,0x2023e4788e9,0x1de3ac718ab,0x1fa3c4768cd,0x1fa3c4768ad,0x1fa3c47686d,0x1e23b4668ad,0x1e23b46686d,0x1fa3b4728ad,0x1fa3b4668ad,0x1fa3b46686d,0x1fa3b45686d,0x1da3345686d,0x3f0768ea1c83305606c,0x3c0768ea1c83305606c,0x3f0780ed1d43905606c,0x2023f4788ed,0x1fe3c4778cf,0x1fe3c4778af,0x1fe3c47786f,0x1e23bc678af,0x1e23bc6786f,0x1e23bc5786f,0x1fe3bc678af,0x1fe3bc6786f,0x1fe3bc5786f,0x3f8778ea1cc3385706e,0x3c0778ea1cc3385706e,0x3f8780ef1d43985706e,0x3f8780ef1d43986706e,0x2023fc788ef,0x1e23bc768e9,0x1e23bc768b1,0x1e23bc76871,0x1e23bc748d1,0x1e23bc748b1,0x1e23bc74871,0x1e23bc68871,0x1e23bc58871,0x1e23b4748b1,0x1e23b474871,0x2023c4748b1,0x2023c474871,0x1e23a468871,0x1e23a458871,0x2023c468871,0x400788ec1d034058070,0x400788ee1d034058070,0x400788ee1d834058070,0x3c4770ec1d034058070,0x400788ee1d83a058070,0x400788ee1d83a068070,0x400788ee1d83a0680b0,0x1ea3cc718b3,0x1fa3e47a8d5,0x1fa3e47a8b5,0x1fa3e47a875,0x1f23d46a8b5,0x1fa3d45a875,0x3f07a8f21c83505a074,0x3f07c0f51e43906a074,0x2023f47c8f5,0x1fe3e47b8d7,0x1fe3e47b8b7,0x1fe3e47b877,0x1f23dc6b8b7,0x1f23dc6b877,0x1f23dc5b877,0x1fe3dc6b8b7,0x1fe3dc6b877,0x1fe3dc5b877,0x3f87b8f21cc3585b076,0x3f87c0f71e43985b076,0x3f87c0f71e43986b076,0x1f23dc7a8b9,0x2023e47b8e9,0x2023e47b8d9,0x1f23dc748b9,0x1f23dc74879,0x1f23dc6c879,0x2023e47a8d9,0x1f23d4748b9,0x1f23d474879,0x1f23d46c8b9,0x1f23d46c879,0x1f23a46c8b9,0x4007c8f41d03605c078,0x4007c8f61d03605c078,0x3e47b0f41d03605c078,0x4007c8f61e83605c078,0x4007c8f61e83a05c078,0x4007c8f61e83a06c0b8,0x1fe3f47d8db,0x1fe3f47d8bb,0x1fe3f47d87b,0x1fa3ec5d87b,0x1fe3ec5d87b,0x3f87e0fb1e43a86d07a,0x2023fc7e8fb,0x1fa3ec7a8dd,0x1fa3ec768dd,0x1fa3ec6e8bd,0x1fa3ec6e87d,0x1fa3d4768dd,0x1fa3d46e87d,0x1fa3b46e87d,0x4007e8f41d83705e07c,0x4007e8fa1d83705e07c,0x4007e8fa1e83705e07c,0x4007e8fa1e83b05e07c,0x4007e8fa1e83b06e07c,0x1fe3ec7b8df,0x1fe3ec778df,0x1fe3dc778df,0x1fe3dc6f8bf,0x1fe3dc6f87f,0x1fe3bc6f8bf,0x1fe3bc6f87f,0x1fe37c5f87f,0x3fc7d0f61dc3785f07e,0x4007f8f61dc3785f07e,0x4007f8fa1dc3785f07e,0x4007f8fa1ec3785f07e,0x4007f8fa1ec3b85f07e,0x4007f8fa1ec3b86f07e,0x2023fc7e8f9,0x2023fc7e8f1,0x2023fc7e8e1,0x2023fc7c8f1,0x2023fc7c8e1,0x2023fc788e1,0x2023f47c8f1,0x2023f47c8e1,0x2023f4788e1,0x2023e4788e1,0x1011fc3f07c0e0,0x1011fc3f07c0f0,0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a834c690cc196,0xcb816,0xcc818,0xd2824,0xd38a6,0xd48a8,0xd58aa,0xd68ac,0xd78ae,0xd98b2,0xda834,0xdb836,0xdc8b8,0xde83c,0xdf83e,0x1c1,0xe28c4,0xe38c6,0xe48c8,0xe58ca,0xe684c,0xe784e,0xe98d2,0xea8d4,0xeb8d6,0xec8d8,0xee85c,0xef85e,0xf0860,0xf4868,0xf68ec,0xf786e,0xf8870,0xfa874,0xfb8f6,0xfc878,0xfd87a,0xfd8fa,0xfe8fc,0xff8fe,0x100900,0x7c8c912a1e424815,0x708cd12a18426815,0x7c8e112a1e430815,0xf11521c414819,0x1aa32424819,0xe119218424819,0xf11921c424819,0xf11c21c430819,0xf91e21e438819,0xfb1e21ec38819,0xfd1e21f438819,0x788c914e1c424827,0x788cd14e1c426827,0x788b71521c41b829,0x7c8bd1521e41e829,0x7c8bf1521e41f829,0x708c915218424829,0x788c91521c424829,0x788cd1521c426829,0xf11aa2a438829,0x788d71521c42b829,0x788dd1521c42e829,0x7b8e11521dc30829,0x7c8f11521e438829,0x7e8f91521f43c829,0x7c8c915a1e42482d,0x7d8f115e1ec3882f,0x7d8f116e1ec38837,0x708c917a1842483d,0x7c8e117a1e43083d,0x708cd19218426849,0x708cf19218427849,0x788cf1921c427849,0xe11aa32430849,0xf91aa3243c849,0x708d71921842b849,0x788dd1921c42e849,0x788df1921c42f849,0x788e11921c430849,0x7c8e11921e430849,0x7d8e11921ec30849,0x7c8f11921e438849,0x7e8f11921f438849,0xf11aa3343884d,0x788e119a1c43084d,0x7e8f119a1f43884d,0x788d719e1c42b84f,0x7e8f119e1f43884f,0xf11c235438861,0xf91e23543c871,0xfd1e23543e871,0x7e8f11ae1f438857,0x7c8f11ba1e43885d,0x788e11be1c43085f,0x7c8ed1c21e436861,0x7a8f11c21d438861,0x7c8f11c21e438861,0x7f8f11c21fc38861,0x7e8f91c21f43c861,0x7f8f91c21fc3c861,0x7e8f71e21f43b871,0x7d8f91e21ec3c871,0x7f8f91e21fc3c871,0xb,0x8b,0x13,0x93,0x23,0xa3,0x54028,0x1902a024028,0x1f02a03c028,0x5602c,0x1982b02602c,0x1e02b03802c,0x5702e,0x16c2d01b034,0x5a034,0x5b036,0x40,0x64048,0x6604c,0x6704e,0x6b056,0x70060,0x78070,0x7c078,0x7e07c,0x7f07e,0x1ac3202b048,0x1f03203c048,0x1e03303804c,0x1ac3382b04e,0x1fc3383f04e,0x82044008,0x155209,0x8304600c,0x15f2ab,0x15f20d,0xb0155a0d,0x8384700e,0x1692bf,0x16a2c1,0xb515fa0f,0x1732d3,0x1742d5,0x17d2e7,0x17e2e9,0x1872fb,0x1882fd,0x88050020,0x191221,0xc9187a21,0xc9988a21,0x19b323,0x19c325,0x19d327,0x1a5337,0x1a6339,0x1a733b,0x1af34b,0x1b034d,0x1b134f,0x8c058030,0xdd1afa31,0xdd9b0a31,0xde1b1a31,0x8c859032,0x1c4375,0x1c5377,0x1c6379,0xe31bba33,0xe39bca33,0x8e05c038,0xe79c4a39,0x1d038d,0xe81c5a39,0x1d138f,0xe89c6a39,0x1d939f,0x1da3a1,0x1db3a3,0x8f85f03e,0x1e33b3,0x1e43b5,0x1e53b7,0xf29daa3f,0x91062044,0xf71e3a45,0xf79e4a45,0xf81e5a45,0x91863046,0x1f93df,0xfc9eea47,0x1fa3e1,0xfd9f0a47,0x9286504a,0x2033f3,0x2043f5,0x1021f9a4b,0x2053f7,0x1029faa4b,0x94068050,0x107203a51,0x20f40b,0x107a04a51,0x108205a51,0x94869052,0x21841d,0x21941f,0x10ca0ea53,0x21a421,0x10d20fa53,0x9606c058,0x111a18a59,0x112219a59,0x112a1aa59,0x9706e05c,0x22d447,0x22e449,0x22f44b,0x117a24a5d,0x23745b,0x23845d,0x23945f,0x24146f,0x242471,0x243473,0x9a074068,0x24b483,0x24c485,0x126241a69,0x24d487,0x126a42a69,0x255497,0x256499,0x25749b,0x25f4ab,0x2604ad,0x2614af,0x2694bf,0x26a4c1,0x26b4c3,0x9d87b076,0x2744d5,0x13a269a77,0x2754d7,0x9e87d07a,0x27f4eb,0x13fa74a7b,0x140100,0x14527fa81,0x515,0x81042004,0x295205,0x81843006,0x29f52b,0x29f207,0x150295a07,0x8284500a,0x15529fa0b,0x155aa0a0b,0x2b4555,0x2b5557,0x84849012,0x15fab4a13,0x1602b5a13,0x2c957f,0x2ca581,0x8704e01c,0x2d3593,0x2d4595,0x16a2c9a1d,0x16aacaa1d,0x8784f01e,0x2dd5a7,0x2de5a9,0x16f2d3a1f,0x2df5ab,0x16fad4a1f,0x88851022,0x1742dda23,0x174adea23,0x1752dfa23,0x2f25d1,0x2f35d3,0x2f45d5,0x2fc5e5,0x2fd5e7,0x2fe5e9,0x3065f9,0x3075fb,0x3085fd,0x31060d,0x31160f,0x312611,0x31a621,0x31b623,0x31c625,0x8e85d03a,0x325637,0x192b1aa3b,0x326639,0x19331ba3b,0x193b1ca3b,0x32f64b,0x33064d,0x33164f,0x33965f,0x33a661,0x33b663,0x343673,0x344675,0x345677,0x34d687,0x34e689,0x34f68b,0x35769b,0x35869d,0x35969f,0x3616af,0x3626b1,0x3636b3,0x36b6c3,0x36c6c5,0x36d6c7,0x9686d05a,0x3766d9,0x1bb36ba5b,0x3776db,0x1bbb6ca5b,0x3806ed,0x3816ef,0x99072064,0x38b703,0x1c5b80a65,0x1c6381a65,0x99873066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x9a87506a,0x3a172f,0x1d0b96a6b,0x1d1397a6b,0x3ab743,0x3ac745,0x9c879072,0x3b6759,0x1db3aba73,0x3c076d,0x3ca781,0x3d4795,0x7a9]
def store : Replay.Store := C6Projection.mkStore 11 rootWords
def prog : ReplayFast.Prog := (.seq ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x210c43a4abd8aca15dc10e47458d061d14003866c9193028c64d44af80de017c0b188c9095e12b455e4ba58932058a5c7caab074e0f441814b89971e2e225d0cba5174108b611680c89983184c3684cb7996e0ea265fc50f0ad132f645388fa8f47182445887a28cc31a3c4038660997713142fb85da99730b142f885da996f160c2b246a7821e1a9a65ac6ed0d321b0a659c34107511a9e3538a98996324344a54caf8de2224c35e40a38c96028c5544cad8d1e202432d44d589aa0322651c801194532ae1c38c6c995316142624ca78de2222c35e4ca58d1e202463b4ca38c76197254dc7310e6e2a6a650c68f100e196a64fc385058932763a5874d155e2a8c546880d112a1e4264dc649153d1aa63548a9e993303fc0fb81a28ea302fc3a84c978c8e1cb432e4c958cf61942649c90111b623ea648c85510e522fe47e88bf1201323e071802b024d323625083e69917036c0a646538cc2194c32c4c898c162192643c027020204a2642c0ff0251320e4d18c81908e21ca63fc9a9104a21c263ec64718ed31ee4d5888b11f931e631d87370cb131de2ff87310cb531d6396863b0cbd31ce42689a310e50f9e1f383e298e3124c17284c498df1a3c43847898f121e52636c3ad18c717d42ed4bab900a21c240dc81b18d921fe43f8c6297532eac5d44c6b911622340944c67812618fa1f3c3e7002524261c3852b0bb5228e300879483a3176c2f181d10b12162c443c0b905220a32442caad0e9e1d2c26284c70856119423384691546220e5528a930f7e220630487a690ff319c635881b98de31c463a8c728017242400548199146002a40bc88700150026005888500111f46005888300111f3e005888100111f36005887f0011001e40d80068f97206400347c9902e001a007c7d1001d1f1e3e7800e8f8b1f3400747c38f96003a3e0c7c9001d1efe3e3800e8f0f1f1400747858f86003a3c1c7c1001d1e063df800e8007002c3c380028eff002c3c280028e9f002c3c180028e9b002c3c080028e97002c3bf80028e931d3c00347478e9a001a3a2c74b000d1bde3a480068deb1d1c00346f38e8a001a378c6f7001d1bbe37a800e8ddb1bcc00746978de2003a34ac6ef001d1a4e376800e8d23000c34b800a8d1f1a54007468d8d26003a344c691001d1a1e347800e8d0b1a3400746838d12001a340c687000d19f634280068cf71a0c00346798d02001a33bc67d000d19d633d80068ce719e400346718cee001a337c675000d19b63398006800b001c33880048cd7001c33780048cd3001c33680048c6f001c33580048c6b001c33480048c67001c31b80028c6318d4007400d801e18cc006462f801e18c4006462d801e18bc006462b801e18b40064629801e18ac0064627801e18a40064625801e189c0064623801e18940064621801e188c006461f801e1884006461d801e187c006461b801e18740064619801e186c0064617801e18640064613801e185c00646118c26003a307c611001d182e307800e8c13182c00746078c12003a302c607001d180e302800e8c03180c00745ff8c02003a000c0030bfe00022fec0030bfa000227dc4fb001113e627c800889ef13dc00444f589ea0022279c4f3001111462288008889f113c004444d889a0022225c44b001111262248008888f111c0044445888a0022221c4430011110622080088827104c004441188220022207c40f0011103620680088817102c0044409881200221ffc3ff00110ff61fe800887f70fec00443e580120f9400543e387c600221f0c00907c2002a1efc00907be002a1eec00907ba002a1edc00907b6002a1ecc00907b2002a1ebc00907ae002a1afc35f00090d761ae800486b70d6c002435986b20012178c2f100190bbe177800c85db0bb400642eb85d60032174c2e900190b9e173800c85cb0b9400642e385c60032170c2e100190b7e16f800c83a3074400241cf839e00120e6c1cd0009072e0e5800482ff05fc006417d82fa00320bdc17b001905e60bc800c82ef05dc006417582ea00320b9c173001905c60b8800c82df05bc00640d98002036400440d78002035c00440d581aa0032069c0d300190346068800c819f033c00640cb81960012063c0c70009030600280c1000d02fe00280bf000d02f600280bd000d02ee00280bb000d02e605c8004816f001405b8006816b001405a800681670014059800681630014058800681030014040800080ff001403f800080fb003403e800e80f7003403d800e80f3003403c800e80ef01dc0064075801a01d40074073801a01cc0074071801a01c4007406f801a01bc007406d801a01b4007406b801a01ac0074069801a01a40074067801a019c0074065801a01940074063801a018c0074061801a0184007405f801a017c007405d801a01740074059801a0164007405580aa0032029c05300190146028800c809f013c006404d809a0032025c04b0019011e0068047001d010e021800c80830104006403f807e003201ec03d001900ee01d800c807300e40064037800200dc0024035801a00d4007403380660032018c031001900be017800c805b00b4006402b80560032014c0290019009e013800c8047008c00040218042000200fc01f0001006e00d8000803300640004017802e000200ac001002a000a009c0130001004600080110005) ((.seq (ReplayFast.packedGroup 6 0x2aa26e9caa30f8e228a465c8930f9a1f3c30085ff113112b646584ad153119f633e8d469a5f34ec48389030f8634ba6e8cd3b0e9e1d2c233846511ea373e5498881154937362ff8a8c957303fc55c8c849b9707ec0fb8d8715662a6434b81549b93124c24a8d9093f7126454c47a58e9e1d2c3d249f993f6163c4fc4dc7829a2a4a6e2c3870761370e54686a70d7937063a7874b08ca11a43d2c7a515491eae5438a830efe1d345548db9123619b442b87ea8f4b1e9431287aa9b7f2a8c3df88a29b7b36e4430867b154e196c1238dbb806a18041334db98efe1d3455486450fd91abe08486ae9b6b1d3c3a68db49b6f2a8c6d8c7c511471d343a588a28e4336c455646bf951a1afc35d87210d2a043a6dac493092e36ce3dd8aa69b6336c42624da58f8a1e146d6481b90362aa2217c42f1b4936c6556874f0e9a31c424a8daf892e2a9c54c87851a990f6e1ed8535155136b66788aa69b571d343a5807d05de228e4518aa287af0f5c5504da982ea049a6aec38b0e9e1d341c383851ab9369e55788931b4b10ac3c84da38e9a1d2c30188950f8a1e626d0c1fb0bb5363e1c28d8e9b3f1edc5534d83870a360a6cec431086a1e42444c7c70c0222243cc4cf199e22a8a6cdc7810f52184c3dc4d9995462ab41e584ef04ce130c1238d979a922a9a3d9c3a91a460e143d98ab29b2b0ea41e983289b27077410d47b38e9e1d345538611119a341c3d94d919ab22a626aecd5d156535666ac8aa68d231a445514d8f871636363a7874d154e1eec46788c1119a2ab454c8d4902e6131a6c5c7811a8d36264338d469b0f07ec0fb8ab311862a626c2c6c70cd9360e12383289b0303fc0d14d7f848e35f602a82c4866b0ca419a81a29af7213443a4d798b0a13326bbc043152535d64268ab29a8f1d3c3a68d469ae7230c0aa4d59918e35626b8c043029935be551874d0e96223c3e387928d5b233c3dd410f953200043e78a8b021e1ab26b6c17315312e960b98ba49ad72ab447e89030f862a9414f847711522ac26b4caa50f861d3c3a5845b115a22045494d67980e30026b2c6991525358e3ba8d618ed219b26a7c99b1a9d1eee3dd861d0f65357e3a7874d154e216c6ad4d5d954e356e46087870f7535663a7874d154e1e1c6a64893955e10bc55688919122224c21c4d578f2a2a8a6aac43b0d8135466a88aa09aa7078c0bb821a9aa305c40fb821c9a9f229c48147918e9a1d2c3c88aa29a9b18443db43278efe1d341934d4b8f0e231c47f4d3b915a11dc55246f3950e2a0c3798d3a9a931d3c3a5846508ce11a45528a930f02220217cc2f90025351e3dc8aa68f2f1af454647918f2218ac3cb4d4595461d343a5800d0c521e5242fc39310be2aca6a1c74f0e962a943e087a89a831ea45524d3f88ce130a69ec6bb151934ee341866c9a730e3c1c287ea9a6f187c3d44327864e217c3f54d35870a0eba642c16f190934ce10d85b70b4d34c64128823156234be2328aa48137026c00944ab895212ac54c869711f934b6301879490f721ec31788769a5707ec1104c6598e22ab21edc77f0e9a14b429a853907b62aca40dc77f0e9a246c1edc8470fd50f5e0bf8cd286870f5c1ec83db18aa31746348c5918c2064640d8c64831f14ac1a1856482bb07dc07f8221046204b20abc175046e063c0c88221043604b4033815d02ad33be1738cee981b00a41258266980730246068c029a5314ec693c2f5065d34962b582ff065d348e1c383a89a4310ac21787929a3f222c4d588fa8daf1b5c37a86d092f71a1c42988748e3325ec38c89749a3b1cec4a84d1b892a131a68cc739121a254a68bc1bb1a2b143c2b1444189861104262464b8c961fec32d4d1389ce139414f806504c9030e05c80c3002534462c385890b1616341f4c3e307d202e20aac00f134623f20a7c14f00d20552687c1dd01aa169c2e083a69a1b266c45388fe9907222c4cf88fc844308840388222956f1ffc41188709523262446585da951f003c6414691801a18a434840ef8d3603bc54946a18c4a187c348c74b0e9a1e4a21ec6210c3e198a21dc69115262a7407786a0887310ec5478439152110ee21d843d156d342e0be8431024d342612382c49a0f218c42683a89a0b0bd41f34d038a12158a494c91b12521592680c25304ab09540094c818af209923f8c7f1190133fe02a816299fb0d146774cfb84ca0ac414f4ba580aa2e9267cc91b0fee253267bc36b0a12169a1abc3570ac9244e48689130ac533d623a8cf383c6169a678c24704cd33be11d8264875b0eb403983b099db25643364ceb92222542671c7fb19c533a606d812c99c7246c4a64ab982da058a54acbcd17ae2f845e94131826201da45aca9506c6338a3f6c7e70fda1fa223cc8b3116a11e254bc50906d60c0a54ac2f306c60c2a45dc8bb08f311e4237846d152911e654b84791571339e0d985350ac933961c683aa99c70f441d34cdb88ce336a670c60911621b423dac84d0f69337e181857f0ad5337624a84c499b7053426d84c299b318cc31f4cd789de130a66ac5830765334e0fd821c87f30fe41f14cd188d60532667c3850751330e3768cc2999b23044834ccb908619b2664c8410cd931fe0078c7e88ff0e9c1e88302827b05340ab813d08fd331e100821c8f9725e44b987490f9619b2662c7bf198718243184c9b903e) (ReplayFast.packedGroup 6 0x31625c3cc5118912e166228c3c9707311c61d4b81988230ea5bfcc4318712df661b8c3096ef30d46174b73986630b25b7cc2b18492db66148c2296d7309c6104b69983e30625b3cc1d182d2d8e60d8c1496c3304c6034b5f981e301a5adcc1118092d666058c0496af2ffc5fc4b5597fa2fda5a9cbfb17e92d3e5f88bea969b2fbc5f44b4b97da2f9a5a4cbe517b12d165ef8bd496872f6c5e94b4197c22f4259fcbdb17a12cf65e48bc496732dcc5b74b3796e62ea259acb9f172d2cce5cd8b94965f2e445c54b2d971a2e1a56ccb8315b12b5e5c28ad696572dfc56b4acf97022b3a593cb7d159d2c965b58b6296472db45b04b2196d22d8258ecb6716bd2c6e5ac8b4e96332d6c5a64b1796aa2d3258acb5516952c4e5ab8b4896232d4c5a44b0f96862ce2585cb45166d2c2659f8b36960f2cf459a4b0596822cca581cb2f164d2bfe5978b2495fb2cb45914afb96562c8257bcb1d162d2bd658e8b1495e72c6c5894af196362c42577cb19161d2bb65858afe95d72c1c57f4ae996122bf2573cb0515f92b965818afa95c72bdc5784ae195ea2bba56acaf315d92b4e5758ae495a32ba45714acd95ce2b82564cac915a92b0e5618ad2958b2b345624ac795a22b1a43fc87f16ed2de662f8b7798b6314a5bacc5718a52dc65e58bc716e12dce5df8bba96e32e9c5d78bac96df2ecc5d64ac195822e8256ecac117452b6e5ce8b9295b32de45b94ad796ee2dc2567cb7516dd2b2656e8ad895872b6c56b4abf959e2b0c55f4ac5958a2afa561cac915852b1e5638ac2975f2edc5d84ba9976a2ec25d3cbc117792b065d48ba6957f2b0455f4bad975e2eb2659c3871965326e4ce8c9a9af71e146bd4e77912e2a8a6d8c033154620146d84e75955a2ac473987d10f9a0dcc1bd8aa51a861e9430488bc9ce7119423487c1154939962bc85851cc920ee6798a92821f043c54f483395461efc7204669906619a441d4e718fb239660498cd88757391c1d583391552246c72c4d578e9a1d2c6ab4e6f84760a7a736caab1b9e202c40287f319e22aa26e7caab103621c43e28da506762a8a234c74f0e9611a423284671b9d39ae55188050f2139a63848914912f20146d144338866225c5514e6795460cec55682ef050a138c732ccf10d5909d613a80769cc724744a687dd1c41363655288a50f4908ae11580768eb32a4c5438a830e9e1d345538d8d0f6e218442c86130da21b5c3ac866c9cc334ec72fc8ab053d39763b987229ab71d3c3a68aa7109a356a72dc1e31525396642f8dda9caf12b447f4e558c261eda6ebcdcd1a790dc61b88dd69ca7249c3f24e518d3234f2727c37119e939363a7874d0e9601f417682e305d22a8c5538aa50f4a1ea430986a111ba1eda169c2d300ed332e5438a8310ea25ec6654e4b8726351a663c171198d39260b88a989c8f0e9c5554e459336229c71d464d9552249c3bf874d0c9a21743f246498c92029a6b7cd6f1545390e54c8055095205c410081629c831d343a587931545084610880129c7f1a943558129151938f634e814c9c7725643aa89789ae311d46b84e398c0638e26fac74d0e9637d271cc74d0e96223c3cc4e378c5e186471ac74f0e9a2a9c719c8c10f6d38c60b88201043d38be2568d6a9c5b24744aa416b8bbe05ac2f14e2b8e9e1d3425684a91b6538a62c585ac9c4f077c10d4e2582ee076410d496184022a62351c2310441163e5598ab10fa200242c7896081cf2a3454e87cd0bfa2a2c07386a2887f10fc3a6874b085610b45518a8d0f8e180c3c94e0f83ba383a711c20118d938864cf891d12a535be3018d6e9c3f049c546415f806a00c40178d6f1519053e0af814e8e1f1a6465a871b0e1d383e7078a9c9c3b1e9c5524df18efe1d342958df09c3724242ed839f10e935d6553874f0e9a12d46e48d750f7536f60038a87150636f46764e19954e21343dd4d338bf2176a285c1dd0372142c69946ad954e2ab43a7874d098a1c843568ab29c2f1a643684e138a62384a356c84d0d59385612783e69c2714941f34e1180aa2a626b3cbf518122fec6098d669c1f078c0f48a930d321c2a706c6110dc5382e3528a988c9f1a643ad870a814b193c0524d1b82e6346a704c7810f6d220e3a7874b08ca11a423388829c0f1aac0944e05892a124c6d74d2d955a369c3e687cf0e9a1d2c55187910f8a34b444e410395322a3400087cf1516040c3584c6595562ab40bf80d5074e13bc2628c65093612645598e03953238063b68dee9bff126c24c8a990d8e1b926fec95912f1342e0198d0a8d0b1a143364dd98efe1d346ec4df18a5e37c45544dfb923a25426d6caad156237043e887cd0e9e1d2c55287a5117a18243d487bf0f0236b26fcc9a1123a25326fbc0cf01a234426fac6010f3137ce3bf874d155224846f8c6470fcd0a5616282cd00be0a541344def8d4a1b8a6f6c6470c86219a6cbc4c318ca365a6eacaa90c8e37526f5c4ef076537a6555839f073221cc3c28aa69bcf080c2ed4de59556003c6374dd58efe1d346ea4de3858a378616b81628d5f2a3400087cf15161aba6d4c0db1b51353e4618d4e992b01bc10e4c7f95561a3c63f40a380022a1c0518c9498ff31fc5554ddf92b237763b489949bb71dfc3a6871d8fd62aa233cc001150e1c7433c86509bb32aa432387e89baf11d42d34dd58fda))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x20b441383b3054a28141bf844505152e9e5d08aa3100a36da5d1c90d12a12e8627284ef0fe62684544800315022a143a7874d0476134c677826f1b4a2014123824f154e21343dc861900b2183c43e887300ee2e7c41683b3172f00f402080bf07120dfc06149699016225c6778aa28fe72aa43f9881a927b2ab4175817f09a62a3444b8cef09ca131435684991532130c2358a931ce62dec20c872104fa15e4142808b0d0e24f40d981b9153e2a7435285ff196924f624c8a99152626840bf8a871506087410d87770ec62e644b98975128e14744a1895710f615b442983db0cda2a7c3468e3f10e218ac3cb468789322a64549849b13420c1c3ba8b99173e214c343898f123a247c49e8a9f10e606cc312856d0da2143c448408b89a62dec55682eb134205fc677828509ca130c26287210d5a1064739846b093612645498a99011621ac4368a9f0d4a1db437186190c3a2024438486d834e06ac10f8a9d0ec624344b9486b89322a64549849b13420c1c14e877517322e7c4298687101221ca3bac75512d22e7c4298990853b268430e862510da21ac14e43078ed21dd45cf429d8dc626444b489650da21adc4a5408b955a0bac0bf84d319de139426286ad09322a64261846b1526126c24784611ce62dec20c844106260a1411d89a11512000c5408a85043a086c3bb81cb0ec62e64045836506ea0ddc14e897304ea242c487890d009e032c54e80c307d2023c183880905ea206a045ca930ec626845438a83172e2e6c5cf897312ea242c487890d12ae0c0c54e866d0126022c34686050cfd2e7e5438a83173b207c415866c973726844298687101221ca5ccc49915322a4c6ff86c70c261b525cbca930ec6072c54c877713422a240018a81150a187431286e30da21a9435b8699153e2a740fc880903b6206c4a5890b121e0c345cac2f305ea0fa25bdcaad05d605fc5588e751ce6130c27584e709de13945bd8db1151a39dc502cdb1151a202c036803500ca2684018823b053e1a3c39e88090cb21f0440d8da304da091c553884d10fa21cc41183b3140a2e4e18b830a96f72dec55188051b6d2e463b987230d56040a5bdc4e509de138c4d08a8900062a04542823b09a633bc13787c5100a206c123824f154e154442688cd1a8e2a6430c805910e603541d9807707120dfc01e80410186075c0f9821e8f5f1d3c3a587ae96cb2aac556846b06d2130c5aec4ef1c8d2d4620883e68f5f2a943d387af0f512d1e552874f0e9618ac69b4b3b955a0bbc1a6842b154a13fc6a187c10832181c2618ccb0b0a25642b185090a2225da598c7cd0f9e227c3e2878f10e12ca61b48cef0796391a58fce47163e0ea2592c23b08fd2c8e55288b10f49202e40584d31b462a8a590c3a906de2c7e1b483850d412c6e55186270c5e355c3cd8e4096331e0c5534b179526224634c8a9c911b06d46d446af950e2a0c6778cf1154a2aa441788211236263c4ca885d19d91aa606a8aaf0efe1d342778e4707520da43508385071e2aa448d87fb0fd51a9e1a28aad05de1dfc3a684c309de139472383a906d21a841c786a7070a2aa448d87f70fd51a9e1338cf11552246c3fd83268d432a943a7874d0e962a9c6838d9a8b3b010c14f4553879a0eca2a8c74f0e9a386227fcaa5104e1e9227ec623001a1d3c3a5837306f63502278caa30d221e6c6a244d7835e3212269c80b0676206a219c433112513463578a9e899f1a8455144b9951a121e35386a88907223444844798c022a8a20cc8a908f10f8e2a983e287ef12e41f143f5890e0f8a1f9c3f707c50fc61fa83e287df0fcc1f143ed87e20f8a1f5c3ef07c50a461f683e2823b0fac1f140b98b3a02e2062c2910171016e08e80b880af031405c404980b6015a022c049008903f607e80448027154400944178906004a147c28f002507260e480128233046400940fb81f6004a055c0ab0025016e02d801280930124009441589fe13f2203c4170829101620c8414880313c42004403880a10021eac40708010ef6201840086c30f541b040cd89ae033213dc27b019909e61de80cc845f08bc06640c984f2032203bc4d300ed0ee61dc8076804b1344012427384e600921dbc3b7004908a61148024803b133c00e427184e200721dac3b500392c4e5898b5096232c445a84b1396322d1a588cb13168d2c3e58d8b46961b2c5c5a34b0b96222d1a583cb0b16752c165828b3a96072c3c5984b01960e2cc257ccaf916512bfe57f8b2895fb2bf45944afb95f62ca257ccb03163d2bde57b8b0c95e72bcc5864aef95de2c32576caed16012ba65748b0095db2bb457c4ae995d22be2575caeb15f12b9e5738af895cb2b9457c4b1d96ca2c8c5ae4adf964a2d7256dcb2116b92b5e58e8b5c95a72b5c5bd4acf959e2dea568cad315bd2b365688ade95972b3456f4ac195822e62563cac715952b065608ada96672b045994b7196e22f0a59ecb3d17852dc65b88bb896732ce45dc4b37966e2ee20c8c19118d121fe43f8c5c97172e2c62e4b7596ea317243fc87f18a92de65bc8c5497172e2c62a4b7596ea313243fc87f18992de65bc8c4c970f2e1c6264b4d969a2f8a5a5cb4b17c52d265a48be296832d045eb4b8d97ba2f5a5a2cb4517992d0e5a18bcc96c32d846044b5b96b630225c1cb83187d2dfe5bf8c3e96eb31845ba4b8b98c2) (ReplayFast.packedGroup 6 0x13a455287c10fe62684108803500be36c4546880b112e2a8c6068031005a091c136868f1012196c11e88c90a3a21cc43e838506de0eca28ec2e51512000c5408a85108e215442682c5065a12242478d048423084455188051b6d0846556808b05d605fc17284c309ca13bc55287c10fe62684544800315022a145438a8309a6091c678826f100a08fc108838507660d8c73a836f06da1ebc31080470c0e21f403b884310a6013c029866d017e030a108caad01160bac0bf82e5098613943f984d319e2201455287c11342084441387af0c42373a108caad05ca022c175817f0986139426987f3048e09bc11f8cf1100a147454685c309c62a943e089a10fa21f343a7874b156239d46d6881d105208443d388bd0c2a28d40f18d530b4e06bc28b87079bf62a7a30ac4e509a61fcc123826f047a08fc6788805000214745468aa50f8226845438a8301fa06bc0df81b5037a2a7c54e891d0d1e180432c895110e63314383870910a6213402c86151b0a1b6a07ec4d909c62a240018a81150a387c10d81dd03ce2a7434f80f301f603f4027807684232ac42e184e30f822a240018a81150a2a1c5418621008e182443980771526214c027805500a6078c6a9866d04222a642d5821f035e02fc3b485d1041d14763f9880b112e33c2175ce731562106427f408b955a05fc175808b0d0e147455386ad0aa2233426c84e5153225a454684d70e6a2a7a28ec08b0d0e2dec55682eb0fe626840bf851d01aa0ce45d383c9079613bc39e8da519e2130c2628721151a201420c8e7308d607045d4821b1bea36dc51d894112e51476045868716f62ab417587f3134205fc5438a830a3a01e4033873d0cce1cec3a18a8d1b6e2a74073823b09a6091c5cd826f10ee21c413e84e51086214c3128da909862a4c20c86d70da21d8433646879b621cf4546451d8a3a2a8c4028db68a3b022c5bd8aad05d61fcc4d0817f150e2a0c11d84d31742091c26184c504de1064739846b09320a145498a990e7a2a3443581c1043a086c3bb876312e625d45cc89450e2e24f2045cb7b155a0bac3f989a102fe022c19e851d006a01b46d88a8d112e2a8c018823b0d1e202432c8687154e1ab4426878509d613bc272887d10e609b4412882d140e2e4c1d946878a3a36c45468897154600c4347823b00da1fcc045833d16f62ab4175817f048e09b42bc83cb09ca2e9c26184c50e42106423586868a3b022c5bd8aad05d605fc3a7874d0a3a035444d8aa70d5a21343c287b91742185c4a3caa3100a355a44dcb7b14ee29e406a87f3067a2ab417589a102fe2e9c1e483cb09de25a467884c3098a2a344028a5114de11ac0df87911752086c4a18a3d12e514764d0851d00f220245d6851d01a620246db823b00ce01e43f9808b067a2dec55682eb134205fc0008a87048e09bc2bc827d09ca130c2628721083211ac24d849915321a1c5468b9b037e21dc438812910a6211c30e862b0cb62324328876d0d561b8a343c4991532126c40487f3067a26840008a870bfe1a1c32d887710e22324502451d96f62ab417589a102fe1d3c3a6851d154e1ab442687850f722e8430c8aa3100a21ca28ec51d0116268444d894715462c6c3e28baa928f2a340df87f3067a2dec55682eb134205fc5438a8304762e8412384c3098a09bc20c8e7308d612641428a931532087410d87630eee25cc4ba8b99128e243449ec95710f6039c42986d10c0a19b244dc51d16f62ab40bf886b154620146db486b955a0bac5d08b9b09861314390804308322ea228ec7f301160cf45bd8aad05d626840bf8a871506225c4b48aa31cca399c272893d0986131439086ad037e28cc20c846b0936126410e821b0d0e2a645108a1f173225cc4ba89470a3a255c43d856d10a60f6c3368a9f0d1a1a94438861d0dc5022e5bd89a1155a05fc045807900ce01b406a80d3101236dc435889b17362eb6553884d0f0a21ca5cdc827105a134c11d8aad05d61fcc123826f0562139414f84c50e4210642358ba8913720244d087cd00021f3c543887110f618ac3e28853108e196c44d88c91bf21942435c08b01a6202406a806d00f22dec55682eb134205fc0008a8712d217fc272865b0986131439086ad11921064235849b09322a64435887110f6281630e8853108e3804328486b955a126454c8a9309362684183829d0eea2e6c5cc8b9e81172dec55682eb0fe626840bf8a8900062a045428a050986131422087210d5a1064230846b091e022c01a8db1151a202c44b8aa3006200b4014823b048e0f9c136868f10120bd41e583370cb62e9c464886b10f6211c42a832c8117022c55188051b6d022e55682eb02fe2dec50284c50d5a126454c84c308d62a4c20c87210fe626845438a830476134c123826f07962e9c04587c5100a225c5d4897b10e221ec30c868d108625f633687691bfd022e3f98aad05d605fc5bd8a050d5a134c11d824704de0f2c5d3893d050a1314261846b1ce6106439087cd0f9e022c44d8ba9101226846fc894b129a21ec54f890d12fa06bc54e8e2712e92ea624c8a991526126c4d083070eea2e645cf88530c16263c371891d09a12e9e1b48385076528163f989a11512000c5408a850e9e13ac27384ef09ca2e9c0328db1151a202c44b8aa3005a00a411d828f04da1a3c4048247154e21343c2887d10e6))) ((.seq (ReplayFast.packedGroup 6 0x243c04c8a9d0c7a193a046c04500662a34014802d150e2a2c03c8aab068a08ec55682f102fe03541b4808b09de130c2328ab113322b7459a8b2f08d62a4c2308441098a017c01a80651512000c5408a8500121d343a5808d04ba22541d58ad31a7a18bc30e86250f062b6c34c8ac7154e2c5454e8ac9091e31945818ad107ce2a7c57f8ae303022bd437e8aec811b01140168a8115122a14001802904aa00c4543800100f22aac1a2823b155a0bc40bf80d506d2022c27784c308ca2ac44cc846b08c211b422084c507a60f2c1e683d1006a01943a7874d04da10341f3808d06962a9c12988cf0f760bd43db886310b6218430c865b11921944195891d05850d2e11d8a930e9e1d2c24c8247056a2a6415286090f5a20bc3d587550ed22e62046c04500522a04542802d155a05fc03c8aab05e203541b4808b09de11040018a8909861184262823b07960d14136840d07ce09540188033151a1194558899908d62a4c23683d307a20f2402f803500ca1d3c3a6862f0c3a189432d8ac711922b245688ae315d602345538253119e1eec17a87e310c60cac48f82c38a4a13cc4a8890b0619023630e8add166a2cbc56c8ab115560da455682f101aa05fc3a7874b05860ad463287d3153e1e744368b1d15ee2c545838afe808b2ab403c8aab05e203540bf808d0fee2a940228aa30d4e1efc27784c311062ac43d7861f099e25246ab4045811a199c556807915560bc40bf80d50fee0d2c04584ef098a130c1e583bf07920d14552808d008a2ac430a84190f4a208441784c90f7e0eac54687610382049c0a4821a8fef0234556807915560bc406a817f06d2022c1e483bf09de130c262846d08ca11ac558873d0ec32a4c54681c1043a086c0948e1f0ec6058454c88d10eee1984368861304221d1e71f86e28cc31a7c073408d955a01e455582f101aa05fc0468aa50cc22a8c3df86a709de130c4418ab10f5e187c26787178f36355a353caa515461efc555808b06de0c445a38b1f1aae1fdc5544661811a2a94556807915560bc406a817f068a0d2c04583cb09de130c26286610d4e2ac420c86150f4a2084417880d09911abe28085250ad91a9e5568aab05e205fc27784c3068a220c6cc87fb15511986556807915560bc40bf80d5011a0d2c04584ef098a130c1e583bf07920d1455280451562266420c87a5104220bc30a8c71093612642648a990f7e1ebc1d586210c262a34108891d0eda263c4ca86e31b7a06f471f4615954a1d3c3a68aa70f02233c72a87ae8993266455684c5150e2a0c638849b09321abc6b18a98808b2ab427784c509860f2c544800315022a145438a830efe1d34441846908ce352413282671b3218743128a93154e08fc160824b155212641dc891b0fd6215c42e8a99008a02ec4be434b95560dac1b78ab10d4e064e20c87a4811b2ab403c8aab05e203540bf836901160f241df84ef0986131422084651562064c551880d154603543c8889511462a344cc817f0c3a1e0c553849b09322a64108891d0eda1b8c0468e3e84232a645468a9f09a206bc37187770439064e55580d505e20d14594880d150e2aac17880d506d2022c1e58345047609bc2068b2908ca2ac44cc8add166a2cbc56c846b08c211b41df83c902fe2a240018a81150a2a0c3a7874b15be0844554891b1bb6216c42b885d154e126c24c82b50582092c54c83b9007a0f9c1a58b0f160e2bfc1d58df30326134430c86891ac21b8a0c9ca8d152605fc0048a87151637cc3008a9f158a06bc5618129043a086c57b8acd032607f43b18ae115d22e6437d43ab8e9a1d2c44a86030f310d2e48d8aab068a2664317862b0f1a33e44aa8501148e243423f8a9d010a280c32c4211881a08ec4cc83bf1512000c5408a850e9e1dfc3a6874b048e093c5538783119e1edc30c861700b21844562879907722a645618895007a0a645668a8d07ce2b8426b82f515ce2a7c589891d160a2bf4579808d836a06fc5d18a9c81172aac723834b075501e6556817f0bfa2a1c4d087f301162a943e082eb011a1a1c1c484e5042201e403980d501a61c1c423884d0cce1cec39a8ab7154e36dc4388a9d153e091c26988290146099c6dd8c670cc10e2655684c309920b9455388cf0aa1084639e84e3151a070410d873b153a039c71281dd03be2a4c6708ab0811b2ab404582eb154a1f043f989a102fe2a240018a81150a2a1c541874f0e9a1d2c1088aa70aa2213446687b9119e186430b80590c26183c26487af0f5213bc5588e75103a20a433680bf128e0bbc26987070c2a0194018802d0052202432c887307660e241bf80c303ce023426a470781aa2024439461589ca136427785c309c601dc55287c10e961d3c3d4881d15062a1c414866d017e1ebc54c87f31342134c404887307660e1c1c4837f0c2a225c546810309ae2a7c48e876513261d1c394461595622a240018a81150a0994133823f049e185406180c70b4e087c2848517034e1c1a30aca8900062a04542821b1aa6079c0224211955a022c1758aa50f821fcc4d0817f1512000c5408a85150e2a0c17284c309d21394276821100f201b403080d5019e03440698e6d103a20a44048db710e6134c1238853108e2154426826f1b7619b4162823d0cb602fc244848f11922e541964211955a022c175817f05ca130c27684e509de) (ReplayFast.packedGroup 6 0xbbc19d817f156239d428b829d0b4e16dc2df85c3098e126c24981a701a61c1c42a86a6834f086c0d3821e853b07740f18b1680ef2ab401784331cd610c4546889705de10ac4d0817f0f9a17f411d80770c5a003431487950d2a1bb454c8a9309320154021829d0d0e00c440486590cb6252c6fc8a9f0d7e1c2421d429d8fe6091c19d89a104d60b6c13a870710aa2134162407790122ab401784331cd610c421589a100022a1c03b80350d0e00c44a5894d1bf234f448d868f0cb2196c3ed87091192011431a865084ef21dc1838965132103f6553884d0f0a19e203bc0fd155a00bc2198e6b047610c4546889705de10ac3f9833b134201dc25d879d048e09ac142827706260b6c1e583370d1e1cf42ff894b129a37e435e890d12362a7c54e81ab053a0b0c06987070146196a161ca9f12361a3c3f989a1174e0f5c43988551302021a14eca9d153e06ac4d085ff0e7a1a3c235846d0f0a0a7403080d501a60b2414b82c2853b18940878a9f13421fcc2ff873d0d1e2a4c0bf8ba71aa2087410d83d70eee1d8c36a86df010e0a7437e479d951a1cf45538785109a351c30b8551119a2a346fc810f0d7901de07e8aad005e10cc735823b08622a3444b82ef08561fcc19d817f00ee09ac27284c70e7a17fc6fc86bd021e23442a8849909261f4c54689a10f9a17f43a7874b0d1e1cf42ff894b1bf234f4486879d0876209c30488b10f591f4e54c862f0c3a18ac3e08e010f3b225c735823b0fe60cec135833707960ac413b89a10e7a253448d879d00ce034c15182b90d4d1e763f989a1174e021c42a82b910ee20b41534077955a00bc2198e6b05de1fcc19d89a102fe2a240018a81150a091c1278aa70aa221343c288cf1a8e131c30c80590c1e13bc439887d0e0e2e7c1b483b3172e01da366c03d0082030a07ecaad005e10cc735823b08622a3444b82ef08561fcc19d89a102fe2ac473a8e730d9a09ac1238aa70aa2233c26385c301f91b364d085b901fb2ac4546873d0bfe252c69e851719ea169c54981dd112100be556817f0e9e1d2c017800d0c4613c417780fd155603543668aa50f5e1ea4558836f08d2335c04546cd89e22aac1a28aad05de186c006874f0e9a0da45b2808b152613bc34984c51532127624e84991b3d03f6556802f09e20bbc311800d02fe1f443e6874f0e961fcc2698795048e1e7455282eb0f5e1e9c3d48ab1117a208c40e88290d261bb436683891532040c54684d909ca36c467887d309ae201411f823d153e247407e87350fc503f654680d3037a03f23f1ca9f0c5218b45438a830ca6196c02286430cda1be43b287288f3b1fcc01784f10f2a091c2698aad05de08ec3ce87d384de09b46d8889715191e763ca8aad02fe13943ce849915321a4c549846b09851eae413882d053d1e762728aad02fe13123cac61b001a2a9c4268d468ec311b42358a930cc21b5a38bcab108da11ac4b9875b15251bf642a887a8cf3351c30c8872810f2a7c35381b1013a02bc33c80870cc91a9e32d88c90cf32a7c05183290cf2247c4c742c3953a2aac0008a870cb619644648093058621ec42988470ca224744a8890b121e0c0a161ca9d012617f44158d3119b101e63ad8e16808b17f472c8a9c805f011401a802f154a02a4046807881532a8c41987bf0e2d01e60178aa5008a017c556807915560bc406a817f1512000c5408a85068a00cc0168029151a0a3c161880d0ff62aa405484c907960f4c27784c3098a11042348ab10c2a10643d78385048e123c3d2861304da20c411e8c6507ce2a7c327c2f50a7e0cba264caab01160cc61b78b1e81532aa45558345154a2ab417880d502fe000c540874f0c3a1e045538385048e0ea41e783d309de0b2c220828d06c60bcc632832d065e02a454f42c3805e2a9419887bf05850cc6556817f00f22aac17880d5005e0d141a584ef0882131426183d3008a00c40198a8d005200b455280351512000c5408a8508d22ac44cc861508321ebc1088c71091e126c24c87a50c42184c3038609153220c432d8a9318ca23242318a9f07ce132412382f506610d2e555808b07520dbc10886a0858701140168a8115122a140018029051e00c40198a8d00f22aac1a2802f154a017c01a8aad05e203540bf862f0c3a1e0432d8659154e232410883a9079e0f2c1e984ef098613142208c71091e126c24c8a990586266420c87a5106220bc6328a9f0696132655487ab1236377a1a5caa715022a245428003051e1d3c123826d059608f414683e705e60cc629f833085872aac553821105e2000c540874f15620dac6e087d90ce620dc00280c10f560a3412382ca84230e141c78aa91236376a017c045155a01e455582f101aa05fc1b4808b079213bc262802f0cce0234551803502fe1d343a587910f2a225430e8783154e126c24c873504210236019873d151900be0468aa3101a023458d8aa3155a01e455582f102fe03541b4808b09de130c2328ab1133213141e48045006a1d343a587910f2a225430e8783151a2a9c0178c710936126432d8a9904221db448e8df30c8e190c4c78995070a255c434408d955a01e455582f102fe03541b4808b09de130c2358a9308ca2ac42308441098a0f2c1e880451512000c5408a8504760d14019802d00522a34046880d0ff6200c1368aa9081a0f9c17a830b061a))))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0xe242e185850b4e158c0ee81e9053a07140e181b3153a2a7c34785ff0d761b0c44f878f194231e438d89170e2500be556817f0e9e1d2c0178077155603541788087001a186c31184f108622a3434a86ed15322a4c056808b09de052c263846b08de38720a5c74f0e9a1272056c36b06d20f5a043caad005e10cc04384310829021e556807715560354017817f151a021c056873d006a2a3455684331a7a1af44cc805f006a01945568aab05e210cc20a842b04c6109420e8031005a00a412f825b19c62aa426483d1079a0f3c1e984ef029612ec0a78183034a0da40c041a59552266454487cd000617f45408a850e9e1d3455287810f5e184c3048a930876115c68c83e7123a247c17a810f065e23341c587bc8307327c55341819512000c5408a8508aa11ac1f38a9305ea1a6418685071539053e401890b1295052e4cc8ce315522ab41788a890f9a000c2fe8a81150a131c0a5836f06d22c8c30a843b09120e1468c83e7123e349a0a5c99919c62aa420a82f11512000c5408a8502960aa412b861509120b0c1c283e710060bd418684f3065d052e5548a8115122a14001828f08960f9c17a814b065e247c2798953129a1f74186414b80062a043a7837f070a0a2a056ca8d155a01dc55582f101aa05fc558836b01160f2405687390e82364c54e40ad955a01dc55580d505e22ac41b5808b0792021c01a8a8d005e10cc0bf8d3d0d7a0a740d38a9f0d4a01dc55580d5155a0bc4558836b01160f2454c8e3102fe087c0d38a9f0ee62474017821b0ac20f3c2e0805f08662a243e8800315021f3c54280ad082a098c212841d005a00a412d81c9038e145468785ad097635242298aa711aa0b141f3838f0b222632043ca8d0e7a2ab40178077151a053c2ff84331a7a1af4043841909760fec2ff89990bfa2aac17880d5086605fc3e68415085610740c08aa50f4a0dbc04583cf19c62aa40a5891d0d4a346454c843b0c121ebc3c08aa7048e0e146be414b87922a9420c87a5105e208412b85fd090e266406a87cd150e2a0c3a7874d153e043c0d385a50296233430887810f7a330c4308a93087619b40f2890d1bf9052e4cc8ce31552095c20a8345154e1a9c123823f000217f455385a507a60f3c20c899915121f340018a81150a1d3c1c28211059a0a3c20b8445051a11ec1f382f3029614fc21d832f123634620c0caab082a0d1420c899905e203540bf8a890fa21f340018a810f9e2a141b4845508d608ec045887f15260f441e58c4b0d321a6c5c28a9d16fa2dbc5b48181030624744a9894d0fba243c3fd880d061a2aa437e826a83072aac06a808b07960f2420a8345090e26643a7874d153e043c0d381ab03a6077c10e81f9034a060c3438aa7119a35320d2c3cb152610541a28a89000217f45408a85150e2a0c3a7874d151618bc31286a70daa2a9c36386df0f061eec5b0826b10b621846008aa916a6093c5a68b4116e106062fe808f007a0ed2043c14f13322a34556807715560bc4017843302fe34f435e848703022a94054842b068a069426386150932124c244849b15321a9412b8aab154a02a41a2841d084a10ac17880d50866021c1a542578c4218bc3d7408787a60eec54f83451512000c0008a81150a1a9c12b823f010e1fec554838504220eae32783e68423013c05083b6810f03544a682111236021c554434b95560bc41a587b3063b1fec55441a59556035427786a906de391a0c0caad00ee2aac17880d5005e05fc1b4808b09de131c2048aab01aa0bc41b4808b07960f242438999086605fc3a7874d082a10ac21283450476146454f810f0302069c46881830d0e35345534183953e2aac1a280d501160f2c1e383d1133225344a583ab1236247c485890d121e09ac5548a9d171e0c340d58183063a069228ccaab082a0d14178808b07960f444cc8a8900062a04542891d0d4a34644a9894d15322a743ee85190ff620342458b8f061a2aa4135808f0dfb0bd470a41818866105454f810f11a2060220acaa3101a1e420c0c62f08120f2c1e6836905e210cc544800315022a14004874f0e9a10ac212834504761a9c55387830f761e04135885b054e0a7c554844b008600f41278a93051e0f9c34c828b05ea14fc54e835f0a0e060420a46a7868a0f4c1e58687129a0b0c48d891f155202746c146878ff62034554824704d50b0e1a2894d0cb6246c48f88c91b062aa20a7ca8d155a01dc55582f101aa00bc219817f15620dac04583c9079e13bc39e814f097611a44418d491b82119c442862f0c562a8c5538a931a7a1af414e86990436069c54e8a9f036e24743528a9900aa0b0c3fd8aa91b1e3422161c659129e1f6c3398044829f01dc5558a8d155a03541788ab106d6022c39e84ef078217041e4802f086605fc26385ff15622a3469e86bd053a169c10f81a70a2a2a7c54e86a50d3a1a6454c814f152501de556802f08661f443e6874f0e9639ac2188a8d00ee2a9417587c10586188c37686798f5e22f43d342c390120b0a31ac90d0b7f1d4c4bb42c3955a00bc2198e6b086210ac161879c87af1ebc55842c380ee2a943e08aad005e10cc7358431151a10ac4d087cd0bfa1cf42ff8d3d12960b0c3d7890d0c1210ea161caad005e10cc735842b08622a3439e8df9153e26844a6891b129617fc34787f3048e01dc55287c105d6) ((.seq (ReplayFast.packedGroup 6 0x25163e386f1111e22fa449c483111e04a21a0c3410a562514178889292eb10dc1768893031d1cae395877492d305d402183b8894f129c203409d91920274656496580aa378a04cc30b01320c3240bc71f102e24b22a5c5350a9625324a4c2e3199d18fe339863e928f003c63947398e7232c24a2c42d0ac925064c089870e451cbe3978cea927b035410e490592ae33b2481c8c711f923661fc82f691ab19cc33648bd849609aa458c8c31c01226e43585689127160c659489180ea01c4402487b801e26a465e48798d4a21b63958cb490d715dc11048418a5a15a2229c385048e0ea41e5826686b71a947034101820209ca104c78508a505b62f0835b0bb5042608484b8825b01c4030806d041203fc0b1816d0259140e28185250ad1006e44786f10d75005e00d801704c920f6014824f04cd02de5af8c0116a62d3459f8b41169602dc0a7483190a62e723d1c7c1104e1e8a411c80918dd0b961728493098d202e482800d120520161a3836b074d1ece0bb81e319b51c5641382ef04761eca0edc0d103b6089a103c2070e291fb62ee83330bc11c5638a858d0fd91fde080804d02c51fb619985dc8fc7097427081728fbb14ac2a3894c8fa714ac2a389508f7b12342a085da8f67010c2358377053d04de09b86c88f3b248c3f54799808633423c4c87310e2212441f86770cd91dde284856c8e0f1e143bb401f803e008c162439782a601740b2420d8e2a08341ce8397018508362ed816b0e2a0834383477d86960edc2d84777908a21ca386c5050b0e16c237fc70d0dfe1c2a373c87910e620f44d7420b8dc6082c37347758df21d4c38947418eba19fa2cec46b0b39082e10586f70ef907b60f6803f02991c863028d848e2f0d9c71447158b1a081c2f047078b16030a37ec20915711ab623b84750da11aa61f9828a8d4f16cc0a6464f907e207c43d460b909e3322264c84b099116960ba846f0299117e4d989b085a30b2c16882c88803031414543e582f234fa121c0c307d20f94121851308bd03c61f480c301e210022c8c17d191514e634e86c28a3b0e7c0b545198dc61bac40c82c289e703a406144c990a20e8c55d445f81d2117c200449d8952176a070c69f01c22a4a237c0df01ba0f9a229c84110e9002e38587150016245a204c0ff19fd0cf6295833d0ad507ae0f58c8a81fb010c07e43d786ce162c2d543bb8a0a0f9a1dbc58707cd0e2e295833d071314242b5437d804e0414094434b88a60d2a1a9c3531a050d2e2c485b0860f16241f342c3892e236213bcb7716d9098e01580dd025505ce0b98cdc84c32f3c5a180b1171909761048d80834b1e0c3c4414f96b62d5c5f940fd86fa0a7a03bc02f155a2aac03b82ef1546201c6964077805e2abc5568077001a18a407e88930856390207ecaab00ee03f455188071a8903f655580770f2a188c314800d155a00bc557817f0f9a1f3c1a6814f151a227401981bf01fa2ac43d781a509861314235849915261a4c54c41a5955e0d34272808b19dd053e55580770f2a188c006862d155a00bc557817f0d2a1bb454c8a930932015426285c309ce13a40a7899d0f5e08ec021846b0f5635ec43a884710aa3424554414f955a2ac473a8e730a1233ca03bc02f155601dc55188071a59021e3098e0080ef2aac556802f155e10ac0bf81a50d5a131424c8a9909361c84261834d00ee06fc07e8ab100661a3c043825d0af2053c12fc6010115097634782eb08d62a4c5588419133a2abc0c085630aca2a7428887171c760c1c5cf80bd10a6182c345898f0c8614e454f41a595562ab40178aaf08560d3403b81bf01fa2ac401984e5029e1a3c3008087011503f6556802f155e05fc7398509071216142b14077805e2abc1a68aad08562aac0bf8a8900062a04542877f0e9a01dc4ce81a5006a00b4014868f04be39cc175846b08321154230823b152603f435684c50e42123c24c849b07ce2a64280825d0116098455488470fea1fb4322827710f638ec5cf4261848e149413685790ad5097655684991532126c5498aab133a2abc21587cd0f9e2a1c541889f0f1e1e345988873193620ac18388530eea2e6433640fd95262aac018868f005200b402f803500ee2674546802f155e0d34556842b0f9a1f3c2c284e909da060454e873700f21a6431286bb113e1e3c12e8ca101fa21cc46488470a3a2aa212fcaab034a1a3c01a806500ee2674546802f155e0d34556842b02fe0e242c284e709ba136c2728181153a1cdc12f808b1a7a1af434c869d09722a4c0a681e504c22a944138b3b1af606cc1098aa7153e1a945d28a9884c32aac347899d047609b43d58d7b154e091c55488470fea21ea12fcaab0d1e01945568aaf08561f343e7889f16620984413882d053e2a92108c41903bf01e454941a5955601dc546802f155e0d34556842b02fe1a3c2ff80870116053c2bc84e509860bac2358a9303022a7439b8e50830306e468a414f95561a3c4ce8cef154a1f04413887110ea1fd44268aa919e22a9a045c74d0e961f144038798810f2aac4ce802f155e0d34556842b02fe1f343e78a871506227c3c7878d166203f44398c9b104e20ac4298847154a19b4554823b048e09bc2bc84e519ce130c2628a9f08d610643b28a930eaa2e6203bca8d005e2abc1a68aad085605fc3e687cf00122ac473a8e730a12) (ReplayFast.packedGroup 6 0x2a82047c00f0f862aac1b48aa480eb020c006862500fa2abc1aa807515461f1c3e287830f7e2ab45558aa7154a090401e836907f20f441e6829f0b3a11942368a931562023c03c8a8d02fa00ac21682bd01aa2a82047c355153a023c287880106050fe655583b1070a06b63fc8aa880eb020c5578355001a187403e8a8900062a143bf878b047e00b403a8aad001e1e1c3e18aab154e2a9401e8369035a107c2138437151a2c3c135824715422aa406a869f07a2160c1e682a505120a1c15982b709a60ee44cd88db02e22ac454c85091c022a7c0d985690a4e0fe417b87ef061906b603a8aad001e2aac3e18aa506d200b411f80830f162abc1aa807d04ca0f2c34f8aa080eb01d4555800f00ee2a8203ac02d01061e2c03e8aaf06aa08fc215826509ca0f2c43781ad0f1a218c0bc807511222a4c1b78b231561218e431836b06de2ac457b87a490c72abc1aa869f15411e3603e83690d3e2a820d6c02d00fa08fc215826507962a941b4869f1541020e03e874f0e9a020c55387810f061e143c38aa515462aac5568241005a045c1b4878d151a05f46ce8265079613941d8899910c61eea041c07d035a2a8c11f802d022e020c55287c30f822ab45558b13155e369c13285790796139458a8aa9116602444938929153e06cc55048b395562ab455288b307512c565558aad154a0e144a488b3875a01c41b5836f09862ac445987a49627020c55287c3005e2a82048c77f0e9a34e2041c1ad1546045c016823f00fa00f4048800f15560da40418b0707962a8406a83a6960f267c0078aab1546045c03e8cfd04d6091c554891b064e2a84269c483001e2aac1b487c3001a01f406a83af079a0a7c15284c1056e35ac1dc88c31c91020e048800f15560da43e1803d035a2a8c08b802d047e003430e807d0c5e2a240018a850efe2abc2698b070906107c2138437151a2c3c13582471542035434f83d10b060f341528289050e0adc1dc817102ee2a645498d4f11862ac47008509153e06cc2b4852707f20bdc187830d0106023c5638a9c961f003c555807d07961a7c5504b078122003c5558369035a2a8c08b802d047e01f413283cb15421a7e06a83a689a7003c55583691546045c03e843f04ca0f2c72380d5154102460d68aa3022e00b411f807d155a02443e08aab06d2134c6d382650796391c06a8aa089a700bc5504117869a0d1455784d315550246556803d035a2a8c016823f001a18ac312807d0c5e17f45838a8d02fa367413282b104fa005454e8b0f06d233ec2ce846508da2a4c558875b0da21a7c09382710256020c04881170ca62a7a587c07715412c1e0d6878d00ee2a823c6caad007a2a8c016823f001a189403e83690f1a2abc6d3826519f615e4232846b08da2ac45498079153a0604550478d805e2a820d6c00d0c56189430e807d0f8e1f143df8aad15562a941b48241007a2c1c3c6843316262c3c036806f00562a3464e88951c8e160c1e684ef0b3a0a7c2628a9308ca11b424c849b156201e454c8e01153a2a7c28781ad0ac52c4e3e28aab0f8e0d1c557802f15412c3e3e38aad16261f1c55684330f8a1efc5874b1382fe2a82587caab00fa0af406a8aa0857b2aac5528369155a0af47234b078f7e2a9401e82410f8a2aac1b487c7155a01f43c88345005a2a840bf80d5005e391c6d382bd879a13bc1dc82a5057a1312582c05507712c0e5c18b7716da2d9c5af8c0116a62d3454a8b3d002317f40008010915f1bb403c88a7115e227a071c17b01aa09d200ac015011e038c1384aff848e0154170827504dd2bf60bd81bf086e049a03ac07100ea0e9a0ddc1bb191d20661708c0c8d93206436443f184ca09ac21383f104a5228647f88a112012bde20c88a5098516fe48285bf0cd92bd64528aec95e701cc0368c810ac92bb600789a911f52ba626185c30b552b9e0ee81ab0441291e52385da844f176c2f5822695c32b645534495892a080465d4adf92fe1c6256cc2e11a112b362f5821c958f17fc63c468d90561a3400789a910e12b1602980cc8da71b4c31186d895872e1c5bf4abb954e0b846bf417582ea33a255cc2870d991d263e18748956f0e3417183a883d705d40f54a79847e08f453bc24d07cd29be11d830294a30dac28a85a6832f065c0c54a478bf6169a008cb3700222ce251eccef06d20f2c1d64a3b892a131a51ac029146700b45b84a21804e2dc250fcb7507be0642373c87313521b9a503c1bf0ac5281629e85870bbd280e27a83e693631a3c4d849b39a6615921f5c5170b4d04ee1f5813a93631fd44394357886e0d5a204c409153126be06d815c934300d4300826508f126762498aa7092a125c54c86110e9a1d3c3db48b788da22dc5524999919e2304262499385c633923ecca9d01261e94319c6330fb218fa06cc36f06d21e92040c08101b20f9a481c78712051aa635d8a9d0d322a4a01bc037089a0d7c3544137817e04da4c7c8c10f0e34324bec34512f91ed645587c311f504763c287b481ef047407b818a931b08ec1354963931a258c4c7498791920ca2466c73719691cce35287330d851ed630888cd0f6925f603a807100de0da4342ccfd07960e9a0f8c6890d09074e0e981f104411d2645288fa800f263c4ca80070e9219b2359c6c10d661aea16fc2df05120b3206bc0d7022125de34b88c71c19))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x5be54c80ff02de1d3c3a6840902c62a9c02c87871c650a56557850914de160c2b582598352158a0c4c7df1299007627384eb154a000c542877f0b3a0c1400e835d05ed03b602f82590589007627284e7154a2a2400185fd15022a14134824b05f200f414f801d08321a6c36840eb953a05fc5538aa500062a045498477008616740ec879905460a540a8818901d603b4228824b01012efe3a7874d1c092ef63e989510fbe2aa23c8cab30fa21f3c3c88cba912b2a8c5558a8900062a04542874d047628f4136802d005234023e2c2b304d1132e3e287850f822a9c55284930476344c2654791874a0e345b28b1d11ad0eb65558aa30f22228c44a8783151a2a9c0be838d09de0eb25aecaab02fe03545ae84cc8fb71f6c7344bbb9032030a5dccc6307652ede4408a9297672acc55788d90f9e00246ae83a517652ed66f484c8911b2a34019888c8763024c32c438b95662aac3e78009155e0e2c28488d90ad6160c1d88393176737644978dda91b337c446c4bb18126197a02bc057012921663a7874d154e1eec5438a8310b221843364baf886610b46e68796975b2a8c11d82ef1a2621fa5d5caab0c922acc6ae89090bea0eb21c5cdc50b060e2a5d4cab11512000c67a85ad0b4e34ec221847311fe0fcc4618e11174f2ac40018a810e9e16b42d38d3b088623fc46088c5058a0b241ca828c974710dc6e687f0974310cc21b8dd69467356454c8aa304760b9c5578ab30a562a24001874f0bb6177c25684a1094a23fc1a18419114e22946258a931706010c5bb8b6d16ce02dc519857905620cf4151850d0a0200da519caa304760b9c00085fd15022a145438a83107a28cc13240b795122a2c5af8c0116a62d3405b863716892e7e25c8112973714345ccc50107cd2e5e551823b05ce2aa45578ab30a562a240018a81150a1d3c28483730716337c2fc857f0af215ec2c08017061a20f4132826d17320a3c179831700ca35642ed85df153212842d1828b055125864b088fe814f2aa4551883d15662a240018a81150a091c678839917320ca401681fb0406232405580a692c32acc6ac8961172d2e665548aa3107a2acc544800315022a141238cf1073209b4694802d0bb608f424f84a307cd2e5e5598aa3095a23742ed839f1a8e184c5ca823b04da0c5c1864b958e9e1d2c70e4b93847609b201ac0350066329c5464a9791920cb2410c82115490c1e5598a8900062a0454285db0fda14ec1834a6f955619241d68e471aba0b8c6af8aa891b314b454f41598b060f4455786491562142454b856b047a14a40ac48b391861c120accab10a122ac45448003150a1dfc2e083d106060c2411d8aa50f86220454988b302b2116c2d687170b0e2362459cab11512000c542877f0e1a22ca382c8c50e09119621b847908c918f646486628127024c31e8a9c8fb31fec3fc8aaf08562a8a382cabb1531036654e80930bfa1f6406c8a6e82f305e455646418e0a19025c7caad098a31c4261899d154e11ac58d4b19955a13146388b1913392dee5588aad1cea39cc2d346418c8219c4022417d955a2aac178817d0e9e1d34262817318e236d424b8a99154e0e4c30887b70f021e0c5528aa3006628f25bacaad15560bc440284ef1b2d2d963a7874d071a0e4c6d94b3b8c8e1f9259cc38d1c9522663e687cf0f1e226259bca93173e229c36386d2966333bc44043f98f9a1f3c3c88dd311390d261a4834f07f12ca6544800315022a143a6825507ce094c227805502c92206552874f0e9622ac4404b1f8c22362a38ec77f0e9a15142a4871c963b2a9c3c286111a8d2c6e3c08aa487ab08f41ea417982f22a9411d859c962f2a342ff88e884f3014413c417382e62ab258ac5fb0bde16c43868037054d0d4e55781c306a5119e556874f0e9a0b942638d1b1b5d05e6556874f0e9a05e423382e51a36131c5538a99092e18447044b1382f211ac1b48deb098519261b78648904320846c64b0f870e0dac66a838a956b1f1c0474a1f99de0bac26648e9951a1a943cb47f188661fc43cb48db9aca2a72459c5b10b16162446c48918b8e17240b14837954a2aac558836b0e9e1d2c3d287a70f92181c41b487f9aea35646b684cc89ff13fc552464986d20dac324486f955e2a8c6b78807151a1fc42b28cb70b0639341b783ac90c7167435444ff914a13fa407caab05e2391c402836f06d219266c68ab089072a7c4938726811f1f0c0478aa504760d42219c48308662ab203fc07f0c911ff62fe8e7115391fc6216846515591e3655487f51ba91e2e6e8846911d234ba218c46b08ce10c233cc11706aa374a301c7c50fe1134e55287d10f9a1d3c3a5800d0c4619e223bc46b05d511b606a8aab00e601b440487f5155e2aa4673857919e10af621582bd15451196241843715461f1c7204439954e202420a8aab1aba2b6221ac7cd0f9e20244038155087222621a1c7d10f9a1f3c0048c4f0686287c43f44318f5e2ac2216c431085a10d420a8aae87f336dc555433f9a6a2aaa15ec74d0e9610b469086031519090620c84771561020e0418075101a0cfc551802d047e020c03a82bd04820fe4550802f01aa003c55543f986a200bc5504351954601f4007878715562a9c1c28247075e0f2c135433f810601d43fd8aa8856f0adc15242bd867e0d4440787fd1569090603a808f005e) (ReplayFast.packedGroup 6 0x2ab42568465151a17fc65784b9154200140078433055e187c58b8a9f1b9606cc10e461f855a17bc1578aa115661f443e78a991c86234c1008cc702c6156c02c85db10a2351a116caaf155a2a346b7834d0bfe1aec550800f0f9a17f45588509053a0d44119857708b62a7c4748a9902e208b41b9837b11021e946a18a93087634ec0238e3c845b16dc5588aad0b4e16b469d822d095a240222dc1b3108108b62c48587046a2a240018a81150a2a640b8820102c60174028804d1a220f9c05d808904590506324814107650d4654685ff0d762a8414e8bcb1c620c7e0fd8bc5153105066ae8bb30fea2aa2002cab308662ab45508aab0c9203543f88415068a0bb41d383c9000a1d0c39a873d153e2a340fd817b043900165598aa11556035421987f1082a0d14556864905da0e9c1e583c9000a26943a48aa50476050421b817b00660c7c6ac86871296243454e81b51c4a087454981fb114e2a7c47d8df30f8e0d4218fc4330fe210540a08437155a00144d28ab315422aac06a83450c920bb41d383c307922a647188201198e063409081af153a390c54f890d154e252c4a987870ff6249445f8aa9095a32aa0a0c4330fe210540028aad134a1d24552823b15662a8455580d5068a192417683a707960f0c1e083cd07922a342ff86bb194e12e40918b171ab22a7c0fd812502822aa418f8625072e088410e806902ee0a7c6b58a9311521b7c3b186d4872f10cc2b081ab0e722a7218fcaab15660e3455689a5082a0d1455080d50c921f342fe84ab11f631b445388d91246346421d414195660e3455686490a8a2ee425684ab128a35ac0328350824b2a8455981fb071a105455689a50e922a9411d82ed068a035432487fb101a2aa4123854504d62ee40328e2e82472ab43a48aa515422a647218e3102e208046638aa7031a1e1c54e88bf11f61a7434c84ad08322a4c1cb8141053d00165598aa11556035421987f1082a0d14556864905da0e9c1e983cb07820f3c2e083c915622f24002867d02f604946ac838d063e048c13cca9f035e334a091caab071a10cc20a8033154205ec2148421156203541a2864905da0e9c1e583c10b820f246f98247156a37d4135823b11022a4c6a981e3037a06bc09181b5043e2a740fa820304f2187c5ca8d3b0e1a0bfa13cc415047637cc55582ed068a09e43238c971242253c381872684f32a8455580d50c920e9c1e48ab111022a4c0f1821f040607d455283d3078217043a7874b1a5209e417f88c91a76196c31087a6863f2ab46ac8433082a00cc550817b085210845588a8900062a0454287fb101a0c7c5548a93048e2ad46a981e304d634a4091821f047e07d410182ff1a76116c45083e7095a231c313c04f15b10bfe5498ab11512000c5408a8507ae16ac0f6858907d109e61d383d30b82365419685c905fe16b2092c4330fe210545568ab315422aac06a83450c920bb41d383c90cfa00cc2148421000a0f2c1e180010f9e2a2c54c8e31198e07740f181bd024206bc0928a9d15261ac47218a9f154e1e1c440823b0d0637cc6fa826b127e1974313865f0c8e09e232ecaa107922aac06a8ab31c62077454e865d192e09e2341caa1155a2acc55580d5082a0d1432482ed074e0f2433e8cc7035e2a7c10087fb15520e1c13c8723126e24945dc84ad11f909e65598aab15520e1c55083c901aa38c40f381d7040217d4544800315022a14464864304f234440b587ed0a7638ac250886701820fa233ecaa1151a2f2c2ff81fb0402329c7058a9e800b2acc5508aab01aa10cc3f88415068a2ab432482ed074e0f2c1e48205179605ec019821d043e04840d781e3153e2a4c0028d59063e37cc1238ab5110237d44c6431f8ff620345548247156a09ac11d8880800b2a845598aab01aa081420a8345155a192417683a707922f2c0bd821f03c62a4c10e81af153e063454e81e9037a00cc1e583c307a22a647218aa70f0e220411d867d0ef6001437c86831be637d41c3826b127e1c4428b8911179a0c3430b831f1b112f3632c865d0c3237b46a3493f95662a8455580d5012618ec5e64683882a2ab45508ab3155603541a2864905da0e9c1e48bcb02f6087c0f18a93110208ec10e818d153a07a401983cb07a217d43fd8803101a2aa41358387179a24fc04987108cfb1a0c33e493f95662ab449f851711fa0c34256831b0bb52f361c383a707a217d423f830b0b3e0c6c0b54bcb95422a342ff86bb053a38c4110821f153205dc58b86a903562a7a5e4c433082a2a84232856117422a34663829d1532088458b81fb153d1fc65598aa1155603545568649155e0d1c2328a8d1ade0bb41d385830fe21cc439f8737153e2a742968cbe8fe32acc5508aab01aa2abc1a38aad0c9211945468d6f05da0e9c1e18583079217fc21987f109722f0c5e48e43162e2a7c0d981fb0a5a24f42b481770a1e1aa25e4c34715662a8406a8aad0c9210cc5538d590f0e2a6445f81710402331c25681630ab601647258bb8978f2a8406a8e3104422a640d98bc5962e2a7a5e1ca8d0bfe1aec5598aa11556035455783470c9235bc17683a70bea17041e48ab1135a142414e85a71c6234bc54c84ad162e356454f838d03f614b42ed4bc18476344a12ccaab155e0d1c28488050b0609641c44a0795562abc34f858303010c165578509140d))) ((.seq (ReplayFast.packedGroup 6 0x554404881b1a3e0b8454c88c1118a10041238d3b00aa0b542de818b0ab6169a16acabb030632420f6cab1151a2a8421985ff0d760a74556813b194e001420a8117133e1f340048aab0c92035417683a7079217041e5818b0f862a94034821b034e158454f8e211cc6145c48a83711ac901a63e18aa504761e1c55387c7022e01a40378687160d062e55686491562324c6418d3b118633dc2d3810f0a2e388209dcab1000a10cc5568aa10f9a17f4557867908ca142454685ff1ade1aec657841f084e0a7425c80810d1e268c0078d5b1ae6055447d8a99021e23044628d3b02e201543c6813b19ee169c1b9837b1102350c43a8a930876011c42a869d15b20b540a6413b848e2a6402a817105c20a745578a890f9a000c2fe8a810b6616d42de85c502ce058c55d82c9039e07fc1ca845103162a7421d81b90d9e1b2c281813a8317000c5408a850e9e1a7434c8a931ae207b4443408195622a8414e8aad1ade2abc284867900062a04555864901aa0bb41d383c90b82160c1e283cb19ee16b469d844319261f0c3e3878700ea2a94553823b06e22a4c34c869b153a06e410d8569031601bc27a88bd010108b65468d6f15422aac32480d505da0e9c1e48350800b10cc5568aa115660014116831509fe21ec5768419152605dc02185530e861cd439e873b153e2a3454e8dcb03b2036c0a682330441154e2198aad15422abc23281c5151a35bc3988737069a2a7c54e8dcb0a5a143c0ec889a862b08b45568005001e2acc2198aa115620c544d587350e7623ec54f8a9d1a76372c28a8ae703ba16dc2d38a510ab50c565508433155a2abc2328509151a35bc3988737069a2a7c54e8dcb08b60b662bb8ae6845b2ab4002800f0d1e2acc2198aa1045a20244d5841511f623f425682d900ce01c403980d301aa033c068882310e62ed42a984ff15ea10644b68c7f105a08ec4a5829f0abe11942ae8ba317420c5454686b507620c0a2a9c433082a2acc544800315022a145588d3b08020dec1d28437084210a44a68d110dbe248c3ee8aa8874b2ac41bd8aa1151a17fc35d8659053a19cc3fe85a70d321a742d98dc685b310cc5568005001e08b44d588fb082a2024347861f086e252c16c84ff10f62bd420c896d05ce08ec549882310fa010c3248345074a154c14f42d9845a10cc55680051356202420a861f086e25342148421001e2ac42008683155a003c4d588fb156234ec5508ab311fa12b420a88090d1e0b6417682e105ce21cc5538d5911022ed44228a9915262aa410081e30fba291a16ccaad001e26ac47d8ab11a762a845598415006623f425688091bea2a240018a81150a1d3c3588d5912060b640fd8203153e37cc492833b0732091c36f85870b16162468883f303ce169c2dc85bd04d60b3411d828c8dbf16c42fd85e285b32a845598ab11512000c5408a850dbe0b642db85eb0b4e16c40f38d110742014c2ed8ad912462aa236fcaa1156600cc0bd821d043e06bc0f18a9f152637cc492888106760e64123823b0bb617b413546b1955a003c4d588fb156234ec5508ab3082a00cc0bd88fd095a2a240018a81150a2a6410086b1046a16dc3fb85a70e1a16c40f181e70b12344454983e700a2220401e822a8d632a845598a9904021f3c3e88aad001e26ac47e84ad11a623ec5588d3b02f61054404868f1512000c3a78cc7043e06bc0f18a9f152637cc49288810f6a0cec11d86a710e637a43d88b150bb51a9e1c38bb88c3f2ab4002800f086608b44d588fd11f610544048ab315421f342fe8a8d0bfe1aec35384ff10f62bd420c82e704762a4c21d817700861ce430f87ab053e192441146a788662a342ff86bb135620240078aa1156219f414e8d3b0b6e10042d386838c92156e1bd88228803157428b894a845b00145598433155a2abc2328a8d0bfe35bc657841f084e12e4200807305ce13fc1164401955a2abc2328a8d0bfe32bc25c8d6f084e107c21986bb15422acc002800f0d1e1004033806100e2035406780d10ab618844d488bf105a21c443a84ad0fea2aa4295865d12060e7c58b8d59153e091c6e58cb88cbb2acc2958a990402058c2f38e1a8c43003c54487cd000617f45408a851562142414e83731a220dec55288810f4a2a4c21d88ad0d3a1a9c2d7455b9542100406a8067155a2abc23285fd151a17fc65784b91ade109c20f834d08661aec5598005001e1a3c541855b162e356454f8dcb0a5a17944d484ff10f62bd457688bf095608ec20c86e1053e18c42f7860d0bb620ac1d188748bcb03440678aaf1512000c5408a851562142414e8d1108b617142d6455b80e201840338aad1ade003c559843315422a64100855b09fe2bd457688bf04761064256829f055a058a2adcaa115662a6410080d1019e01c40308d6f084e107c544800315022a145588509053a34442d685b70b6a17ec1108e4302c6156c5538e2b10a205aa200caad155e11942fe8a8d0bfe32bc25c8d6f084e107c21986bb15422acc002800f0d1e1f3411689a909fe21ec57a8aed117e08ec549843b083212b40bb80430d3a187c14f87ab054619241ba836510e221d43fa8aa90a56100458b8a9f1b9606cc5668e1a88032acc2958aa1152605dc3e8800315021f3c542874f1532234c10087b11c3617ac2f285e71c62054c0b181d508a20144200461f9566) (ReplayFast.packedGroup 6 0x2a8455985ff000a1f340048aab0c9203541768b0f100a281c1c58aa9079217042c18a9d0fde19541a9845b122e056454f80931c1e198c21e8e3119ee18bc54c8d3b10f22e541b88a9280e32ac45578509155a2a346b7834d15422acc2ff8005178634f4007808b010a15dc2b985750af20d44033806d00c201cc06780d119de09941338881047a036c0388a99162e356454f82490c42179206dca93151a2a8469e829d0d7a12e455681710402088c0d981b9153e2a74474869d02c605342568d3b12010216557833d0ad6020655487f511b100165568aa108660014006862900f6186c31186f10dde1a5c3488a8d15262a6421b8033155e020404287af1c6a03fc0e087350e762a7c54e81d901b6057207fc05504760b9c557899f022e00cc5508ce31552091c07b8809011637e44a6826b153e247c14181af013a326207bcaab0c9203544b4833e810b2abc3788a8d0d2200cc34b8a990dde2a4c311807b001a2a8455881e3010a070439a873b153e2a7407f81f701b605d4118815b044a35c40338aa5172a22b40f54085955e267c34881170d2e2a643788a8d0c5200343168aa119c62aa40428d5b1012091c6fc894d153e247c0d7809d01fe07dc19a8d5d1921021655086ef15262ac40f184fd0d22045c55786f1151a01ec55580ef01aa0bb40d78e47153e170471085170105020655680050de22a342198691086e2abc019869715321bbc54986230c3601ec314800d0c5a2a845598201010226ac07b87af008602140e087350e762a7c54e80ff03b2036c0ba823102b608940a6812d115212b44054085955e26ac4048a8d0066252c487890d151a2a4c54e80db154207640da815702ba061c54f80850243024c32940f78de22a342198691086e2abc006807b0c361a5c3778a93010220240198a9915422ac40f180f703821cd439d8a9f135e2a7207bcaa115662ac43778a9303c61bc454684330d2210dc557800d00f6186c34b808113562a641008429084218b4544800315022a14200894d01ee21cc5da80830b6e17ec7188223019e03440d78d11153e24940b540838dde2a4c55881e309fa188c0068cf5010503de55086ef15262ac40f184fd0c4601ec00680d5043e16dc72780838b4e34ec5ca408195422a645598201086e2abc219874f0e9a2aac32480d5068a0bb41d383c90786087471881c1024206bc0da81e31c862a7c54e8ab1154e351c48689a50f6e0e4c4a984ad124a2ee2002c433155a2a84002808301020704232817b155e105404686670e6a1cec4cf8117153e2a7407b8aab0c920354176813b15621d240a28787156a2a9c554891b01220ebc1e683c303da202c46188c51b0e10220a2caad0e9205ec64988fd03da230c46088c51b0e0ab42048aa682772a840ee80ee81ef2ab44cf841515421a3c0078d5b1ae6055440d8dcb05c22a6446088c5048e05bc02a82d705a903be5508aab0c92035417683a70792086a040c083000a10cc55687cd0bfa2a342ff873d1ade1cc439f8737155e045c54f8a9d083e109c040899b0e922a9417380ef1ae621ec0878d5481df2ab45508aab0c92035434f83c91aa2389454c8d4f152502065578a9d0a1e2a7c5568a8d1ade045c5508ab103ba02046ad8d7302aa372c54c810f118a2b9c0b880550d8208d411b857701de058c0cb856881032a745508ab103ba2abc2878aad151a35bc08b8a8900062aac040864901aa0bb434f8d0f079217042c183c51a762b9c6a985ad0ad2324c0ca844309ea01d407b4083800a10cc5568aa10276266c3a48aa5010611945578ce30aa610545548aab022e0b9c0198d5d0c92035455a83af19260f340f6408382762a3421985ff0d762ab465784b9028a2a84002825b15560354324899b0e922a946b7823b05ce045c544800315022a141d383c9079a0f3c1e083c3079607b4649880b0f8e1e1c0418069118623145538a99021e156c02a891d082e058c0b381ff03e615741558ce3129a10e455442ab888e0fec5508561062a086c0a1847c828b10cc002814504b72ab44cd8749154a35bc11d82e7022e17fc5508a890f9a000c2fe8a81150a1a3c0078d5b1ae6055443d8aed01162a6408788c1118a2a4c21d824102e201543c680430d3a091c12d81ed0f5619241ba836510ea21544b28ad903fe07cc16d855b04d600b4061425b848e2a6402a817115262a240018a81150a0aac15682b105ba05340b1855b04d62b640ea81e103fe00b41ca80c2828b2ab46b78aaf084e10cc002899b0e922a9411d82e7022e2a84544800315022a143bf874d1556192406a83a707920f341e783c107860f2c0f68c9310161f1c3c38075118623145538a99021e05c402a816302ce07fc0f983150ab6105c2ae844708fa05141dc825b03060b145548dd5071e1954729455d954a08ec1738a8900062a04542829f15720a9a2adc02911790c56550829d043606e454e869d0d3235c454941ed954a08ec1738241114e35dc14f413b800a10cc5568aa1027610544cf81ed086e00cc6718aa9062a154e556899f19c62aa4550817b082a1a3c0078d5b1ae605544048df905c2091c54c88c1118a2a7c02a80ff1b96378416a4315822e2ab4555864901aa0bb46ae83a7156a0f3c47e88c311821c120f6c005155a04ec4cf8433082a2ac45508a8d0bfe1aec653829d03da1a3c0078d5b1ae6))))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x26a4007834d02e205745538d590272056c2f68649027905762548399048e176c2f6826c82b72acc2958a9d155a26a40078d6f0fa21f3c5438a83027217b4158803b11fe12b42f085db1c360564469839910a22e743078d4682b31d4c0a0c95d12f104e654e8aad1ade13fc11d82e71352003c1a68ab31512000c5408a8515062a2c677826d107a019402f802d049a0f9c09a8a93114e1a643ad86d311fe1cac09c86c8826b1284295845d026a05942f382ad0f56386a07fcaad151a35bc037801709fe08ec17389a9001e1a3c038888f15422acc557834d000a02142fc857f0af215ec2c18cef04da01b41238141154e03fc09ec375105a0d941048875073e213c51940ff956614ac1a68aad00762582060c68f0ffe2b1a01dc8a503d9005e5508ab3155e2ab45468d6f069a0014555864905da1a7c2c180ff155a2a346b78aaf069a2aac1768aa1000a19245038a9d0d3e160c038888f156601bc2ff803b03f608041028a991ab21a9443c86c315261a740bb81590a1214342808017042615940c780c0802f0f2c40c83c1155a04f455287c3002d04f654988191512000c5408a85047633bc021826d005a0534124845d07cd005e54983cb07822ab454480030bfa2a045428aa50f5e2294023813d082e00b411f801707690566557833d0ad60306554852f0c8e1c8a01dcaad151a35bc557834d15560bb455080050c92281c54e869f0792035455985ff0076331c49e8a9902ee21e4549403b955a2a346b78aaf069a2aac1768aa1000a19245038a9d0d3e17d4038888f156601bc2ff81c301821434280855700762a640ac878711c62a9c5b2849c80770f2c2fa8a8d1ade0bb45598a89000617f45408a851ab21a9443c838d10321b0c54985db0d3a127c25183e7005a08fc00b803b076905662808aad155619246b782ed069a2a8434f83cb07a217d406a8ab30bfe0014544800315022a143bf81570c32184c3d7823b19de09b4016802905f20564554864718fa198c3f7809306160bdc1c1835d0bbd0566280850d069a2acc544800315022a145d5824d1919055e5558649156604ec59c8c6c82771d3c3a684ad0952367a060caaf1542070c0d98aad151a35bc1a68aab05da00143248a07153a1a7c1e5858307a203542ff877f0e9a0cf42b58aa911b214bc29485230c8e1fbc3f2839301822a6409d862f0f86198c5528093164903065548647155a2aac3248a8d1ade17fc0028a8900062a045428a8715061dfc6ac86a510321b0c39286f90e02198c12b81f1147a08ec060802d061a0be417b413b9542070c0d98aad155619245468d6f05da0d3434f83cb078617fc0028a8900062a04542813b147a225401680291c8604645cf413b954205c45568aab0c920bb41a6869f078603540028a8900062a0454282570f5e220433180471526024c23f823f047a04ec02f802907ce04d4250816482770f2c544800315022a143a682670772008402a8d0080e32a845598aaf155a2a346b7834d00de17fc002807110f6022c27f8a93047605dc09d8a9f036614b40fd8af3157904ee5508aad00de01c443d8a9302ee2bb420c84ff0086003c45f8af5151a17fc04586bd09722acc5578d6f069a00144748a99040204ec0428157010315940c7808082af2a845598a9904022ab42568d6f09fe08ec17389a9001e1a3c00281c30aae04b4554814500be12bc32e82ad0f55051611d82e7069a33bc67d85ed105a386a09dc5750af212bc6774071951a17fc35e84b91a7a2a845598aaf155a35bc1a6800515561924176869f140e160c54e8699152601c458b80ff953e06cc296856480e32a840bb8aab155a2a346b782ed069a192434f83cb078617d4559806f000a2a24001874d1532390c1008aa70f0e22fc25684af1756058c0b48aa900b2013409a8d470726176c2ee88d90a52148c3fc83f104ce08fc11e8b2880df2a342ff8ab3155a2a84558806f0e7a222c6538d3d097201c4053868f101226ac4a6894b01b6196433280d311921c7c33e8a9f047207ec2a481b10345036e55885170f9a00243ed40a7951a35bc5558345045901c65588a8d154217fc037873d155a222c69e829d156635bc002834d0a1208b4007880918f6347c46c84ad1a7601c454f81b303f621ac2b6407195662a3439e8ab111162a846b7834d045a202446c89ab001e1a3c28485ff1a7a0a744748df3153205c410080710cfa2f1c03380d3074a208a038c5b70bd6169c1bd8e1a80df2a845598ab1155a2a346b78005155e0d34284806f0e621cfc39b8a9f0ac62a740fd82d880df2ac45578509155a2a346b7834d15422acc0028071111e036c00780850aee17e42ba85790af61604037806d00e6034c06780d119de09941338881047e08f454981e3014e2a7c0d98d2a814f2ab46b7834d15660014544800315022a14053812d1ab22aa454c883d0a5609341068d110a3a38aa037caad001e2a346b7834d15422acc2ff800501fe2a646ac82e10276029c54f81b303f6354c10e8a9300de2cc209dc34d1542070c0af8d5319de2eda053cab3154204b4554852b014d04b634787f518f903fe5468d6f069a2a84559874f0e9a08047188cc703c60a740f481dd03662a4c3618a9d153e220443c84b919de0b9c11d83731c8601942578aa70f6e184c36886ad1cbd036e5588aaf0a122ab45468d6f069a) ((.seq (ReplayFast.packedGroup 6 0x1694464811f049e08a208dcab31512000c5408a8519e220f413282671ab208fc11e824d1532037c6f485db0bbe12841db40df8c9235741d940ab95422ac45568051001e220454981e3154a02944048017035e2a7c6f981c1135603fc019868f1566001403980d5019e03444118de906f620a405587d30a8214ec28b811b0b7233c406f8d9082372ac4544800315022a142d685a708e6344206fcab115662a240018a81150a20f4132823f047a0f9c68884a10b5a17ec2ee40ab955a014405289ab10122a8400b81af153e37cc3478ab31bd2003c43981bd01fe00cc0028a890f9a000c5408a8501562a646ac8cf10bda2a442ed85df1142128c6888d3b0a26037c088c23d080502ae3478ab31bd200cc54487cd00062a0454280ab0bda176c2ef84a51a22144c06f823d08e6100a055c68f156637a454f8a8900062a045428a87150633c441e826504ce2a9c11f823d049a1c1c30580ab1a2202fc03f816b018617cc179832a815f20246f989ab0d1e2acc00485ff111632940968659129625343ee80db102e1b12029c005155a2a840df88d90a12014c2b640a5802e00cc5568051001e2a840bd8ab3000a2a240018a81150a2abc0df834d010215dc2e2856f0ae215e42be815f0c02201c04588931c72236457e817503f608040fa8203040a2a7c54c8d5906b60b844bb818f09fe08ec13780230826091c0888aa90236046432380a50376006454e872d1942034c057418f955a2a646ac82e1154205ec0198a9f000a2abc0df835b15fa18041a68a8900062a045428ab10a12061c11d837304de008c209824702222aa408c86470376006454e8cdf0e5a282c651418795620b845508a8900062a04542874f11022a4c6a981e301ba037c03080d10e2e0314061824b02160b44688828d1ad216ba0bacab3155e01445568005002e2a840df80810aee17142bc815f100e23640078e390c0215ec2b885f9069a1a3c0bd821d127a0884033807301a605d455889a90dce37945da882d136600ec72b417595662abc46c834d154206fc0198005155a1f3c004850903c607745498a9d110208ec1b9826f02de194c54f892f09ae2a646ac82471bb60e8c4d985df056a1684154416f955e024c31d8cde82bf2abc1a68aa1037e00cc0078a8900062a045428cef09fe22045588a930a12056c6a981e3040207d4101807301a21c5c54c82651ab208fc5dd4081955e0d34040415b955e0d3455081bf060a014e2bb81390442220472d4051802e2acc556806f01fe2a8c5568ab3002e01bc07f8aa115560354324817b000a00cc1a282ed074e0f241e683cb19de2a943e18881152605140f18ab10076048c45084ad04f22aac1a2800505da2ab43248ab3154203541d383cb006601bc07f8265047e000c5428a811512099c0bd8cef154a1f0c4408a93028a078c55887af008e0ee401081191116184c6c6882f03ca076454e890d079a00ec4d2897910421cec0f081d5077e17d41e4805103f60804101821315320124635835b04920442028cab315422aac06a817b1512000c5408a85043a06bc0288d59071a014c2ee8599018501465598aa115560354544800315022a145438a831532040c028805502ae030c6a38925070637b43a28722828b2ab45558649154203541a282ed074e0f2407f80051c62069c54c8d5908a62aa4092c7fb1be62a7a091c9a50e9103fe3a6874b101a2222037caa1155603545568aaf037e0d1c0378aa308f2374c3fc8aa90a563574437406f95562abc1a38aa1037e0354556864902f6001401982ed00e225d450383c90b060efc5548a9d198e08741ab8a9903f6081446c852f153e1954396835b0e45005e5598aad15421f342fe8a83151a17fc6b7806f002e1cf444589a5194e34f43a48aa505ce03fc347800f101231ec43d84ad152610ec0218739069a23640918a9f021e07ec6ac86e10c621834346864901aa0e345dc41239566005c07f880900de2ab44d28a8d11161f342ff873d1a7a17f443d843b0e722364550890d12aa1d245528a930086003c68f841918f612b444b868f194e35bc00288e91be61c7c54c8ca50402057c0a240ff955a2a346b7806f002e222c4d28749154a08ec17385ff0e7a329c25c8d3d156600145508aab0c9203541a28e4707920f341e083c3079607b409188fb10162c5c6ac87c7095a2a7c1c6897d024a07ec10e8c6d036615244a6401780de2ab45468d6f156600145508aaf069a005c398873f0e6e2a7c54e81fb030215dc2c1822103b22a4c038887b09fe223c09c4071869a2aac32482ed0d3d005e5508ab3155e2ab45468d6f069a01bc0028071111e005c27f80ff153e06cc29681fb0272159207fc06f155a005c27f8a8d00e2223c5508ab3155e35bc1a6800501fe07ec100820515323564352813d0af20cdc0428081155e0d345598aa10f9e00240e18557025a24c45548723048e0e644c3413d84760b9c677826d0062091c0968aa881ff01bc556801709fe2a34038888f15422acc5578d6f069a001407f8081027315dc2bc8cef00da325207fcaad151a35bc037801709fe08ec17389a9001e1a3c038888f15422acc557834d000a06e40e18a9d025a2aa429580c101fe2e5c288850d0a0204e454c8d590732091c13685ed05620cdc2ed832f095a0bf401d88fe82732abc559852b155a35bc27f823b05ce) (ReplayFast.packedGroup 6 0x178c56084ad124232243714063955a003c549888104760dec17080330b42172c162805d00ae33ec68f87a1024e1984368403f956202945568051001e26ac4048aa1156601340fd8a9f1be6005c01980ff000a080454c8d5905c233c41e580df10460dec2dc8735042600fc2e487d30a2e16b201fcaad00a202945508017037e2acc02681fb153e1cd40de80af04261a3c0078809135637cc01980ff000a080454c8d5905c233c41e580df10e6208c3e48ab106f60b6c2f685b90732091c102820303ea05ec5428a8715022a0c0088b3d179e2a2400180010bfa1f3c54580730b0e162c2c485cb0686312c5c18b7716da2d9c01f823b0112018c203810d023e042c4bb86cd058a016437586c716b62d5c5f98b4b167e2e345b8867b176209c2031cab106f60b6c2dc8aad1ab20b84544800315022a14031804f04ea0b3c02082991a22144c2d3406384762ac42c4858b0b0e0dec16d82b1155a35641708a8900062a0454286cd00ae352c16680c9053e11c468883e70176018a064cab10b12161c1bd85b91512000c5408a8510520a6c2d385131a22018c1f3408984fe16e4558817b1512000c54087cf150a2a4c0218cf51ae209d4289811f01ba013c20383e6807f0dec0078aa5110220a401f8a9280e72ac45598aad0b56178c035cd3b00a712b4450403f84fa0b6c2f68a991ab22acc544800315021f3c542874f0b0e162c2c485cb007e01740278053080e04344bb82cd051a074414780638112032201fc2db0bda2acc0018a81150a1d3c13a82cf007e0742029ca991ab22a7c544800315022a143a7846f02561aac4bb80d7059a0a4c146404d95622ab402880a51356202407f80170066003c3478aa102f62acc002804d00a62a4c44082e7047633bc1b982850bda09f410e822100ce03540f4882310e6015c5da8d1f1142049c25686610bba1b442d0860919f5014e0268ab1155a014405289ab101203fc00b8033001e1a3c559800515422a240018a81150a078c11082850bd6014c031807301aa033c068826504ce21cc11e8bb50bb6177c2068d1080a72a8455881e3044216dc1188ab3155a003c07f880900a626ac019868f02f60014544800315022a14080806b05da0b844118aa71ab20dec3838a99155215142a385410a762a7c39a894d12a2222c28b8127190e16b42c4846e82031dfc3a6833309921e74554406b800a0a1455680ff04ce1044132823d047e17ac4048ab31512000c5408a8500d62aa46f98923153e376c5028845154e20641f38589093e1772035c28504ce10442f58ab30a7605aa031caa103c608842f58231155a014405289ab1012005c019800f0d1e05ec55980051512000c5408a8500c60bb417088731ab22ed454c82270bbe129425684490b0e31ec0938c8708dd018e55082210bd60f24142823904622ab402880a51356202407f80170066003c3478ab3000a1dfc3a6826504ce046c11f823d155237cc54f8063109626c43f4838d1192356412e8a9880c72ab4007817b15662a240018a81150a089c2ef8a05095a11242068c7b06fa0f9a026cab1155a014405289ab101203fc00b8033001e1a3c559800515422a240018a81150a06f40e081af036a2a7c6f9806319de0dcc2dc85ed009a019c06a80cf01a208644118de900ae228425685db0bba1f4c2a085171a2211c42d3405786e608ec1738d3b0f3e33ea026caad014a03fc00b8033000a33bc1e582b106260a141b9823b05ce01444048df3153a2acc007805313561a3c550817b15022a1410f80df03ce078c0eb882310e637a454987c900d624943e985410a761cbc28b830d0606031419182f306420c6c04986430cb2219430b804d1532352c69d88ab053e017401e827b00ad01362f6837300662acc00085fd15022a145438a83027617742c485a10686312c5c18b7716da2d9c05b815d16e20134080415d856208ec1738a890f9a000c3a7803d00320aa457f8403006d01ae550801702f62ab405280ff006600146778285043e078c5498051135620246f9868f15660f2c17380df1bd2075c0f3833705620c4c2f683730476003c2ed85df095a162c2d0859f114222ac14f82a700ba00f40358a991ab2091c06288c90c8e0ca2062cc750cbe024c18140ab800217f45408a85150e2a0c2ae8b71017a02da035cab30bda177c2248a8900062a04542874f02ba04ec553828b0c1e0a3c062809f04f5018e5568051014a2acc00b800f01fe20245588053154206f40e081af153e02bc4dd8df3036a2a744e289c7139226d44fb89cd13f227f44d58a0113c62754019868f02f627fc00289eb13e2273c3a789d70efe27743a689d30e9627445438a8313b22a9444089bf1526078c4e580ab043e08d414285b70bd601ac49287d30a8214ec19989f50e5e145c4f389df13e605ac03182ed05c227a4411887313b62a9c6ac837b1052211430589c11532040c4f285ad0b4e278437c89b91122171c69d89c30e521c9408f89ef13da1bdc46489b7137a117a0b5cab31512000c5408a8519e220f41328d59047e08f454c8c8d060d01ae550801702f62a4c0f1821f0bd60f241428233014a014440481af153e37cc0e081bd155a26ac07f8033001e1a3c55980051512000c0008a81150a046c035806305da0b846f48d590bb6177c54c84ad0942129409d85871142185c69d8cad029a))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x4459e8a891516019c03080cf01a22a545a68b5318022d7c5b38b6d16ee014c15282dd058d013615782b70455005e549866100fd00560398051014a2ab400789ab002a0d144118063104e20b4404868d09fe1a3c19d8aa90e0e2a9c1708aa1156637cc54f81fb002e06bc4398849176a1f24122834d069e03fc0028a85150e2a045418011167a2a24545806b00ce033c0688a95169a2d4c6008b5f16ce2db45bb8053054a17bc02684ad095612a463d88a115321344044820b0fbe24e430b8cac80a70a24143834318962e0a026c005002e01440528aad01fe0054122800f13560d14411868f101221cc5598bb506762aa438388491be62a7c031807300d6019c413882d09fe2a9c1708aa103f606bc1a6803302f61f443e785db0bba150c491853d0112347c45088d3009a088411882af06fa049c029829e809b2a1c5418b9d135601343ab890d153a039c0ec8b3681132a8445381ed12da2a4c157895104421cec0ec8a9c80d72a1c5418b9d017e209c4168aad09fe2a9c1708aa1156607ec0d78033001e05ec3e887cf043a08c414282af0bd609a401d824b0492347c4508129024e12b44698a91033a177429e805300d61eaa029ca8900062a04542844300a501ce0288aad00c613fc34780a51356202400a834506762aa43838aa705c22a845598df3153e07ec00b81af001e21cc4248bb510461f244b888a1095a01cc03080cf01a20312031c0510d1e2ab405289ab101200541a2833b15521c1c55382e115422acc6f98a9f03f6005c0d7800f10e621245da88230f9209141a680ff000a2ac41bd808900ce018406780d100c6032406284ad114234ec3cf829f055e16ec2f78ae70b62177c54e851712463472062cab301922a245458a85150e2a045418011167a2f3c5c68b4b17e62d5c5508aa70bba17ac2f88221058e075c1448287018903265448a8b150a2a1c5408a8300222cf45e78b8d16962fcc5ab858d0b161624062c34318962e0c5818b770c6e2db45b38b5a80c72a845598ab105c207ec0d78033155a003c4408a9303c6088414285eb04d22814125824900c502260528aad00a2003c4d58015068a208c558837b15422acc347880906762aa43838aa705c237cc54f81fb002e06bc4398849176a1f2412280ff006605ec002821d050a0abc2f58269140a092c124806300e612b415a88a11a761e7c153407380a21a3c55680a51356202400a834506762aa43838aa7048a001400b803305c203fc5508df3153e06bc55981fb02f6087414282690492092c0078873176a17ac50282350462212441187c91512000c5408a85150e2a0c3bf874d0bb6177420489230b1a16243f388c900e6347c26884d7024e11bc549866100fe19dc37987890dea1b5c30986ea80ff2a4c5438a830da61c843684073855e0dec1708d3b0f3e0a7c035c55d00ba08ba031c5eb0b6e2ac41bd8ab3155a003c5428a8715022a0c0088b3d15122a2c552888110522a4c13081e316962fcc5ab8b5916c62dac5b980630bba01ac2d540638012064454487d10f9a000c54087cf150a162c2c48b7f171611bc5c3851308e60ef2029c46f07fe0fd423e404d8eae050201fc90f121a0c0c0c28a9c803f08ec1738ab1105620b4404868f15662a845438a83038206bc0da8a9f153a37cc48687d30bb205645ce860b017a2a9c56c824700ba013c02d87aa802b2ab402880a51356202407f80170066003c550817b1566001400f84ff19de0ac416d827d007e07ec1008205153e2a646f98d590732005403080d5042e208c1ad882d12ee00ec0298ad8802b0294028880915422acc01f81fb153e37cc5568201153235641cc82470e6a081410180ff002e00cc002801f09fe33bc19b827d07960b6c15883130bda0a1411d82e71356003c347817b1512000c5408a8501be208c63f8873105a00ec68f8aed1142352c2568ad905be017402787ab009a016c1ad821b0252049c0a483ff152611f43b18661090a148420b8b3701ae005400c867b07be2a741818723121a24ec28d405b953e37cc39a8aa1037a06fc0da8a9d121a1f4c4a889211a520ca4464807f018a147c1fe851a809b25bc2d187d30bc500fe55680a501fe005c019800500a2007c27f8cef05b60ac42f6823b05ce26ac404800f0d1e2acc5508a8915022a145438a83151600fc033806101aa033c06888230d1a21cc40f882d104e1eac5da803b054a11144508343095a312c2ee835f160621244278ae1155100fe55680a501fe005c019800500a2007c27f8cef07960ac42f6828505ce26ac404800f0d1e2a840bd8ab3043a07040d781b5153e2a746f9890d01be37a43e988230bb620b4256803b1141007e5568051014a26ac40480ff002e00cc0078aa102f62acc0028ab1009a07ec1008205153e2a646f98d5905c20e6467885b90bda0b6c13e801f00c2035410b821510460d6c1bd897715b2174c2e58072803f005c01980a500a220245508ab3009a07ec54f8df3155a03fc0028201153235641708cf104fa0f2c16d85ed050a0e641238735040a080c0fa8ab11356003c347817b15022a143bf874d0e962b2c06f8ad5104621cc57287c90b1e00fc1ad821b1aa62bbc4bb81e703d22a4c440823b15f62c045858ad7164e2cb40318b3317122cac56d8089159e2c442e9854118d60bcc00f805b01ad022654c89771566) (ReplayFast.packedGroup 6 0x2aa43c687f5108e2a7c6ed81b3125215dc2bc857b0272354c1328d871526019473088fe817317fc5578ab10a122a8411d82e10d1e1f34004824704da16e4189857919ea060418283530ac6339c5498a9d038a2a7c06089170606024c3878662814b2abc00a8aad0026356c00789a30d1e045c0028aa115022a145438a830e9e1d2c55284ff11022ac4549850903c605dc052864906f60d9c1bc8123168e21c44bd88750f4a1ea45548807108634ec0238607048e19b405f810d050a16e42bc827f0b5e060418280850ad605340a8895f153a2a3429b85250d3a113c2cd812b019e02e2095caa102ee078c0d38d53043e2a7c0e28773132a237469e410d85c21f3400085fd15021f3c5428009150e2a0c133881904da00b45b8823d016e2d9c5b68b771706312c1a183dd07c206445bc40a595422ab4009800f11022a4c0bb84ff1562078c5578509002a356c17089a30d1e045c002810d02462aa412380a500da01840958267100e049c4a38873151a215418281bf0aee17142b8857d044204a42d385ad174e2b642e8840f1ad212dc4628161096504ae5578ab10a122ab44408a931512000c2dc857905b6169c2b58ba71ad211cc292853107e502965578aa100262ab427f8ab1001e22045498015022e00140528a8d060a06fc2bb8d52814b2ab400a8013021a048c55484ff1ab6003c4d18005024e0292091c68f0fea2a3a052caa1155a22045498ab103c62abc28482e1022e091c09185b90af20b6c2b585250149048e12382e1022e099c0198122824f003c4038e388247091c5508aad11022a4c55881e3155e142417081171512000c5408a8504da099c40c823f047a019402f80fb051e03d46b4811b0ad617142be8ba682372a240018a81150a384a07acaa1152605dc55881e30a122a242d3850b0b662a740a6869d01e904365508aad0026003c4408a9302ee13fc55881e3155e00546ad89a3022e001406a810d15521e343fa8847153e376c0d981a70aee24a2086c0d51562078c557850905c2045c55680df048e17042c183cf0b5a15ac27a80a58a622ea2009c015022e00145568aab0c920bb4009899b014a03fc08f83cd079e0f2c086823b19de019402f8033011a00d4546888b023635ac3c388c3118a043c039831d1ba904365568aa50f86043208fcaa11556035432483a68237029400a8aad0026266c55582ed1542035432481171116048c47d81ed079a0e9a086caad014a03fc0098aab05da2a8406a8649002a045c0028aa50f5e22044528123008e184c54988a1111638d40bb88c3118223145468a990066015407182d300e60ee41338aa9075e1fec48d8326814b2aac1768aa101aa2ab43248015022e00145578a0700e22a742c183cd07960294317862b0f861f1c3c38aa5154e08ec677881904da01940188033048e0a7c1528a8d088a0acc39b810b036632dc2b185270a1a0222085caa90efe1d3454f89270c8e1f943318857018b18e402840a5955a004c555864915422abc03883cd00760f3c2c183c905da005408b8005140e2a744cd80d50efe1d3464988ff1196230c46088c515322a9c02a8069153e01cc3968dd51552226432a89270fca250442b86b700a21a2431c875d0dfe198c0e1891280e735745704069954206cc6a8405195522a1c5418a9f0c9a191c33687650df2120a009caab05da2a8406a8aad0c92005408b80051562391c1e483c10796004c07f899f00a218ac3e1878700d22a94553823b19de09b4019808d048e2a34554888b19c60c5469e4051955a03fc1e585c115422ac41768015022e0014028823b19de2684019808d006a2a344458d3d053a062a028c3cb0b820f245508ab105da035400a8aad11022a4c0bb81e31aa6087c0d38743153e014464988a1172a222c46188c1008e2a3454c8aa700662c12028c773123a2ab44cf80ff15620bb43248117000a2a240018a81150a34ec67b85a70b56141428985170ba238844a8888b11ba1fec5468995155200cc2c9883d04ca099c11f8a7680272aac1768015022e2a8406a8aad0c922ac472384ef07960f0c1e685830b8200145578295140e0c141a98509153e2a74546856b0ac61cdc2ff8051002618bc3e186690faa2b1a009c015155a045c558800515422aac06a8295153e0bb43248e470b062abc284856b12560c1454685ff140e2a7439b856309de0f2c1e183cd07a21704544800315022a14052823b1c9e01cc54988c50baa102c34c801b19de09b4032802d005239840098759048e2aa46ea854d0fde13dc18640a5802a2ab408b8ab1000a2a8455580d5052a2a7c17686491c8e160c55785090ad624ac1828a8d07961704544800315022a143bf874d11022a4c0f185a70b5a34ec6b4847309ea324c5ca888f0c2638d440c8089047e0f9c2988aa91baa191c3f788370fc90226544800315022a14132826d005a2d42028ca8d156214241768649022e014411d8e4f00e62a4c46286990036099413680651cc202243e18787054a0ad4553408995261d3c3a58759056a0a9430487ac80a32a943e1805080e72a3455882ed0c922a240018a81150a08ec7278a9310f232d434c8a990972006c0b8826504da017c01680290822058c10985a70b5a11c422c8a0280a32ac444087a5152634ec0f18cf6802b014400a806b9546201c6db4063954e2a145438a811506))) ((.seq (ReplayFast.packedGroup 6 0x2d3c5aa87d10f9a1f3c004874d0e9600540098aa308f2374c6b787c710221e4c07f87f9100e2a345578aa9155605ec03781bf0c9203546ae8a6f10de0f242c183cd079e14d429b85250a6224f410d8d170ac60c1454f81910ee6072c54e85110a1a2ac4396875f1336015c1748099014a343447f899515260904452895712b2010c60182a116c60a241438b6b17162b0c5b940a59562266c54f8aa11512000c5408a85150e2a0c46188c1118a237454c810312f201540ff8e5d12ae256416386430cda0a2414380bb07d1026600a8aad0026374c55188111ade2a345508807155603fc557800501aa29bc2c183051562266c0df817b0792086c68b8a9d0ebe1fe455484791aba21bc29a8a9f0e5a24f43b9853700de1f1c5438a83154e38dc6ac8e351182263c08186130c1e23fc4ca8a931cba24144b381e10cae19fa02bc015155a004c6e98aa3102235bc5468aa1100e2aac07f8aaf000a03545378583060a2ac44cd81bf02f60f2410d8d17153a1d7c2b185110ff22aa423c8d5d10de14d454f893d0ee61f1c5438a83154a363412b87af114a20bc30988ff12f225fc48280bd0c861a2a009c015000a2ab408b80130d1e268c0078d5b05c2026407f880910360294546803319e20ac416d814d00ae0174450803b0c920ddc411405d9ab6091c170800f134604da02bcaa1000a02945468aad013203fc00a80131ab60b8408b8809103600cc678827d029a2ac400789a30796053c411868f128e0b6c43988551166228402b803d150600042fe8a87150a2a04020885310860ac411d8d3b06e61e7c153805316ee2db45b380b716e205c454f805d15c20a2403380470fa21f3445c80fd02aa048c142824702a205720b8c17b035e0df20aecab1066e0c4c2dc828515422a145438a811506004459e8bcf151200045458735123a04cc4a881d70a2e1f5c2d88835061a173431b82f516b62d5c5f98b4b171a027c194827304f6102c0cf8161096615542a7415195622a340198aa102f62a1c54181bf15fa24ec4a1850b04360874643837d0cc22a740f485d715322a7c37f86db0ede18e4003414f81aa037a0a6c099155a004c0078015134613fc55886830132001455680ff002a004c6ad82e1022e202440d80a5151a00cc678827d1542003c4408a93111a2a7439d84ff1562078c552833705b616e412389a30d1e2a245408a85150e2a0c545814d00c2035406780d11046048c4a3887310522074429885511662b8416588a1089622b41a18c4b16060d7c17985a9065e142428b891f12a1053604c8005155a03fc00a80131ab60b8408b880910360294546803319e209f4550800f11022a4c4468a9d0e7613fc55881e3154a0f2c16d85b9050a268c34780df128e21cc42a88b3114222b4099cab1154205ec0d3821b0b4e2a7c0df85171bf5029600a8aad0026356c04c88091036091c07f82e1001e268c3478117000a17fc39e888b18f635cc46088c51532015416a82db04da099c11d8031006600d427f8cad0cb234f4087871f01b6255204cc015155a004c6ad82e1001e268c3478117000a029411d80990c920ddc091887110ea35ec554880710aa091c13682db116610d45568013001e1a3c00a80990c9202941b98ab11936356c4d183771af6048c554887510aa0b8411d8117048e0014438880704da0b6c45988ff083222941588d0d1526010c151805316ee2db45b382890686312c550817704fe15e4142897b06ca0dd45428a8715022a0c0088b3d179e2a24545814f019e2e345818b4b0c6e2fcc5ab8b5b03aa05340a881cf02662a642ff8aaf154211b40c08221153e2a6c54e81bf02b31a9429c414f955215e45588aaf022e2ab40c08ce7153a2a7c05c8adf11fd02e6158823b05c2045c20c88a5114e2a4c0bb80430546014c5bb8b6d16ce02dc0a080b395fe09d454c805911610266052823b155e2ab4009800f002a268c3478117000a2a843bf874d01720264546817b037e053c554878d0fea211c0918a9f0fd624a42bb857b016624f20a7ca8d00662ab46ad82e1001e268c08b824704de0ac416d803b15da23fc44c8137918623044628a9900aa0b5204cc0b9014a2abc5568013001e00544d18117000a2a843bf874d024e0264554878d0fea211c54f87eb036624a42bd8139016700ec6c388fe81332ab400981270172029411d8aaf002a356c170800f13461a3c08b800515422a145438a811506004459e8a890fa22a2c123826d062615e415882db050200ec47f88c31182231454c8abb02e2015416a8855072a35741cd82c90ffe21d464d828900a620ac1a18b7718962db45b380b30282026454e812b15fe03445a18b03169619ac5f98b5716b607cc09b816502662a4c3ad86990db102660dc850f01320c642b34141800217f45408a85150e2a0c51a40b395122a2c5af8c0116a62d3459f8b4516822d2c059866b029d04ae023804303bd02e6052823b002a2ab40098d5b05c2045c0028aa1156204ac03680d502462aa4123826f0af20c145468127017104ae5578aa11562029411d8015155a004c6ad82e1001e268c3478117000a04ac546817b00660c140df85770af215ec10e821b04ca09bc0eb88070496091c6ea8aa9153e180c0fc8d87147e23fc69d855c82572abc5508ab1014a08ec00a8aad0026356c170800f1346045c00281270172) (ReplayFast.packedGroup 6 0xf94261872d151a2a4c44185ff0dda1a6444f8d3c8037004c5578ab10a120d34002842b05de2a8402b806f0086268c0078d5b003606fc01983050aee17142bc805502462aa41238cf104de201c11d8de51102292c41d4055801e00141778aa101aa293c67e8d53176d006e00980431ab61a3c0028aa1155e10ac02b8ab100de14241a682ef02fe2a243e6800315022a1454685ff024e006c032806d005a00a407d805502462aa4123807b0af213941c481810ac6339c26685250a622a740e28a9f093212241f38a99047a0564201407b951a356c00789a315620d34136823d0476220407a837b06ce0de44bd88751086043202ac01b0052000c5428a81151200b417c803100da2a342ff80130086356c347800515422abc2158057156201bc284834d05de05fc3bf8a630c92142c54e873700aa053c1d98aa902160e043fa81b30cb2158c04985c50afe0c242d884f905ed01565588aaf069a0014215858300aa0e2200dc043151a049c2ff80131ab6003c0028aa1155e10ac02b8ab100de14241a682ef02fe006c0918aa919e215e413f84e50302158c67384cd153a071454f84b509322a6458b88790d4a38044778a930d86184c0f1869d0f322e5200dca8d0bfe010c347800515422abc2158057156201bc0098509069a0bbc0bf8a110c9203542858a9d0e6e006c2bc83cb0712158c0a781a90215006e5468aa1000a05fc557842b00ae2ac4037864901aa142c54e87370086284409385ff0026356c007868f069a0bbc678801b1552042c2e287f507b60e22021c00515422abc2158057156201bc0098509069a0bbc55580710c9203542e085830796281c14a8389060a0d4c2b18a9d038a010c016802900a901be3c588f908d101560018a8515022a2407d8a8d09de17045588509000a10ac1778aa102fe1f342668cf70b62102c0f1829d089213d407c83d507cd010e54685ff154203541a6801b0c5e2ad4085401b951a17fc558834d000a10ac550846919ee078c14e8a9300362cc2009caaf156214241a6800508560bbc550817f1566004c00a8e73010a16142334015954200140bf8aab01aa2dd2009cab3155e2ac4284834d000a10ac1778aa102fe37240098e731af20212009cab3000a37245508aaf0856015c558834d05de2aac4d686490f162d72002caa115122a045428a8715062a2c5568005002618b4006807b0c36188c37886ef0d2e2a345498a99002a38d402a806f09e203fc4cf811700660b8404187af0476010c67780e304ea0ac455588231936033c06888091056209c1bb87ab10e60a9422e8853050e0d0c6258b0281072a8455680130dde2a4c55881e309fa003430d80151c6a01bc27882e10de22a340198117133e03fc311807b000a020c6788cef15521fcc5528b950ff62aac08f80ef115a03541e485c10e8604ca041cab1155a004c006861b002a38d403784f105c21bc45468033022e267c34b8a990dde2a4c0028aa10b720f2c13e8083023e223426b85090a2e202454e8a9f0e7637ea037caad00261a5c54c800d0c36005471a80550dde2a4c3788a8d0c4601ec3148aa11512000c5408a85155e01bc33c81bf014a2a8c6e98691100e1fe447888e511da2aac5548b950c9203546ae82e3074e03dc43783c90056009c29a8537127a354c10d8a9f0ee607fc0f98ab103c22654061895712b60a1c1798360814b2a8455680130de22a3455780150cf21a5c54c800d0c3638d402a86ef1526188c03d800500660b8402b87af0086029407e8aad00261a5c54c800d0c36005471a80550de22a3403d800515422aa43c68123153e035409884d681fb2a3402a8aaf05c21ebc0528043047600cc0df8a8900062a04542874f0e96091c1378579056209f42b286af15fa321c298846f0512117415187ab114a1eb2052c033155601c406a8968802b2acc0378aa1155a001405280130de22a34019800d0c4600543d780ff01ba202434b8a990c3604ec03d80fd1be62a7c26b81af0dfa08c40308cc681fb2acc0378aa1155a001405280130de22a34019800d0c4600543d780ff01ba20244d2823b05ce1a5c54c861b027608043778a930c5a0cec13285ed04fa223454e873b121a1f4c2ed8d5d1bd103761738aab0c9203541a2868480df2ab400986f1151a0294019800d0d2e2a6430d813b154208043778a9300f60014557806f037e02042bb85710aea08846638afd00c204fc0b240a5955a004c3788a8d1546374c278880700dd00565508ab315622ab400986ef1526078c34b8a9904021bc4546807b000a00cc02b8145101200546f98a9f09ae06bc3514015955a2a84002801315662ac402b80ff0de22a3401986ef1526078c00686971532186c09d82010c4601ec544800315022a1419d8015172a11d467782850b7217b4140827f043e0f5c10387f71ae2033c06880dd0185005619d801300f62ab43788a8d00662acc55086ef1526078c0a2880901fe005400686971532186c09d8201000a237c476809905c233c41cc82850bda176c11087430fb9026630d800d0e9e1d346cf405795621bc45468aaf069a142418285c50105005655680130de22a340198aa10dde2a4c0f1807b11e200544d58144802b2a8455680130d2e2a6410086f1151a18a4006800500de022c0ad4013800a2ab45508a8915162a145438a811506004459e8bcf1692))))))) ((.seq ((.seq ((.seq (ReplayFast.packedGroup 6 0x201c4498a19004611542308d0b0dce379446c8413149a292c2ed820103f6035c54f81190522194c00c850102de18ca021cab30016004c27f823b155e0d34002842b05de2a840bf8a8d024e010c55487f511b201440408af30aee15e46698265153e00c409640519542070c0d9812d153d010e0098a8d024e00145598dc9001613fc11d89a9001e1a3c557834d08560bbc550817f1512000c5408a8500860994136883d00ca017c036802d049a091c08c8d59153208040348ce700a20ddc02a865c80d32a645468aa1000a05fc54485770aea01a40b18055890e044a028caa11566356454c82010026049c378800b09fe08ec4d4800f0d1e2abc1a6800508560bbc0bf8181010a2a7404a8455026a2eb454988a50c1201e2021ca8d0de217fc0028dc90026003c0058aaf069a10ac1778aa102fe1d3c3a68579050213940c0808119ce133454e81c5153e120423b8a93119a1a6403c8879090e34f43098e4311ce367a009c00b155e0d34002842b05de2a840bf8aab00e2192406a83c90b060f341df803b140e2a7400981bf00660c141ab8563127a086c48985010ebe01544cd897912ae256402180511a1604a4070819b153e1cb406286fe80a32a74550800502fe00245438a8b0bfe282439b8051143a066c0ca812f0df61a74389404380162a8455780710b060d34002842b00260c141e68aab0c9200ec1778a07153a03541e4817f037e086c3af891300660d5c2b1850100aa266c4bc893d077e2a1c5418ce7008614dc54f8d0b02521cb407086ff0c7224143218b9080ab2acc29588d915521fe402a4013800a0bbc557834d154210ac5558649140e2a7403883cf0b060f2406a800b02fe2a240018a81150a2a342ff8737002601ec02f8031005a00a40418aa91abe026c5ae80510366158c494893d0aca334c28685011b0e07f429983e712c611141c7885b058d0146554877f0e9a2a7c08589270c8e1a243f2885700a1026e00980831552357c03d8029005a00c400282ef155e0d34550842b155619245038a9d151a1cdc37885ff00e2160c25a8499091e122454c80950ac615ac0d48a9f0216186470040959512000c5408a851735020e03d8029005a017c009800505de2abc1a68aa108562aac3248a07153a2a3439b8071079a002c01d83d307960f3c2c18d5d19ce2a7c0418247012a2d7457082cf14be290c222826d047a046c6924095951a1bc400282ef096a126454c8e01162e1874309888f17262e52041c07b005a000c5428a81151200a4147809b00620194005801313362a34378800505de2abc1a68aa108562aac3248a07153a01c41e6803b0f9e2a9c3c388c11c6a241c309888f172a08ec0418431115e2a4a041cd5915322a8455580d50c9200140018a81150a1d3c5ae82a9053e122c1458a59016a22d4049809480f7004c00282ef155e0d34550842b155619245038a9d151a1cdc03883cd001600ec1e5858301aa05fc544800315022a140218aa91abe01ec133826519de20640398249047e08f45528d8d10422d743e1882f1102014454981b308ae2e642b1407387961d3c3a5826719de0b0455283b90f86011c3d3404393361bc41e68aab0c9200ec1e78aa101aa0014177817f1aba2ad40218e3508a6223c52188b3120d010e02c8613077204ac5ca4013951a004c00282ef155e0d34550842b155619245038a9d00e20f34005803b0786160c1e480d502fe2acc6e48b5d00ae010c02f8031005a00a40398aa9010635641c680a50366334a052cd5900062a145408a89023200145598dc9151a1cdc37885ff0bea10ac3e78a9f0c8e2c5c352887911ea23cc3618a9308d610c422b846304ae10f41f38c7d0e1219042948249080a25e42f18a370229020e54685ff154200140bf8a99040201a4718816302ca2a7c243814310da2a4a039cab3155e01c41e7858315560d345d58ce700e608041028a9f15321a944bb4043955e2a84002842b069a01c42c18ab300ae2a341e6800b1556192401d80431552015403dc7c70ff238e202ac00515561924550834d08560bbc5598dc916ba01c41e580d502fe2a240018a81150a1d3c3a5826704ca037411f823d154a1f0c3d38881008e184c54983b908ae008412a83e70492015202bc5010a4615aa02acab315560354001874d1ab2094c54c85290402055a021c005156637241778aaf069a2a842158aab0c92281c54e8a8d0e6e1bc4038858301aa2eac6738201153e2a646ac8b17111e114a009c00505de2abc1a68aa108562aac3248a07153a1cdc378807107960f3406a800b14ae01bc12c8b5d1b922acc009806500362a946c68821105e01440028aab0c922a84557834d08560bbc378806f16ba3724559800b133612d40388583071229ec1e683cb140e2a7439b8a5701aa09640098065003636344b589970c2a298412b8821153e299c50b8a691aba205463b864310d1006e1778a5d1cdd004e0028dc915662a8455580d505de33bc5528d8d10421854417845300a1002e557834d000a10ac1778aa102fe1f3455885090026006c03b836b01aa010c3478e730986142c2e184eb0b0a13bc54e8b7b07120c141a98563076607a454681c5035217fc060829d0216002c18c80930611010e5508013003601dc06a8ab106d62abc1a6800508560bbc0bf87cd0f9e0e9c50382590b0613bc54e8a9f060a) (ReplayFast.packedGroup 6 0x10e5548a9f000a2a840bf8ab3177e131427684ef01aa1e441c38201040a0ecc54c82fd0d4a0cac46487228033004c0058aaf069a001421582ef154205fc54480031556035402180690302006454e81bf00660c142b285630a1a14040298aa91252020c42f885b07522a9c1e483cb09de01ec49e821b098a110411d8b1303961d7c20583ed04de07bc16080c70771020e554877f0e9a021c6ed407b954a2a840df8aab01aa00140bf8a8900060f241df84ef127a086c26184c502fa110457b840b07c60fd42a6847b033605240974053955e0014215834d05de002c0098069154200640df85630a0214342b283050066060454e8043155603540bf8a89000625d46738531153e01ec11d83690d3e0f241df83cb09de24f413784c3098a1104123805307ee2a9c094899902c212c203dcaa1037e2aac06a834d000a10ac177807b0d3e25241b786a080f72a940198aa11556035400282ef02fe2a2400183c9077e0f2c277821b098613142208af700a60fd4685814908f501a65558aa1000a05fc2c185850d3e130c1b783690325006654685ff00862aac009800b155e0d34002842b05de2a840bf87cd0f9e060454e873700d22aa403d83690d3e13bc26184c5003210642358a930dda233434c80790eb61b6469e86250c26227c3c7814b1b72375454c8a9f11a201fc36e81b310ae24a44b1407b80d22aa40218aa115560354557834d000a10ac177877f0e9a01ec34f83a906de217c3508083153e06cc4948091010f19543f2408395521dfc3a68927167501ee552806915522a840028aaf08560d340c08a8d00862aac06a801300160bbc0bf8a85150e2a045418011167a2a243e887cd00061f3c0048a8b079213bc26184c50882006457b861500aa1e9424d848f153e20bc12c81b3034e15942b1893d1252149c28681fd03f2258c0c883f508f621745c581e1152a2e1c5a68b8116a62ddc6008b6d16ce2d7a034c04315422aac06a8aaf069a0014177806916421a7a034caaf069a2a84002842b19ce2a7c0c08a9d151a17fc021801300160bbc0bf83cb09de130c26284410832014c016802900aa1184235811b152615ac43c809509222a6202ac6150936126454c86951c0218743098b9480a710645508aab01aa0014177817f0e9e1d34029823b08d609bc54982470dda01e455386250c2626643db405395560bbc552861508a6126c24c87bf15322e5434a80868087004c557834d000a10ac1778aa11566006c2c184ef030205f400c401b95662a8455580d5000a1f443e7874f0e9a1a7c1d48ab706d20e4c5b28aa7154a36d446b87810c221ee200cca8d153a1cdc2ff8013155e001421582ef154205fc3e687cf098a31c458c8b8f092e227c04c86a88027002c557800508560bbc550801309fe006402981bf0066006c554878d0fea048c54f83db149e33f42bc83568037014c0198aa1155e06fc00980191ab6002c27f823b1352003c347834d000a10ac1778a871506091c13782850af20ac41e5827d0302339c182856300862a7454f851119361cb402a8d0b01c21dd400d837712f616fc31c875d0e15006e27f89a90d1e00145508a87150600ec03d8067019e006c23b8a930dde1d6c36886d912e6184c33a80690f9501ee3478aa1000a05fc5438a83043608743af877312e62e744188715017a190c3458a930c36330202ac72d001e1a3c64d812309fe08ec00282ef0066356c123826f066e26a45438a830bfe28245138055145a0bf44bd88750b7e215431c863d0659015637884ff047600141778d5b048e09bc15889a90d1e2a840bf8a87150600ec2ce812b1526015403c875b0c0a3914067861312e619b4034c8310c861dc434540538032002c00984ff1352003c3478aaf069a00142158aa1150e2a0c546812700a62aa43c687f5108e048c0288a9f1b720f6c43e8a750aca20ac5ce8139120a1dac6c3899080a7004c54681270032356c00584ff047626a4007868f155e0d34002842b05de2a84123826d0af20ac416d83cb03022a740218c9b00d2019402f814100f61eac00d897b10ea35ec1ba80b710aa0b2c5b3805304ed01ee0348029005a2abc1a68aa1000a10ac1778013151a049c00584ff047600646ad824704da15e46738a9f03022a742ff87cf08ee11542308a930236233443c856b090e2a64253809480d3004c007868f0032002c5508005155e0bbc1a68a8d024e13fc11d842b1ab6091c13683cb0086326c2bc8ce7153e060454e82db0de226a45448a81150a2a1c5418a8b00d20dd41bb836512f621d46bd8855116601ec03080cf05960b14225849906862a646258e011606184c31c874080f71bc411d800505de2a840bf80b902560152034caa1000a2abc177834d00262a34093800b09fe08ec21580191ab6091c13683cb008615e46738a9f03022a7414082b10de217fc0bf8a8900062a04542803b0256015406780d1003611dc22a84611526233403c8879090e182454c8ba5054a07cc10b82870aca1abc29883e8803700ec27f823b1352003c1778a8715061d3c3a5801b0f560a7c4bd87190f5a181c48240558de202ca021c0d501bd0066005801309fe08ec4d4800f0d1e2abc1a6800508560bbc550817f1512000c2fe8a81150a2acc6e48043037e00cc04085770b8a17e42b885790b0a057c4d0826f099a28945078a4f0116))) ((.seq (ReplayFast.packedGroup 6 0xdc1fc87f915521abc0c887cd0f9e15942988b7918962e145be8b6f16d2060454e8ce7153e1cb42888537060a2ac455580d506820064178847902fe2a2454587c70c9229bc4cd8e4107920efc47388ef127a086c3b981cb0ebe26544b1897312ae25645b08c0116a62d34029805500d200ac013809508aa12245ae4069801611e455187c71c822aac3248a9d153e1cb400983f910022a8455781bf000a05fc4498e1f01c21bfc31c86571072286c72e4055953a2a84002817f000217f45408a85150e2a0c5538d5910b2218454c8673190e07fc3858b4101c22dc40158e1e80a72a7c550800502fe00042fe8a81150a2a1c5418aa5110220bc549890503c2190c5a28e5d02061aac1ad8263144100de0028aab05e22a8406a801300162abc6b78069001635bc00c8aa1155e01440df800515560bc406a8013154605fc3bf874d03020c1454e8ab1006e2aa43fc8929114635146df87eb0c4a2a9442f83a9162613bc54984c3116e01e201bcaaf00262a8402881bf000a158c280850d0aca0c140c0801915560bc406a8ce7068214c40298a9f15622a740058d6f000a0bc455080d5002605fc5448003079213bc49e821b09861314220877303961d7c20c83ed07de01542358a9303de1a6437680b10da200dc107401995422abc02881bf15560354009800b154600145598019068206b41fc4051800a2aac1788aa101aa004c0058aaf151a35bc02880698b06015e0348805156101465468019001635bc0028aab05e22a8406a801308f22a8c557817f0e96060454e805115521fe44518d451baa36fc0d28625153e2a94553825903660da455889290d3e02442778b1309862a4c120807880a32a840028aaf0026060454e8a8d00322aac17880d519ce2a7c02884ef00a70cc434f405180162a346b7801308f22a8c550800502fe130c26288831562106402a846b15261bb443c8079153200de3128613029500660058d6f000a2aac178801315462a840bf8ab3003613bc58c401380162a8c5508005155e10cc6d3843f085a0af420d869104be1f641aa8a8d0c3a1e0c5558aa9154e03541c289490bea160c1e9801300ea00642448057153e14d40d98569012a0944050832880332abc00282bd087e002c2198691085a2a3430e8aa30f06097c5558da70fb22aa41aa8aa101aa2a9c4a485f5002601d427783cf0b0611e44198aa500fa133c20d842302fe2a240018a81150a22142638ab1048211542358a9300f22a740dc850307ce013c128818280272a9c55080050fa21f3c55982c30926242410081fb040a2a646f78a9e80172a840028aaf02fe0bbc215834d002600640058033006e2acc03b80d500a615e42c185850986131402882eb04760da413782bf0765014e01b8ab3001600cc5508aaf037e0064009834d000a10ac3e687cf0aca158c03d889d04be014c554878d0fea0f6c54f407b954201dc0198a23145e014c55488470105014e550807701aa0014177805309de1394132826706020c941d94053954201dc06a800502fe130c02882eb070a33c41b483cb076500de5508aaf001606fc00c8013000a10ac177817f177e32a4040400b8032004c557834d000a10ac1778aa102fe2a3401b807701aa002c2bc857b0b06161426184c505d608ec1b483b300a20afc15c826f04da019451f82a480a32a84002817f154e26642a8400b951a00dc00c8aaf069a0014215877f0e9a002c55487f5108e014449487ea80172a840028aaf08560d340c08a9d00262a3401b807701aa17fc177817f19ce2a7c029836900160e141d98b1309de2a4c262887913f5002e0098aa1151a00dc03b805306d208ec39b80d50bfe00640058aaf069a001421582ef02fe1d3455387950aa2047442687851332233c6a384eb09ce13bc26e84e500b2184c1d9837f010e02141328a45141a01ea043c477042102160148003150a2a04544802d051e019454c836904762a343e687cf0e9e0a7c1548a3f0516114444f8167090e1e5a03dc68f000a0bbc1378265062e201c090830a80a72a3439b8aa1002600dc03b80d50bfe00640058aaf069a001421582ef02fe1d2c55282eb0f821e8c41384c30f5e134c27484ef09b6139427680470c261a841c283b306c6015c0298cf1141a292402140578936126470140538052000c5428a81151200b4147805f070a091c2698a93151a1f343e7874f03060b3c520828d08a2227c0a9869d0d65010e123800505de09bc67882fb152e328201bc5ff0032004c0058aaf069a001421582ef154205fc544800315021f3c54280090e9e2acc5df84c50bee161427384e5030202040428057153a07140d980510a1a155c554893100f6021c11d8043100e20f4132826d00ca00b4126809508aa014c2cb80370b2a0aa41ba80c3073a379a029cab30bc617841cf8201163a2a62021c0190bfe2acc557800508560bbc0098aa102fe2efc26285850102014403d8aa70f0a0d3404281c50366155c3e780091262010c54f81c303022a742fb868f00161b9c32988510c72125402986111531021e5538785154a1ebc309860700a501ee5548aaf000a10ac00c82ef00262a840bf8bbf098a1614040834d010a155c0e181c509da13941238399065234944648ca104d9014e54f8ab30fa21f3c5438a830e9e1d345538d470f6e214430588d70bb61be43b386a50e51) (ReplayFast.packedGroup 6 0x18cc54f887d0fbe028a009c00b000a2a843e887cf155603541788015005e2acc00d8aa90042006c0098aa1001600540178ab3000a2aac178817f079613bc2628c711b6a123455383931632267444a8b1a8037004c0138aa1001600540178ab3000a2aac17880d502fe2a240018a81150a348c1e883cb09de130c262844102fa31c424b848d151a2a9c04c85ff0e7a2c645c7899d1a9220f4549862f0c4a1e0455888b700f22a9454e823b06d233bc2308031005a0f9c17a8507061a0c3c40183b080272a840058015005e2acc009800515560bc406a87d10f9e00ac55487fb1be6006c010c3a9074e2adc42f8b6506d22a9c6da88d7163e2a9200dca9f00161fec002842d151a1cf42ff8433154200bc55982f101aa05fc1e485f5078e13bc00d802119a6069c558804903620e5c0d58dc312321aa44a781e103aa248c02882e5098e00a4553899d06d22c6a028caa115662a7c0fd800b000a10b4546873d0bfe10cc20a841d084a2a240018a81150a12ec23584570bb605b42f0825707220fa427d864b034100ae002842d151a2a840058015005e2acc55582f101aa348c2778021009200ac1b4836f0f490126550800b005e2acc002817f001a188c376899d172a2a4c23584c680572a840058015005e2acc0028aab01aa0bc469183c3079210b4546873d0bfe10cc0bf8baf0d76121c01484bb00562a7c4748a99198e08047188169031a050c46d402b870e03542a281fb18d900a627783cd0792002c002842d151a1cf42ff8433082a2a840178ab305e203540bf82e5098e28ec553899d15321e0458b8aa5153e08ec66981ab10c5008600d8ab109de0f240058005085a2a3439e85ff08662a840178ab305e203540bf87d10f9a106417284c714762a9c4ce8a99001a1e0458b86bb11762a7c3678cd303561aa200dc4ef079a0f240058005085a2a3439e8433082a2a840178ab305e203541a8836b02f21bb454940158026001455582f115420354005864901fe0e9c55185c1077e0f2c00d8015133e00840198cef154a1f0c4408a930052223454e873b0056114c55487fb1236338c4a8808311de243448888368057002c07f8aa3154a1f0c4408a931542223454e873b006600146ac8e351532184c26b8b950f5e10c454f88ef156238840f183ea8053002c07f8aa3000a2aac1788aa101aa19241d383cb003600840198cef154a1f0c4408a9304ca08f411f8267002a267c1e783cd0b82004c544800315022a1439e86f11116338c554883d00a2114c1268481007635645ae8ab11532078c24583bb0b4d00860058015133e006c0028aab05e22a8406a8649074e0f2c1e783cd0b820f2407f8aa300262a342ff873d0de2222c69e8ce315520144240803b0051005600d800515560bc455080d50c920e9c27783cb0792002c07f8aa302fe1d3c3a58ab31b9213342408015006633bc1338aa50f8622043d38a93008e115c1dc802100562aa43fd8df3153e00de0d78cd280572a8c55580d50c920e9c1e58265047a08fc1338ab31512000c5408a851aba114c1268d5907ce2a6429d8e22802b00145598dc915560bc455080d50c920e9c1e48013001605fc54680190e7a1bc44458bcb043a087c558818d134a2a7439c8d190ff6005200dc00515560bc455080d50c920e9c1e783cd0b820f2400580ff1546004c219842d098212fc54685ff0e7a1bc469e801b133e338c5548d5d005200ec01b8ae11166017c04789068053002c39e8aa1000a05fc558829d0b4e069c28b8e21153d006e002842d151a1bc4005873d097e10cc55582f11542035432483a70792004c0bf8ab3014e0064558821d043e26940c68a9d0e7234643ec80159552151c3534013800a2aac1788aa101aa002c0098027002a160c407802f0035009e5508aab00162a8c23c80a9082a03fc3cd8aa5005e0da41d68ab2802b004c0028aab05e22a840058015004e00bc00d8ab309de05f2013c033154206fc009800515560bc406a800b02fe2a240018a81150a28c452a80710c920f241e683bf079624f410d8e1f025209946778267047e2a9401187c311022a4c6a98149028e2ac45ae83b9007601cc0b080590196012200ac013000a2aac1788aa1001605fc544800315022a145468027005e006c55983cb09de005463884c302e62e3c262844116322ac4553841915322a4c4ce8db5091a1a543128781072601e45528a9d19de225423081b9005a00a435783e6804f002c546873d0bfe004c0028aab05e22a845328a5500e219243788a131116329c1e485c107a20f341e783cb1a7a009c4cf802b0076014455487fb123637544aa810f0a22243446180d9120e18bc32c4051806e2a9c6ae88b3048e241c13687c304762a9201bc787199900ae3788aa1000a2ac4037829d19ed009e55080051556002c0bf8ab31b9200645d5893d155206cc0924019951a002c44586f10e7a2a84100831e8027002c002843308561052005caaf001601ac555834700262a840028aaf1556035417880190b06203c02b401980162a8c009803707f21fe4554801915422abc02881bf000a2aac178847902fe1f343e785650ac6339c2868a9f005622744198e410d222a9430e878300ea0da4553869f07920efc277893d098a11043b9849b0932046c54c80270e8d00ae5578013154201440df80050ac61434004800b1546))))) ((.seq ((.seq (ReplayFast.packedGroup 6 0x28e40f181e90a9e005c08883e2806f156401b403d800a004c00f8ab31ab6002c00789ab002a208c347880910e6006c4a38dab00d6006401980ff19e20b6c272805d004e23dc01a84890686312c25e83370562091c42a8853108e1f245448a81150a2a1c5418a8b06520cbc1798b8316ee2db45b3805109fe20ac413882d106208ec67d80bf007a0104581809f01550146002800b002620246d5806b003200cc00789ab002a208c3478873003603fc00f8ab31ab633c419b8855108e091c19782f5065223244a382db09ca017401388f7006a126454c8489091e12f4477888b04fa15e42dc828510a61f24550817f1512000c5408a85156200fc01d8a9f035e0df40948d0b08de0664027c01703d2088201dcab106f62acc00589ab10121a3c0028a87150624743b68951132a145c2d88a1512be235432f403590aa001400588091b5601ac550817f150e2a0c56c8abb099a016454c84771ce62a4c55888310d8e1da437240278016004c404806b0d1e007c55980051b560064019800f135600544118873003603fc6ad8cf105b60174272833704fa091c42a8847128e2a840bf8a8900062a045428027091e122401a81c10e6a1cec39e81291a162a7c54e8105191e03941d540358016004c404806b0d1e007c55980051b560064019800f135600544118873003603fc6ad8cf105b601744a3885509ca009c24c8a990d2e241c25e85b9006a247c2a5894d12aa2a7c535855912da1db45588995006f29f42d840358016004c404806b0d1e007c55980051b560064019800f135600544118873003603fc6ad8cf105b601744a3885509ca009c24c8a990d2e241c19b82b10af2091c4238aa10652232401a80370c2e013c535803f00762ac2027ca991bf2253426889830dc500fe0df8776806f23240058809000a02746568a9f142637e201ac5ff141232b2013c00b1356003c00288091b5601ac550817f1576133454c84810d2e241a00fc01300d60064019800b001e26ac00a88230d1e2024439801b01fe00146d58aa102fe2a1c5418bbf1bd2007c4a38d5b1312262c67882db09ca2b6455d84cd00b22a6423b8e730d2e2a4c55886e50d8e20c200fc01300d600640198005177e00a400589ab002a1a3c4048de9001e208c439801b01fe36ac550817f00562a7c39a8027111623bc01a85db0f7a14ec3e987d7006e0a1418982b105b609f419b84e5099a39cc1758ab104760ddc00f8d0b007e088201bccef02d613fc5584035800a002c5508013177e26ac00a868f101237a40358019006600a40158a9f0e6a009c47388f7001e208c439801b01fe36ac0bf82050402080c54c8d5919e20b6c27284cd006a01643088ad8806b002c009800f1356005441180051ce62ac441582eb06ee01ac11d8477152620246d580330d1e21cc00d80ff15323564678833704fa0b6c1898247153e37a45df8aa102fe2a1c54186e50dc61b1c1ad860b0c4e016a015c5451b41009e009806b003200cc0028bbf0052002c4d580150d1e20246f4800f104621cc00d80ff1b562a840bf87dd004e178c2ed820103f6080c54c86971ab2091c678828506260b6c13e833709ca133424084771ce60bac698890715262ac411d8377118e2b64030804f00b6342c10d803f0ec6252c53e89788053004c005800f13560054411868f101221cc00d80ff000a36ac0358aa102fe17b42fb8a1e804f002c4d588090d1e00142fe87cf00122a1c2ff8a310de228245148a2b129a196449680930c7e1ce4057401980261a3c007800b101226ac00a887310462a342ff873d0de2222c35d80191566211c42980291296009c4a64029801626ac404868f000a00042fe8a8714ca284c32d86591192024c31f86510e1238b200cc00b151a222c39e80130d1e003c40489ab002a21cc0028bbf1bd200643ee80210bb629fc4c2894c8043002c546873d0bfe1bc444586bb0026003c4d5801510461a3c4048873003603fc0028dab00d62a840bf85ed0bee133423b8e7305d634c45498ab119de1a644158031008a196200dc00b1356202434780050bfa10cc217842d151a17fc39e86f10d76252c4a6802115521f7c00d8cac8043002c0028809085e26ac219842d151a1cf44a6894b0bfe32bc37886bb001e1a3c3f080211566009e4c08df9120e2a7c4b680a301b61992010c7e100161cf42ff88090d1e17f43e780090a8e26144968817194a006e33280970e1218ca00ac013001626ac07f800f000a20246d5806b0d1e2a840bf8a8915022a145438a830efe1d343a58a8b01aa192456e8b35165e00540108aa90fe637cc5598a9f03f6006c1d98a6d071a0e445b2838301061fa443e8d591a8e23ac47088e70c8a043c30b861315a61de45ca8adb0476296c5868bad161211dc739845515f22a4c558834315e2207c4158b9d18962bac581875515c6010436a8ad10f962b244998035157d006e0058013101200846f98a9f0fe62acc55080d5000a05fc1e4803700350086009801515420354002800b01fe20246d5806b01be0f2c277801b006633bc67882eb10fd006e1e683d10026002c0028a7314c6284432489ab00d620243478a8d0bfe1cf4378888b0cb2252c35d8a7101b61c2401d80d8802b002c0028a73142226ac00788090d1e17f4219842d151a17fc39e86f10cb632bc32c894b129a1aec04987090e3e) (ReplayFast.packedGroup 6 0x4459e8a890f9a1f3c545852b0a8e15040138033005200dc10285c9040207d41018ae90b622a640ee81e903ce084c2898517153a38fc6858b790e521c8c0708c4b0df2190c37f8b850c722df454a8b6f169a2da46b34037802601ac01380331542002c003802f156615040028bbf101236ac0bf8015098a17dc0158a9f0e6a39d42e18ab11ce61c3427284eb09c61a3c544800315022a142ee85890b1a162c00f8601006a07740f3859f153a00dc10e80d3019e19641f480930c7608f4181403795622a840058007005e2acc0098e75000a39cc2fb8bbf0bba00d40ee8a9d0b3e079c30085890e6a170c38684eb00d620243478a8900062a0454281bd0432328432c88c90c86024c31d8303047e08f41f38d110096033201acab10b86138c550800502fe2a240018a81150a169c10f85131bed00a6009806b0066002c54f8735000e39d400288091b562a840178ab3177e05fc00a84c50b862ac4739870d09ca13642fb8a8900062a045428897107a007c13283d90696162411f85150a2e2ba43f680fb0232253c0f1829d0426080435c80f301ae04ba013caa10016001c0178ab30a5600140098bbf101236ac0bf8015098a17dc0158a9f156239cc73a8a8d0bfe009c2e4820115d22a6414e86950e65009e002800b002620246d58007154200bc5598bbf02fe005426284e500d62a3444b883d0bee00ac54f87351cea170c5588e730e1a138c544800315022a142ee8589003e01b4018802d043a087c0e481dd038d006e0058aa1000a001c0178ab300262efc4048dab02fe005426285f700562a7c39a8e750b862ac4739870d00d6132c27684e509b22a240018a81150a32ec24a85e3040a2a642c4801b0066007c6d18df5126a008471f81291a161c8c46486470652093c12680d7023203a41484021802601ac002800b101236ac00a8007154200bc5598bbf02fe13142728e750b862ac4739870d0bee178c2c48033003e18042c58cbb040607d40158a9f0e6a13b43478a8900062a0454281bd036a084c10b8ca10cb22a742d388c90c8e024c31c85130652093c126824307ce00e426a401f9512000c5408a85107a099453c8266803700140058013101236ac0038015154200bc559817f092a2a645df8cbb040607d410284c50bee00ac54f87351cea170c5588e730e1a13b426d806b151a17fc34a86a511d21ccc49a829d0e46169c46486470a2a144c1948a9d049a21e434e82fe802b2a840058007005e2acc00988090d1e007c4d3801500360e1c6f440158016004c00f89a7000a2024217842d151a10cc39c8a9d0e7a25345508007005e2acc3ee85ff177e36ac0bf85eb0bd217dc263841900922ebc2438015153e07ec04e8397034500560058005085a2a3439e85ff1542001c0178ab30026005438f8a99195a034c0db8cc68037002c002842d151a1cf4219801310122a84003802f1566007c4d387dd177e006a00fc00b000a10b4546873d0bfe004c035841d084a10cc5508007005e2acc5df88091b5605fc544800315022a145588e751ce6131c27185c3002e16ac00f839d0b9e3444068821e803f2a840058007005e2acc219800500262024217842d151a1cf45588e731cea2efc0bf8dab098e170c2ff80170b4e145c4a785470bee006e01585db153e080400a8a98802f2a340f1829d15261bb469e4015801600142168a8d0e7a10cc34a8b16800f004c005800f13560054411868f101221cc00d87c901fe00146d5806b154205fc0038aa90fe637cc383884b10922acc54f8bbf03f6005c3a1873b011a2a7400c801f15610066002800b101236ac550817f1ce62b9c27184cc802f002c00980070fe62acc4048df3153e1a3c00789ab002a21cc554884b154207ec0028bbf002e176c2a488d910921c1c411801b0f9203fc6d5806b02fe25344458a8d006606bc00c801f89fe20ac413882d047633bc031828519a50066550800b002620240038df3153e1fcc559868f001e26ac00a88731552212c0fd8005177e005c2ed88d90a9225344458a8d035e01ac01989510bba1c1c5538823003603fc6d5817f156239cc2c68517099a138c2e184e909b2139410e81291a1633bc0678186802f0014009800b000e1fcc5598bbf00d600840198028800f004c005800f13560054411868f101221cc00d87c901fe00146d5806b15422a1c54180190066007c55989471ab6214c67882db04fa139402e802711ee222c477803509322a6400b893903821cd439d84d1153a039c6d4807f0cee1bcc00386e8802f0014009801f1566356c005800f13560054411868f101221cc00d89471b5601ac00c803301fe33c416d84e500ba009c47b803509322a644298a87150600f448f8017105620c44828ddc802f00f40028013003e2acc6ad800b001e26ac00a88230d1e2024439801b128e36ac0358019006603fc67882db09ca017401388f7006a126454c8489091e23bc445827d050a214c3e48aa102fe2a240018a81150a2ac400b8a9f035e0df429f81291a1611bc0cd804e802f002c009800f135600544118ab106f6007c559803d123e00146ad868f101221cc00d89471b5601ac00c803301fe33c416d84e500ba009c47b803509322a64244848f097a23bc44583370b72091c42a8853108e1f245508a890f9a000c3b68995006e00ec4a888c90a2e0cb42d885a705ea))) ((.seq (ReplayFast.packedGroup 6 0x2aa44048aa1000e00bc5598df3153e07ec002817f1b562efc00a84c509c6008c54681af043a03543838aa709b201ac0198129020e034406780611a1608840b884e90bee2a240018a81150a32ec2ee82c70a7a0734013c44d06be13cc1f440238016004c01089a7002a2a84003802f156620240048df3153e07ec5548005177e36ac035868f02fe225c0118a9d004e32ec3c884c910ee26c44168625001a021c26540278042002c009889700462a74486873d134e20240048df3153e2a84003802f156623642a4895080470084002800b002620246d58007154200bc5598bbf02fe005426284e509c600246f98a9f03f601ac3a581ab044208740ec806d152633bc3d18aa4804300140058013101236ac0038aa1005e2acc5df817f002a131427284e10bee170c27180091be62a7c0fd8aa900d62a240018a81150a1dfc3a68ab11cea39cc26580210992040404187e90f22178446489b1126a009c12f8033035e09941338221034608fc11e80230b3e041c3be402780122a840058007005e2acc00980210992020c5548005101236ac5588e7300d6005473a84cb177e37cc54f81fb02fe04043c889b1126a1dfc3a687e900322a7439d84c509c62a342ff8017802e1afc0d386990d3a019c3d98a928043004c0028ab11ce6001c73a800b101236ac550802f15662efc0bf8015098a17dc0048df3153e07ec554877f0e9a32ec2ee871d0a86152401a8849108a20fc3f381e7154e007e464801b8192033c56240159542002c003802f1566004c40480091be62a7c0fd8aa9000a2efc347817f0f9a17f43bf874d086610bc2168a8d0bfe1cf400a89a7072e1ce44a685490036176c26487e911921afc21d86ed175e370c08781a3163a08e41c6821d10ee034c41587fd0cb1006e550800b000e00bc5598013101200246f98a9f000a10b4546873d086610bc00a89a7129a15241cb85ff03f62aa45df8dab0d1e05fc2f585e90bee087426380d30832192c0248dc3034500560058005085a2a3439e85ff002601ac20e84331542001c0178ab3101200246f98a9f03f62efc6d5817f156239d473980170023131c2e180350b55002600280131542002c003802f15662efc4048dab00d605fc00a84c50bee136c27280110056002454f89a70e6a006c0198da5003e20b44118369015a0bac5918047152600843e9890d153a07642c840218026001c550800b005e00145598bbf0022002400f882d101236ac0bf8015098a1394035801b006636944d3882306d22c8c5498aa5015a181c5a3836306d61a3c43e85f700562a7c39a84ed09b22a1c5418cbb0bc607d410180271b46294c5068a49111a010c54e8aa70c6a182a00fc0050016004c4048dab000e2a840178ab3177e05fc00a84c509ca01ac00d80331b4a17dc008802b153e1cd400489a709b213bc27384eb0d1e2a1c541801f104621cc4158827104a2a9411d8cef134209bc2ce824715262a9c3058755004232ec24a85e3040a2a644ae86930c221b1c375875106b61c6c0de8ca080431f4c18d890f0619006e0058aa1000a001c0178ab300262efc4048dab02fe005426285f7002200ac54f87350012269c27284e300d61f342fe8a8d0bfe225c41e80210a761f4c4868a9d0052006c416802d154a350c59187c10c462a4c21d882303b21ccc06a8e31153100b600980071542002c017800515662efc0088009151a225c03588091b5600540bf84c509ca20f4010853b0052006c41689a70bee00ac54f813d06d22a9c3c2882280530bac22a846104760222010c0050016004c4048dab000e2a840178ab3177e05fc00a84c509ca01ac5468897107a004400489a70bee00ac54f84e91512000c5408a85197612542f181f504062a643528021105a0d64013805f005a2b84061878506da208a013c013000e2a84005802f000a2acc5df8011001220b44048dab02fe005426284e500d620f44d38a8900062a045428da504ca208c11f836d018500860058013151a225c2ff8aa1000a001c0178ab3177e20246d5817f002a13142fb801100562a7c39a8009134e1394277806b0d1e17f400f801b08ee0bac5498cef027a23340188aa70cb21e1404986331045006e55080050016004c4048dab000e00bc5598bbf02fe005426284ef0022007c00489a700d6132c00d88271045007e06a83b280372f04552401195661f443e7874f0e9a0e7c1cc8aa7163a235c3dd40098026001c73a8005001620246d58aa1005e2acc5df817f002a13142e18ab11ce61c3403584cb09da139426c84ef0b0a17dc2718a8900062a04542802b153e1cd40048cbb092a178c00d8203153216240088033007e008400f8e3f0c02009c2d3821b0a26145c06980d11a222544650824d1242261a013ca991542002c003802f1566080c1028005002620246d5868f0f9e078c0f3821515260ecc349882310e61f24064884f0d021462008caa10016001c0178ab31562001400988091b562efc0bf8015098a17dc00485e30b16162424a8a991976080c0fa802b153e1cd473a85c31ce61c34272806b0d1e2a240018a81150a2a342ff88970d2a20f400f873300ca01b4018802d053a1964061809301761352004c00b15420014003802f1566004c5df88091b5605fc00a84c50bee00ac54f8735001239d42e18ab11ce61c340c884d900d62a145438a811506) (ReplayFast.packedGroup 6 0x1200140058007102636ac550817f0fa21f3c3bf874d00221a3c03583450676045c5548df315662a7c5df81fb0026269c3838aa7001e131416184e109ba00040d784090006132408087e913622324322861d001a1f8c0d181090415000e550800502fe002c00388131b560044035811715662efc004800f098a138c19d8df3153e00040d78cd301a2033c03081fb0442136427485f70d1e0d145548013134e1c1c5538a8900062a045428cbb0bba005416385430a7a07340b880271a150006002800b000e204c6d5801100d6045c5598bbf00122a840bf800f098a139c2fe80010d1e0d1419d8aa90026269c3838aa7048a0d245438a83151a17fc39e8cad0cb2192c3228093002a13241d089b110ee189400687c1105a2e743198aa50b3a02fc0438a93054e1eac2ae8cb505660aec032848700490056005800710260d24008868f0e7a17fc32c8093195a225c0028dab00d6045c5598bbf00122a840bf800f098a139426f84db09d2139c2fb84e30bfa0d1419d8aa90026269c3838aa71be62a7c0fd8245069a2a243e6800315022a1465d85dd01da1c742a1853d177a09a4487890d1216092c54e80450c6606ac0ed81d30cde19c44118cd31a8600343e08061019e03ac163801d089a0d7c14b80f0801f0044347800700d60d1419d8aa90016204c00989a70e0e2a9c3278aa1022e2acc6f98a9f03f600145df8245069a00246d5834902fe2a1c541800f01fe379434684ff1362209c4168bb51092018c5ce8015151a00cc0d78cd3046208d414284e31a16102413484cd0d2e01340238760802b17fc39e888b031232b2009caa1000e004403581171566002c409833b1be62a7c0fd8005177e2aa40048dab02fe2a240018a81150a1dfc3a68ab11ce6133427185c30bee13840098e750e1a005c0d78cd30442033c06881d7002a132408087e902da178446485890346041c0828242802b2a845588007002201ac08b8ab30016204c19d8df3153e07ec00480051b5605fc5df8e73099a138c00b81af0442075c66980d1019e170c0098e750e1a13642fb8a8900062a045428cbb0bba00542a185890b1617fc0b88242802f00440098e75001200140058007102636ac550817f00d6045c5598bbf156239cc26684e509ce0cec5548245068a1a3c54685ff112e00542648083002e24d438389b1154e1f04552829f054e01943e240178016001c4098349002201ac19d8df3153e0024002811715662efc55081fb1562006454e873b151a17fc65680131b5605fc73984cd09c6005a00ac007002201ac19d8aa90016204c1a48df3153e0024002811715662efc55081fb1562006454e873b195a1914347864b002639d46d5817f1ce613342fb8cbb0bba1c742a18845107e00d455381e70035004e00480050016001c4098dab154205fc008806b022e2acc5df8ab11ce613342fb833b1be62a7c0fd8aa9068a1a3c3bf874d001e26ac6f289b10e0e0dec3e48bb510922a9c2ed85dd0a86152401a87e703ce007a008c0090016001c4098aa1000a05fc3a58aab01aa0d141888339154611e46e98aa9034a00bc5538ab3132613bc63840098016001c4098349000a17f4219842f085a10545468345067617fc39e8aab155232b43478659012600244d38739129a18cc3ef88768013002c002842d151a1cf42ff8433000e204c1a48415068a2aac656833b1be62a7c35f8aa1022e2acc0fd868f0cb22efc20e842f1b5605fc55880db1ce60a744a589ab1cea0042003c00b154200140bf87d10f9e1dfc3a680130d1e20240358dab000e00bc5598bbf00122aa46f98a9f03f6005426284e309b200844d38023151a134401981af09ae087454c80d50e0e0b0c01484c90fd226c4322861d001a082a014c0130d1e002c01089a70012))))))))))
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
def cut : Nat := 0x9000000000200000100000000002000000000000000000000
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
((.up 2 [1, 10, 18]), 0x4a05402803),
((.up 2 [1, 10, 34]), 0x8a05402803),
((.low 2 [4, 6, 10, 18, 34, 66]), 0x2082102202402803004005),
((.up 3 [1, 7, 19]), 0x4e03c03803),
((.up 3 [1, 7, 35]), 0x8e03c03803),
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
((.up 6 [8, 2, 14]), 0x3a04406805),
((.up 6 [8, 2, 22]), 0x5a04406805),
((.up 6 [8, 2, 38]), 0x9a04406805),
((.up 6 [8, 14, 22]), 0x5a0740880d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.up 6 [8, 14, 38]), 0x9a0740880d),
((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.low 6 [5, 2, 14, 22, 38, 70]), 0x2182302602c03803405004),
((.cycle [6, 8, 70, 72]), 0x1222340880d),
((.endpt 5 0), 0x86903),
((.up 7 [8, 3, 15]), 0x3e04407807),
((.up 7 [8, 3, 23]), 0x5e04407807),
((.up 7 [8, 3, 39]), 0x9e04407807),
((.up 7 [8, 15, 23]), 0x5e07c0880f),
((.up 7 [8, 15, 39]), 0x9e07c0880f),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.low 7 [5, 3, 15, 23, 39, 71]), 0x21c2382702e03c03c05006),
((.cycle [7, 8, 71, 72]), 0x12223c0880f),
((.endpt 6 0), 0x87903),
((.up 8 [7, 6, 72]), 0x1220440780d),
((.up 8 [7, 4, 72]), 0x12204407809),
((.up 8 [7, 16, 72]), 0x1220840880f),
((.up 8 [7, 40, 72]), 0x1221440880f),
((.up 8 [6, 4, 72]), 0x12204406809),
((.up 8 [6, 16, 72]), 0x1220840880d),
((.up 8 [6, 24, 72]), 0x1220c40880d),
((.up 8 [6, 40, 72]), 0x1221440880d),
((.up 8 [4, 16, 72]), 0x12208408809),
((.up 8 [4, 24, 72]), 0x1220c408809),
((.up 8 [16, 24, 72]), 0x1220c410811),
((.up 8 [16, 40, 72]), 0x12214410811),
((.up 8 [24, 40, 72]), 0x12214418811),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x2201401802002203806008),
((.cycle [8, 16, 72, 80]), 0x14224410811),
((.cycle [8, 24, 72, 88]), 0x16224418811),
((.cycle [8, 40, 72, 104]), 0x1a224428811),
((.up 9 [11, 13, 1]), 0x3605c09803)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.up 9 [13, 1, 25]), 0x6606c09803),
((.up 10 [12, 2, 42]), 0x640a805),
((.up 10 [12, 26, 42]), 0xd40c815),
((.up 10 [12, 42, 74]), 0x2540c815),
((.up 10 [14, 2, 42]), 0x740a805),
((.up 10 [14, 26, 42]), 0xd40e815),
((.up 10 [14, 42, 74]), 0x2540e815),
((.up 10 [2, 26, 42]), 0xd40a805),
((.up 10 [2, 42, 74]), 0x2540a805),
((.up 10 [26, 42, 74]), 0x2541a815),
((.low 10 [9, 12, 14, 2, 26, 74]), 0x2282501a01c03005409004),
((.cycle [10, 12, 74, 76]), 0x2540c815),
((.cycle [10, 26, 42, 58]), 0x1d41a815),
((.endpt 9 0), 0x8a903),
((.up 11 [12, 27, 43]), 0xae0dc0c817),
((.up 11 [15, 3, 43]), 0xae07c0b807),
((.up 11 [3, 27, 43]), 0xae0dc0b807),
((.up 11 [27, 43, 75]), 0x12e15c1b817),
((.low 11 [9, 15, 3, 27, 43, 75]), 0x22c2582b03603c05c09006),
((.low 11 [12, 9, 15, 3, 27, 75]), 0x22c2581b01e03005c09006),
((.cycle [11, 27, 43, 59]), 0xee15c1b817),
((.endpt 10 0), 0x8b903),
((.up 12 [4, 28, 76]), 0xe40c809),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x2301601c0200320580a008),
((.up 13 [14, 15, 77]), 0x13607c0e81b),
((.up 13 [14, 29, 77]), 0x1360ec0e81b),
((.up 13 [14, 45, 77]), 0x13616c0e81b),
((.up 13 [15, 29, 77]), 0x1360ec0f81b),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x2341681d01e03806c0900a),
((.cycle [13, 14, 77, 78]), 0x13a26c0e81b),
((.cycle [13, 15, 77, 79]), 0x13e26c0f81b),
((.cycle [13, 29, 77, 93]), 0x17626c1d81b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.cycle [13, 45, 77, 109]), 0x1b626c2d81b),
((.endpt 12 0), 0x8d903),
((.endpt 12 9), 0x8d915),
((.up 14 [13, 6, 30]), 0x7a0740d80d),
((.low 14 [16, 10, 6, 30, 46, 78]), 0x2382702e03c0400740a00c),
((.up 15 [13, 7, 31]), 0x7e07c0d80f),
((.low 15 [16, 11, 7, 31, 47, 79]), 0x23c2782f03e04007c0b00e),
((.up 16 [15, 8, 32]), 0x820840f811),
((.up 16 [14, 8, 32]), 0x820840e811),
((.up 16 [12, 8, 32]), 0x820840c811),
((.up 16 [8, 32, 48]), 0xc210410811),
((.up 17 [19, 1, 49]), 0xc609c11803),
((.up 17 [25, 1, 49]), 0xc60cc11803),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 22, 2]), 0x5a0a412805),
((.up 18 [20, 22, 50]), 0xca0b414825),
((.up 18 [20, 22, 82]), 0x14a0b414825),
((.up 18 [20, 26, 2]), 0x6a0a412805),
((.up 18 [20, 26, 50]), 0xca0d414825),
((.up 18 [20, 26, 82]), 0x14a0d414825),
((.up 18 [20, 2, 50]), 0xca0a412805),
((.up 18 [22, 26, 2]), 0x6a0b412805),
((.up 18 [22, 26, 50]), 0xca0d416825),
((.up 18 [22, 26, 82]), 0x14a0d416825),
((.up 18 [26, 2, 50]), 0xca0d412805),
((.low 18 [17, 22, 26, 2, 50, 82]), 0x2482903203405809411004),
((.low 18 [17, 20, 26, 2, 50, 82]), 0x2482903203405009411004),
((.low 18 [17, 20, 22, 2, 50, 82]), 0x2482903202c05009411004),
((.low 18 [17, 20, 22, 26, 2, 82]), 0x2482901a02c05009411004),
((.endpt 17 0), 0x92903),
((.endpt 17 5), 0x9290d),
((.up 19 [20, 23, 27]), 0x6e0bc14827)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.up 19 [20, 23, 3]), 0x5e0a413807),
((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 27, 3]), 0x6e0a413807),
((.up 19 [20, 27, 51]), 0xce0dc14827),
((.up 19 [20, 27, 83]), 0x14e0dc14827),
((.up 19 [20, 3, 51]), 0xce0a413807),
((.up 19 [20, 51, 83]), 0x14e19c14827),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.low 19 [17, 23, 27, 3, 51, 83]), 0x24c2983303605c09c11006),
((.low 19 [20, 17, 27, 3, 51, 83]), 0x24c2983303605009c11006),
((.low 19 [20, 17, 23, 27, 3, 83]), 0x24c2981b02e05009c11006),
((.cycle [19, 20, 27, 28]), 0x720dc14827),
((.endpt 18 0), 0x93903),
((.endpt 18 10), 0x93917),
((.endpt 18 12), 0x9391b),
((.up 20 [19, 18, 28]), 0x720a413825),
((.up 20 [19, 28, 52]), 0xd20e414827),
((.up 20 [18, 28, 52]), 0xd20e414825),
((.up 20 [28, 52, 84]), 0x1521a41c829),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x2502a0340380600a412008),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x2502a0340380600a413008),
((.low 20 [19, 18, 24, 4, 52, 84]), 0x2502a03403005209812008),
((.low 20 [19, 18, 24, 28, 4, 84]), 0x2502a01c03005209812008),
((.low 20 [19, 18, 24, 28, 4, 52]), 0x2501a01c03005209812008),
((.endpt 19 7), 0x94911),
((.up 21 [22, 23, 29]), 0x760bc1682b),
((.up 21 [22, 23, 53]), 0xd60bc1682b),
((.up 21 [23, 29, 85]), 0x1560ec1782b),
((.up 21 [23, 53, 85]), 0x1561ac1782b),
((.low 21 [22, 17, 29, 5, 53, 85]), 0x2542a83503a0580ac1100a),
((.cycle [21, 22, 53, 54]), 0xda1ac1682b),
((.up 22 [21, 18, 30]), 0x7a0b415825)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.up 22 [21, 30, 6]), 0x7a0b41580d),
((.up 22 [21, 30, 54]), 0xda0f41682b),
((.up 22 [21, 6, 54]), 0xda0b41580d),
((.up 22 [18, 30, 6]), 0x7a0b41280d),
((.up 22 [18, 30, 54]), 0xda0f416825),
((.up 22 [30, 54, 86]), 0x15a1b41e82d),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 18, 30, 6, 54, 86]), 0x2582b03603c05a0a81200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.low 22 [21, 24, 18, 6, 54, 86]), 0x2582b03603005a0a81200c),
((.low 22 [21, 24, 18, 30, 54, 86]), 0x2582b03603c0600b415024),
((.low 22 [21, 24, 18, 30, 6, 86]), 0x2582b01e03005a0a81200c),
((.cycle [22, 30, 54, 62]), 0xfa1b41e82d),
((.endpt 21 19), 0x96929),
((.up 23 [21, 19, 31]), 0x7e0bc15827),
((.up 23 [21, 31, 55]), 0xde0fc1782b),
((.up 23 [19, 31, 55]), 0xde0fc17827),
((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 31, 7, 55, 87]), 0x25c2b83703e0600bc1500e),
((.low 23 [24, 21, 19, 7, 55, 87]), 0x25c2b83703005e0a81300e),
((.low 23 [24, 21, 19, 31, 55, 87]), 0x25c2b83703e0600bc15026),
((.cycle [23, 31, 55, 63]), 0xfe1bc1f82f),
((.endpt 22 19), 0x97929),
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
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.up 25 [26, 27, 57]), 0xe60dc1a833),
((.up 26 [25, 30, 10]), 0x7a0d419815),
((.up 26 [30, 18, 10]), 0x7a0d412815),
((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014),
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014),
((.low 26 [25, 28, 30, 18, 58, 90]), 0x2682d03a03c0700d419024),
((.cycle [26, 28, 30, 32]), 0x820f41c835),
((.endpt 25 19), 0x9a929),
((.endpt 25 21), 0x9a92d),
((.up 27 [25, 31, 19]), 0x7e0dc19827),
((.up 27 [25, 31, 59]), 0xee0fc1b833),
((.up 27 [25, 19, 59]), 0xee0dc19827),
((.up 27 [31, 19, 11]), 0x7e0dc13817),
((.up 27 [31, 19, 59]), 0xee0fc1b827),
((.up 27 [19, 11, 59]), 0xee0dc13817),
((.up 27 [19, 59, 91]), 0x16e1dc1b827),
((.low 27 [25, 31, 19, 11, 59, 91]), 0x26c2d83b03e06e0c813016),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x26c2d83b03e0700dc13016),
((.low 27 [28, 25, 19, 11, 59, 91]), 0x26c2d83b03806e0c813016),
((.cycle [27, 28, 31, 32]), 0x820fc1c837),
((.cycle [27, 28, 59, 60]), 0xf21dc1c837),
((.up 28 [27, 26, 32]), 0x820e41b835),
((.up 28 [27, 26, 60]), 0xf20e41b835),
((.up 28 [27, 32, 20]), 0x820e41b829),
((.up 28 [27, 32, 12]), 0x820e41b819),
((.up 28 [27, 32, 60]), 0xf21041c837),
((.up 28 [26, 32, 20]), 0x820e41a829),
((.up 28 [26, 32, 12]), 0x820e41a819),
((.up 28 [26, 32, 60]), 0xf21041c835),
((.up 28 [26, 20, 60]), 0xf20e41a829),
((.up 28 [32, 20, 12]), 0x820e414819),
((.up 28 [32, 20, 60]), 0xf21041c829)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.up 28 [32, 20, 92]), 0x1721041c829),
((.up 28 [32, 12, 60]), 0xf21041c819),
((.up 28 [32, 60, 92]), 0x1721e420839),
((.low 28 [27, 26, 20, 12, 60, 92]), 0x2702e03c03906c0d014018),
((.endpt 27 0), 0x9c903),
((.up 29 [30, 31, 13]), 0x7e0f41d81b),
((.up 29 [30, 13, 61]), 0xf60f41d81b),
((.up 29 [31, 21, 13]), 0x7e0ec1581b),
((.up 29 [31, 13, 61]), 0xf60fc1d81b),
((.up 30 [29, 32, 26]), 0x820f41d835),
((.up 30 [29, 32, 22]), 0x820f41d82d),
((.up 30 [29, 32, 62]), 0xfa1041e83b),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 14]), 0x820f41a81d),
((.up 30 [32, 26, 62]), 0xfa1041e835),
((.up 30 [32, 26, 94]), 0x17a1041e835),
((.up 30 [32, 22, 14]), 0x820f41681d),
((.up 30 [32, 22, 62]), 0xfa1041e82d),
((.up 30 [32, 22, 94]), 0x17a1041e82d),
((.up 30 [32, 14, 62]), 0xfa1041e81d),
((.up 30 [32, 62, 94]), 0x17a1f42083d),
((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [22, 14, 62]), 0xfa0f41681d),
((.low 30 [29, 26, 22, 14, 62, 94]), 0x2782f03e03d0740d01601c),
((.up 31 [32, 29, 27]), 0x820fc1d837),
((.up 31 [32, 29, 23]), 0x820fc1d82f),
((.up 31 [32, 29, 63]), 0xfe1041f83b),
((.up 31 [32, 27, 23]), 0x820fc1b82f),
((.up 31 [32, 27, 15]), 0x820fc1b81f),
((.up 31 [32, 27, 63]), 0xfe1041f837),
((.up 31 [32, 27, 95]), 0x17e1041f837),
((.up 31 [32, 23, 15]), 0x820fc1781f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.up 31 [32, 23, 63]), 0xfe1041f82f),
((.up 31 [32, 15, 63]), 0xfe1041f81f),
((.up 31 [32, 63, 95]), 0x17e1fc2083f),
((.up 31 [29, 23, 63]), 0xfe0fc1d82f),
((.up 31 [27, 23, 63]), 0xfe0fc1b82f),
((.up 31 [27, 63, 95]), 0x17e1fc1f837),
((.up 31 [23, 15, 63]), 0xfe0fc1781f),
((.low 31 [29, 27, 23, 15, 63, 95]), 0x27c2f83f03f0740d81701e),
((.endpt 30 0), 0x9f903),
((.up 32 [31, 30, 28]), 0x820fc1e839),
((.up 32 [31, 30, 16]), 0x820fc1e821),
((.up 32 [31, 28, 16]), 0x820fc1c821),
((.up 32 [30, 28, 16]), 0x820f41c821),
((.low 32 [30, 28, 24, 16, 64, 96]), 0xa00410780e018020),
((.low 32 [31, 28, 24, 16, 64, 96]), 0xa004107c0e018020),
((.low 32 [31, 30, 24, 16, 64, 96]), 0xa004107c0f018020),
((.low 32 [31, 30, 28, 16, 64, 96]), 0xa004107c0f01c020),
((.low 32 [31, 30, 28, 24, 64, 96]), 0xa004107c0f01c030),
((.low 32 [31, 30, 28, 24, 16, 96]), 0x5002083e0780e018020),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x5002083e0780e018020),
((.endpt 31 2), 0xa0907),
((.endpt 31 7), 0xa0911),
((.endpt 31 13), 0xa091d),
((.endpt 31 14), 0xa091f),
((.endpt 31 19), 0xa0929),
((.endpt 31 21), 0xa092d),
((.endpt 31 22), 0xa092f),
((.endpt 31 25), 0xa0935),
((.endpt 31 26), 0xa0937),
((.up 34 [36, 38, 42]), 0x13424845),
((.up 34 [36, 42, 50]), 0x19424845),
((.up 34 [36, 42, 2]), 0x12422805)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 34 [38, 42, 2]), 0x13422805),
((.up 34 [42, 50, 2]), 0x19422805),
((.cycle [34, 36, 42, 44]), 0x16424845),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 51]), 0xce13c24847),
((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [36, 43, 51]), 0xce15c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.up 35 [39, 43, 3]), 0xae13c23807),
((.low 35 [33, 39, 43, 51, 3, 99]), 0x28c3183305609c11c21006),
((.endpt 34 0), 0xa3903),
((.up 36 [35, 34, 52]), 0xd212423845),
((.up 36 [35, 44, 4]), 0xb212423809),
((.up 36 [35, 52, 4]), 0xd212423809),
((.up 36 [35, 4, 100]), 0x19212423809),
((.up 36 [34, 52, 4]), 0xd212422809),
((.up 36 [34, 4, 100]), 0x19212422809),
((.up 36 [44, 52, 4]), 0xd216424809),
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
((.endpt 35 13), 0xa491d),
((.endpt 35 14), 0xa491f),
((.endpt 35 19), 0xa4929),
((.endpt 35 21), 0xa492d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.endpt 35 22), 0xa492f),
((.endpt 35 26), 0xa4937),
((.endpt 35 31), 0xa4941),
((.up 37 [38, 39, 45]), 0xb613c2684b),
((.up 37 [38, 39, 53]), 0xd613c2684b),
((.low 37 [39, 33, 45, 53, 5, 101]), 0x2943283505a09c12c2100a),
((.low 37 [38, 33, 45, 53, 5, 101]), 0x2943283505a09812c2100a),
((.endpt 36 0), 0xa5903),
((.endpt 36 12), 0xa591b),
((.endpt 36 18), 0xa5927),
((.up 38 [37, 34, 46]), 0xba13425845),
((.up 38 [37, 46, 54]), 0xda1742684b),
((.up 38 [37, 54, 6]), 0xda1342580d),
((.up 38 [37, 54, 102]), 0x19a1b42684b),
((.up 38 [46, 54, 6]), 0xda1742680d),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.low 38 [37, 40, 46, 54, 6, 102]), 0x2983303605c0a01342500c),
((.low 38 [37, 40, 34, 54, 6, 102]), 0x2983303605009a1282200c),
((.low 38 [37, 40, 34, 46, 6, 102]), 0x2983302e05009a1282200c),
((.low 38 [37, 40, 34, 46, 54, 102]), 0x2983303605c0a013425044),
((.low 38 [37, 40, 34, 46, 54, 6]), 0x2981b02e05009a1282200c),
((.endpt 37 21), 0xa692d),
((.endpt 37 22), 0xa692f),
((.endpt 37 31), 0xa6941),
((.endpt 37 35), 0xa6949),
((.up 39 [37, 35, 47]), 0xbe13c25847),
((.up 39 [37, 35, 55]), 0xde13c25847),
((.up 39 [37, 35, 7]), 0x9e12c2380f),
((.up 39 [37, 47, 55]), 0xde17c2784b),
((.up 39 [37, 47, 7]), 0xbe13c2580f),
((.up 39 [37, 55, 7]), 0xde13c2580f),
((.up 39 [35, 47, 55]), 0xde17c27847)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.up 39 [35, 55, 7]), 0xde13c2380f),
((.up 39 [35, 55, 103]), 0x19e1bc27847),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 47, 55, 7, 103]), 0x29c3383705e0a013c2500e),
((.low 39 [40, 37, 35, 55, 7, 103]), 0x29c3383705009e1282300e),
((.low 39 [40, 37, 35, 47, 7, 103]), 0x29c3382f05009e1282300e),
((.low 39 [40, 37, 35, 47, 55, 103]), 0x29c3383705e0a013c25046),
((.low 39 [40, 37, 35, 47, 55, 7]), 0x29c1b82f05009e1282300e),
((.cycle [39, 47, 55, 63]), 0xfe1bc2f84f),
((.endpt 38 7), 0xa7911),
((.endpt 38 21), 0xa792d),
((.endpt 38 22), 0xa792f),
((.endpt 38 31), 0xa7941),
((.endpt 38 35), 0xa7949),
((.endpt 38 37), 0xa794d),
((.up 40 [39, 38, 8]), 0xa213c26811),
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
((.up 42 [41, 46, 34]), 0x17429845),
((.up 42 [41, 46, 58]), 0x1d42e853),
((.up 42 [41, 34, 58]), 0x1d429845)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.up 42 [46, 34, 58]), 0x1d42e845),
((.low 42 [44, 46, 34, 58, 10, 106]), 0x5506a0740b816022014),
((.low 42 [41, 46, 34, 58, 10, 106]), 0x5506a0740b814822014),
((.low 42 [41, 44, 34, 58, 10, 106]), 0x5506a0740b014822014),
((.low 42 [41, 44, 46, 58, 10, 106]), 0x5506a0740b816029014),
((.low 42 [41, 44, 46, 34, 10, 106]), 0x5506a05c0b014822014),
((.low 42 [41, 44, 46, 34, 58, 106]), 0x5506a0740b816029044),
((.low 42 [41, 44, 46, 34, 58, 10]), 0x5503a05c0b014822014),
((.cycle [42, 44, 46, 48]), 0x1842e859),
((.endpt 41 35), 0xaa949),
((.endpt 41 37), 0xaa94d),
((.up 43 [41, 47, 35]), 0xbe15c29847),
((.up 43 [41, 47, 59]), 0xee17c2b853),
((.up 43 [41, 35, 59]), 0xee15c29847),
((.up 43 [41, 35, 11]), 0xae14c23817),
((.up 43 [41, 35, 107]), 0x1ae15c29847),
((.up 43 [41, 59, 11]), 0xee15c29817),
((.up 43 [41, 59, 107]), 0x1ae1dc2b853),
((.up 43 [47, 35, 59]), 0xee17c2b847),
((.up 43 [47, 35, 107]), 0x1ae17c2b847),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.low 43 [44, 41, 47, 35, 11, 107]), 0x2ac3582f0580ae14823016),
((.low 43 [44, 41, 47, 35, 59, 107]), 0x2ac3583b05e0b015c29046),
((.low 43 [44, 41, 47, 35, 59, 11]), 0x2ac1d82f0580ae14823016),
((.cycle [43, 47, 59, 63]), 0xfe1dc2f857),
((.endpt 42 26), 0xab937),
((.endpt 42 35), 0xab949),
((.up 44 [43, 42, 48]), 0x1842c857),
((.up 44 [43, 42, 36]), 0x1642b849),
((.up 44 [43, 42, 60]), 0x1e42c857),
((.up 44 [43, 42, 108]), 0x3642c857)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.up 44 [43, 48, 60]), 0xf21842c857),
((.up 44 [43, 36, 60]), 0xf21642b849),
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
((.up 45 [46, 61, 13]), 0xf61742d81b),
((.up 45 [47, 61, 13]), 0xf617c2d81b),
((.up 45 [41, 61, 13]), 0xf616c2981b),
((.up 45 [37, 61, 13]), 0xf616c2581b),
((.low 45 [46, 47, 41, 37, 61, 109]), 0x2b43683d05e0b816c2904a),
((.up 46 [45, 48, 42]), 0x1842e85b),
((.up 46 [45, 42, 38]), 0x1742d84d),
((.up 46 [45, 42, 62]), 0x1f42e85b),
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
((.up 46 [38, 62, 110]), 0x1ba1f42e84d),
((.up 47 [48, 45, 43]), 0xc217c2d857)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.up 47 [48, 45, 39]), 0xc217c2d84f),
((.up 47 [48, 45, 63]), 0xfe1842f85b),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 63]), 0xfe1842f857),
((.up 47 [48, 43, 15]), 0xc217c2b81f),
((.up 47 [48, 43, 111]), 0x1be1842f857),
((.up 47 [48, 39, 63]), 0xfe1842f84f),
((.up 47 [48, 39, 111]), 0x1be1842f84f),
((.up 47 [48, 63, 15]), 0xfe1842f81f),
((.up 47 [48, 63, 111]), 0x1be1fc3085f),
((.up 47 [45, 43, 39]), 0xbe16c2b84f),
((.up 47 [45, 43, 63]), 0xfe17c2d857),
((.up 47 [43, 39, 63]), 0xfe17c2b84f),
((.up 47 [43, 39, 15]), 0xbe15c2781f),
((.up 47 [43, 63, 15]), 0xfe17c2b81f),
((.up 47 [43, 63, 111]), 0x1be1fc2f857),
((.up 47 [39, 63, 15]), 0xfe17c2781f),
((.up 47 [39, 63, 111]), 0x1be1fc2f84f),
((.cycle [47, 48, 111, 112]), 0x1c237c3085f),
((.low 48 [46, 44, 40, 64, 16, 112]), 0x580700610b816028020),
((.low 48 [47, 44, 40, 64, 16, 112]), 0x580700610bc16028020),
((.low 48 [47, 46, 40, 64, 16, 112]), 0x580700610bc17028020),
((.low 48 [47, 46, 44, 64, 16, 112]), 0x580700610bc1702c020),
((.low 48 [47, 46, 44, 40, 16, 112]), 0x2c03803085e0b816028020),
((.low 48 [47, 46, 44, 40, 64, 112]), 0x580700610bc1702c050),
((.low 48 [47, 46, 44, 40, 64, 16]), 0x5803085e0b816028020),
((.endpt 47 1), 0xb0905),
((.endpt 47 2), 0xb0907),
((.endpt 47 7), 0xb0911),
((.endpt 47 11), 0xb0919),
((.endpt 47 14), 0xb091f),
((.endpt 47 19), 0xb0929)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.endpt 47 21), 0xb092d),
((.endpt 47 22), 0xb092f),
((.endpt 47 25), 0xb0935),
((.endpt 47 26), 0xb0937),
((.endpt 47 31), 0xb0941),
((.endpt 47 35), 0xb0949),
((.endpt 47 37), 0xb094d),
((.endpt 47 38), 0xb094f),
((.endpt 47 41), 0xb0955),
((.endpt 47 42), 0xb0957),
((.endpt 47 44), 0xb095b),
((.up 49 [50, 51, 113]), 0x1c619c32863),
((.up 49 [50, 53, 113]), 0x1c61ac32863),
((.up 49 [50, 57, 113]), 0x1c61cc32863),
((.up 49 [51, 53, 113]), 0x1c61ac33863),
((.up 49 [51, 57, 113]), 0x1c61cc33863),
((.up 49 [53, 57, 113]), 0x1c61cc35863),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c8350660c818c21022),
((.cycle [49, 50, 113, 114]), 0x1ca38c32863),
((.endpt 48 0), 0xb1903),
((.endpt 48 12), 0xb191b),
((.endpt 48 17), 0xb1925),
((.endpt 48 18), 0xb1927),
((.endpt 48 20), 0xb192b),
((.endpt 48 29), 0xb193d),
((.endpt 48 30), 0xb193f),
((.endpt 48 34), 0xb1947),
((.endpt 48 36), 0xb194b),
((.endpt 48 40), 0xb1953),
((.up 50 [49, 52, 54]), 0xda1a432863),
((.up 50 [49, 54, 58]), 0xea1b432863),
((.up 50 [49, 54, 18]), 0xda19431825)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.low 50 [52, 54, 58, 34, 18, 114]), 0x2c83903a06c0d019422024),
((.endpt 49 31), 0xb2941),
((.endpt 49 35), 0xb2949),
((.endpt 49 47), 0xb2961),
((.up 51 [52, 49, 55]), 0xde1a433863),
((.up 51 [49, 55, 59]), 0xee1bc33863),
((.up 51 [49, 55, 35]), 0xde19c31847),
((.up 51 [49, 55, 19]), 0xde19c31827),
((.up 51 [49, 59, 35]), 0xee19c31847),
((.up 51 [49, 35, 19]), 0xce18c23827),
((.low 51 [52, 55, 59, 35, 19, 115]), 0x2cc3983b06e0d019c23026),
((.endpt 50 35), 0xb3949),
((.endpt 50 47), 0xb3961),
((.up 52 [51, 56, 60]), 0xf21c434867),
((.up 52 [51, 56, 36]), 0xe21a433849),
((.up 52 [51, 60, 36]), 0xf21a433849),
((.up 52 [51, 36, 20]), 0xd219c24829),
((.up 52 [50, 56, 60]), 0xf21c434865),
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
((.cycle [52, 56, 116, 120]), 0x1e23a438869)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.up 53 [54, 55, 49]), 0xde1b435863),
((.up 53 [54, 49, 61]), 0xf61b435863),
((.up 53 [54, 49, 37]), 0xda1ac3184b),
((.up 53 [54, 49, 21]), 0xda1ac3182b),
((.up 53 [55, 49, 61]), 0xf61bc35863),
((.up 53 [55, 49, 37]), 0xde1ac3184b),
((.up 53 [49, 61, 37]), 0xf61ac3184b),
((.up 53 [49, 61, 21]), 0xf61ac3182b),
((.up 53 [49, 37, 21]), 0xd618c2582b),
((.up 54 [53, 56, 62]), 0xfa1c43686b),
((.up 54 [53, 56, 38]), 0xe21b43584d),
((.up 54 [53, 56, 22]), 0xe21b43582d),
((.up 54 [53, 62, 38]), 0xfa1b43584d),
((.up 54 [53, 62, 22]), 0xfa1b43582d),
((.up 54 [53, 38, 22]), 0xda1ac2682d),
((.up 54 [56, 50, 62]), 0xfa1c436865),
((.up 54 [56, 50, 38]), 0xe21b43284d),
((.up 54 [56, 50, 22]), 0xe21b43282d),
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
((.low 54 [53, 50, 62, 38, 22, 118]), 0x2d83b03e06d0d41902602c),
((.low 54 [53, 56, 50, 62, 22, 118]), 0x2d83b03e0700da1a83202c),
((.low 54 [53, 56, 50, 62, 38, 118]), 0x2d83b03e0700da1a83204c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.cycle [54, 56, 118, 120]), 0x1e23b43886d),
((.endpt 53 0), 0xb6903),
((.endpt 53 18), 0xb6927),
((.endpt 53 48), 0xb6963),
((.up 55 [56, 53, 39]), 0xe21bc3584f),
((.up 55 [56, 53, 23]), 0xe21bc3582f),
((.up 55 [56, 51, 63]), 0xfe1c437867),
((.up 55 [56, 51, 39]), 0xe21bc3384f),
((.up 55 [56, 51, 23]), 0xe21bc3382f),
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
((.low 55 [56, 53, 51, 63, 23, 119]), 0x2dc3b83f0700de1a83302e),
((.cycle [55, 56, 119, 120]), 0x1e23bc3886f),
((.endpt 54 36), 0xb794b),
((.endpt 54 48), 0xb7963),
((.up 56 [55, 54, 52]), 0xe21bc36869),
((.up 56 [55, 54, 120]), 0x1e21c43786d),
((.up 56 [55, 52, 120]), 0x1e21c437869)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.up 56 [54, 52, 120]), 0x1e21c436869),
((.low 56 [54, 52, 64, 40, 24, 120]), 0x5c0780710d81a028030),
((.low 56 [55, 52, 64, 40, 24, 120]), 0x5c0780710dc1a028030),
((.low 56 [55, 54, 64, 40, 24, 120]), 0x5c0780710dc1b028030),
((.low 56 [55, 54, 52, 64, 24, 120]), 0x5c0780710dc1b034030),
((.low 56 [55, 54, 52, 64, 40, 120]), 0x5c0780710dc1b034050),
((.low 56 [55, 54, 52, 64, 40, 24]), 0x5c03886e0d81a028030),
((.endpt 55 1), 0xb8905),
((.endpt 55 2), 0xb8907),
((.endpt 55 7), 0xb8911),
((.endpt 55 13), 0xb891d),
((.endpt 55 14), 0xb891f),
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
((.up 57 [58, 59, 49]), 0xee1d439863),
((.up 57 [59, 61, 49]), 0xf61dc39863),
((.up 57 [59, 49, 41]), 0xee1cc31853),
((.up 57 [61, 49, 41]), 0xf61cc31853),
((.up 57 [61, 49, 25]), 0xf61cc31833),
((.low 57 [58, 59, 61, 41, 25, 121]), 0x2e43c83d0760e81cc29032),
((.endpt 56 47), 0xb9961)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.up 58 [57, 60, 42]), 0x1e43a873),
((.up 58 [57, 60, 26]), 0xf21d439835),
((.up 58 [57, 62, 42]), 0x1f43a873),
((.up 58 [57, 42, 26]), 0x1d439835),
((.up 58 [60, 62, 42]), 0x1f43c875),
((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 50, 42]), 0x1e43a865),
((.up 58 [60, 42, 26]), 0x1e43a835),
((.up 58 [60, 42, 122]), 0x3d43c875),
((.up 58 [62, 50, 42]), 0x1f43a865),
((.up 58 [62, 42, 26]), 0x1f43a835),
((.up 58 [62, 42, 122]), 0x3d43e875),
((.up 58 [42, 26, 122]), 0x3d43a835),
((.low 58 [57, 60, 62, 50, 26, 122]), 0x2e83d03e0780ea1c832034),
((.cycle [58, 60, 122, 124]), 0x1f23d43c875),
((.endpt 57 10), 0xba917),
((.endpt 57 53), 0xba96d),
((.up 59 [60, 57, 63]), 0xfe1e43b873),
((.up 59 [60, 57, 43]), 0xf21dc39857),
((.up 59 [60, 57, 27]), 0xf21dc39837),
((.up 59 [60, 63, 51]), 0xfe1e43b867),
((.up 59 [60, 63, 43]), 0xfe1e43b857),
((.up 59 [60, 63, 27]), 0xfe1e43b837),
((.up 59 [60, 63, 123]), 0x1ee1fc3c877),
((.up 59 [60, 51, 43]), 0xf21dc33857),
((.up 59 [60, 51, 27]), 0xf21dc33837),
((.up 59 [60, 43, 27]), 0xf21dc2b837),
((.up 59 [60, 43, 123]), 0x1ee1e43b857),
((.up 59 [60, 27, 123]), 0x1ee1e43b837),
((.up 59 [57, 63, 43]), 0xfe1dc39857),
((.up 59 [57, 63, 27]), 0xfe1dc39837),
((.up 59 [57, 43, 27]), 0xee1cc2b837)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.up 59 [63, 51, 43]), 0xfe1dc33857),
((.up 59 [63, 51, 27]), 0xfe1dc33837),
((.up 59 [63, 43, 27]), 0xfe1dc2b837),
((.up 59 [63, 43, 123]), 0x1ee1fc3b857),
((.up 59 [63, 27, 123]), 0x1ee1fc3b837),
((.up 59 [43, 27, 123]), 0x1ee1dc2b837),
((.low 59 [57, 63, 51, 43, 27, 123]), 0x2ec3d83f0770e41982b036),
((.low 59 [60, 57, 63, 51, 27, 123]), 0x2ec3d83f0780ee1c833036),
((.endpt 58 0), 0xbb903),
((.endpt 58 48), 0xbb963),
((.endpt 58 54), 0xbb96f),
((.up 60 [59, 58, 28]), 0xf21dc3a839),
((.up 60 [59, 58, 124]), 0x1f21e43b875),
((.up 60 [59, 52, 28]), 0xf21dc34839),
((.up 60 [58, 52, 124]), 0x1f21e43a869),
((.up 60 [52, 44, 124]), 0x1f21e434859),
((.up 60 [52, 28, 124]), 0x1f21e434839),
((.low 60 [58, 64, 52, 44, 28, 124]), 0x5e07c0790e81a02c038),
((.low 60 [59, 64, 52, 44, 28, 124]), 0x5e07c0790ec1a02c038),
((.low 60 [59, 58, 52, 44, 28, 124]), 0x2f03e03c8760e81a02c038),
((.low 60 [59, 58, 64, 44, 28, 124]), 0x5e07c0790ec1d02c038),
((.low 60 [59, 58, 64, 52, 44, 124]), 0x5e07c0790ec1d034058),
((.low 60 [59, 58, 64, 52, 44, 28]), 0x5e03c8760e81a02c038),
((.endpt 59 11), 0xbc919),
((.endpt 59 19), 0xbc929),
((.endpt 59 21), 0xbc92d),
((.endpt 59 22), 0xbc92f),
((.endpt 59 31), 0xbc941),
((.endpt 59 35), 0xbc949),
((.endpt 59 37), 0xbc94d),
((.endpt 59 38), 0xbc94f),
((.endpt 59 41), 0xbc955)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.endpt 59 42), 0xbc957),
((.endpt 59 47), 0xbc961),
((.endpt 59 55), 0xbc971),
((.up 61 [62, 63, 57]), 0xfe1f43d873),
((.up 61 [62, 63, 53]), 0xfe1f43d86b),
((.up 61 [62, 63, 45]), 0xfe1f43d85b),
((.up 61 [62, 63, 29]), 0xfe1f43d83b),
((.up 61 [62, 63, 125]), 0x1f61fc3e87b),
((.up 61 [62, 57, 125]), 0x1f61f43d873),
((.up 61 [62, 53, 125]), 0x1f61f43d86b),
((.up 61 [63, 53, 45]), 0xfe1ec3585b),
((.up 61 [63, 53, 29]), 0xfe1ec3583b),
((.up 61 [63, 45, 125]), 0x1f61fc3d85b),
((.low 61 [63, 57, 53, 45, 29, 125]), 0x2f43e83f07b0e41a82d03a),
((.endpt 60 12), 0xbd91b),
((.up 62 [61, 58, 30]), 0xfa1ec3a83d),
((.up 62 [61, 54, 30]), 0xfa1ec3683d),
((.up 62 [61, 54, 126]), 0x1fa1f43d86d),
((.up 62 [54, 30, 126]), 0x1fa1f43683d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x5f07e07d0e81b02e03c),
((.low 62 [61, 58, 54, 46, 30, 126]), 0x2f83f03e87a0e81b02e03c),
((.low 62 [61, 64, 54, 46, 30, 126]), 0x5f07e07d0f41b02e03c),
((.low 62 [61, 64, 58, 46, 30, 126]), 0x5f07e07d0f41d02e03c),
((.low 62 [61, 64, 58, 54, 30, 126]), 0x5f07e07d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x5f07e07d0f41d03605c),
((.endpt 61 21), 0xbe92d),
((.endpt 61 22), 0xbe92f),
((.endpt 61 31), 0xbe941),
((.endpt 61 35), 0xbe949),
((.endpt 61 37), 0xbe94d),
((.endpt 61 38), 0xbe94f),
((.endpt 61 42), 0xbe957)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.endpt 61 47), 0xbe961),
((.endpt 61 55), 0xbe971),
((.endpt 61 59), 0xbe979),
((.up 63 [61, 59, 55]), 0xfe1ec3b86f),
((.up 63 [61, 59, 31]), 0xfe1ec3b83f),
((.up 63 [61, 55, 31]), 0xfe1ec3783f),
((.up 63 [61, 55, 127]), 0x1fe1fc3d86f),
((.up 63 [61, 47, 31]), 0xfe1ec2f83f),
((.up 63 [61, 31, 127]), 0x1fe1fc3d83f),
((.up 63 [59, 55, 31]), 0xfe1dc3783f),
((.up 63 [59, 55, 127]), 0x1fe1fc3b86f),
((.up 63 [55, 31, 127]), 0x1fe1fc3783f),
((.low 63 [61, 59, 55, 47, 31, 127]), 0x2fc3f83f87a0ec1b82f03e),
((.low 63 [64, 59, 55, 47, 31, 127]), 0x5f87f07f0ec1b82f03e),
((.low 63 [64, 61, 55, 47, 31, 127]), 0x5f87f07f0f41b82f03e),
((.low 63 [64, 61, 59, 47, 31, 127]), 0x5f87f07f0f41d82f03e),
((.low 63 [64, 61, 59, 55, 31, 127]), 0x5f87f07f0f41d83703e),
((.low 63 [64, 61, 59, 55, 47, 127]), 0x5f87f07f0f41d83705e),
((.endpt 62 21), 0xbf92d),
((.endpt 62 22), 0xbf92f),
((.endpt 62 26), 0xbf937),
((.endpt 62 31), 0xbf941),
((.endpt 62 35), 0xbf949),
((.endpt 62 37), 0xbf94d),
((.endpt 62 38), 0xbf94f),
((.endpt 62 42), 0xbf957),
((.endpt 62 47), 0xbf961),
((.endpt 62 55), 0xbf971),
((.endpt 62 59), 0xbf979),
((.endpt 62 61), 0xbf97d),
((.up 65 [66, 97, 1]), 0x21441803),
((.up 65 [67, 97, 1]), 0x21c41803)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.up 68 [72, 76, 84]), 0x2a448889),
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
((.up 74 [76, 78, 90]), 0x2d44e895),
((.up 74 [76, 90, 106]), 0x3545a895),
((.up 74 [76, 90, 10]), 0x2d44a815),
((.low 74 [73, 78, 66, 90, 106, 10]), 0x3505a09c12a24842014)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.cycle [74, 76, 106, 108]), 0x3646a895),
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
((.up 76 [75, 74, 108]), 0x3644b895),
((.low 76 [74, 80, 68, 92, 108, 12]), 0x6c0b814025044018),
((.low 76 [75, 80, 68, 92, 108, 12]), 0x6c0b814025844018),
((.low 76 [75, 74, 68, 92, 108, 12]), 0x6c0b812c25044018),
((.low 76 [75, 74, 80, 92, 108, 12]), 0x6c0b81402584a018),
((.low 76 [75, 74, 80, 68, 108, 12]), 0x6c0a012c25044018),
((.low 76 [75, 74, 80, 68, 92, 12]), 0x5c0a012c25044018),
((.low 76 [75, 74, 80, 68, 92, 108]), 0x6c0b81402584a088),
((.cycle [76, 92, 108, 124]), 0x3e46c8b9),
((.up 77 [78, 79, 13]), 0x13e2744d81b),
((.up 77 [78, 93, 13]), 0x1762744d81b),
((.up 77 [78, 109, 13]), 0x1b62744d81b),
((.up 77 [79, 93, 13]), 0x17627c4d81b),
((.up 77 [93, 109, 13]), 0x1b62ec4d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0x3685d09e13826c4908a),
((.up 78 [77, 74, 70]), 0x13a26c4a88d),
((.up 78 [77, 74, 94]), 0x17a2744d895),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 78 [77, 70, 110]), 0x1ba2744d88d),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.low 78 [80, 74, 70, 94, 110, 14]), 0x3705e0a013a2504601c)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.up 79 [77, 75, 95]), 0x17e27c4d897),
((.up 79 [77, 75, 111]), 0x1be27c4d897),
((.up 79 [77, 71, 95]), 0x17e27c4d88f),
((.up 79 [77, 71, 111]), 0x1be27c4d88f),
((.up 79 [77, 95, 111]), 0x1be2fc4f89b),
((.low 79 [80, 75, 71, 95, 111, 15]), 0x3785f0a013e2584701e),
((.up 80 [79, 76, 72]), 0x2844f891),
((.up 80 [79, 72, 112]), 0x1c22844f891),
((.up 80 [78, 76, 72]), 0x2844e891),
((.up 80 [78, 72, 112]), 0x1c22844e891),
((.up 80 [76, 72, 112]), 0x38450891),
((.up 81 [82, 65, 113]), 0x1c629451883),
((.up 82 [84, 86, 90]), 0x16a2b4548a5),
((.up 82 [84, 86, 18]), 0x15a2a452825),
((.up 82 [84, 90, 18]), 0x16a2a452825),
((.up 82 [86, 90, 18]), 0x16a2b452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x3905a0ac14a28842024),
((.low 82 [81, 84, 90, 66, 114, 18]), 0x3905a0a814a28842024),
((.up 83 [84, 87, 91]), 0x16e2bc548a7),
((.up 83 [84, 87, 19]), 0x15e2a453827),
((.up 83 [84, 91, 19]), 0x16e2a453827),
((.up 83 [87, 91, 19]), 0x16e2bc53827),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x3985b0ae14e28843026),
((.low 83 [84, 81, 91, 67, 115, 19]), 0x3985b0a814e28843026),
((.low 83 [84, 81, 87, 67, 115, 19]), 0x398570a814e28843026),
((.cycle [83, 84, 91, 92]), 0x1722dc548a7),
((.up 84 [83, 82, 68]), 0x15229c52889),
((.up 84 [83, 82, 116]), 0x1d22a4538a5),
((.up 84 [83, 116, 20]), 0x1d22a453829),
((.low 84 [82, 88, 92, 68, 116, 20]), 0x3a05c0b015229044028),
((.low 84 [83, 88, 92, 68, 116, 20]), 0x3a05c0b015229844028),
((.low 84 [83, 82, 92, 68, 116, 20]), 0x3a05c0a914c29044028)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.low 84 [83, 82, 88, 68, 116, 20]), 0x3a0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 20]), 0x2e0580a914c29044028),
((.low 84 [83, 82, 88, 92, 68, 116]), 0x3a05c0b015229852088),
((.up 85 [86, 87, 93]), 0x1762bc568ab),
((.low 85 [87, 81, 93, 69, 117, 21]), 0x3a85d0ae1562884502a),
((.up 86 [85, 82, 118]), 0x1da2b4558a5),
((.up 86 [88, 118, 22]), 0x1da2c45682d),
((.up 86 [82, 118, 22]), 0x1da2b45282d),
((.low 86 [88, 82, 94, 70, 118, 22]), 0x3b05e0b015a2904602c),
((.low 86 [85, 82, 94, 70, 118, 22]), 0x3b05e0ad1542904602c),
((.low 86 [85, 88, 94, 70, 118, 22]), 0x3b05e0b015a2a84602c),
((.low 86 [85, 88, 82, 70, 118, 22]), 0x3b0580ad1542904602c),
((.low 86 [85, 88, 82, 94, 118, 22]), 0x3b05e0b015a2a85202c),
((.low 86 [85, 88, 82, 94, 70, 22]), 0x2f0580ad1542904602c),
((.up 87 [85, 83, 95]), 0x17e2bc558a7),
((.up 87 [85, 83, 119]), 0x1de2bc558a7),
((.up 87 [83, 71, 119]), 0x1de2bc5388f),
((.low 87 [88, 83, 95, 71, 119, 23]), 0x3b85f0b015e2984702e),
((.low 87 [88, 85, 95, 71, 119, 23]), 0x3b85f0b015e2a84702e),
((.low 87 [88, 85, 83, 71, 119, 23]), 0x3b8580af1542984702e),
((.low 87 [88, 85, 83, 95, 119, 23]), 0x3b85f0b015e2a85302e),
((.low 87 [88, 85, 83, 95, 71, 23]), 0x2f8580af1542984702e),
((.up 88 [87, 86, 72]), 0x1622bc56891),
((.up 88 [87, 84, 72]), 0x1622bc54891),
((.up 88 [87, 72, 120]), 0x1e22c457891),
((.up 88 [86, 84, 72]), 0x1622b454891),
((.up 88 [86, 72, 120]), 0x1e22c456891),
((.up 88 [84, 72, 120]), 0x1e22c454891),
((.up 89 [90, 91, 93]), 0x1762dc5a8b3),
((.low 89 [91, 93, 81, 73, 121, 25]), 0x3c85d0b616628849032),
((.low 89 [90, 91, 81, 73, 121, 25]), 0x3c85b0b416628849032),
((.cycle [89, 90, 91, 92]), 0x1722dc5a8b3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.up 90 [89, 82, 74]), 0x16a2cc52895),
((.up 90 [89, 74, 122]), 0x1ea2d459895),
((.up 90 [94, 82, 74]), 0x17a2d452895),
((.up 90 [94, 74, 122]), 0x1ea2f45a895),
((.up 90 [82, 74, 122]), 0x1ea2d452895),
((.low 90 [92, 94, 82, 74, 122, 26]), 0x3d05e0b816a2904a034),
((.low 90 [89, 94, 82, 74, 122, 26]), 0x3d05e0b51642904a034),
((.low 90 [89, 92, 82, 74, 122, 26]), 0x3d05c0b51642904a034),
((.low 90 [89, 92, 94, 74, 122, 26]), 0x3d05e0b816a2c84a034),
((.low 90 [89, 92, 94, 82, 122, 26]), 0x3d05e0b816a2c852034),
((.low 90 [89, 92, 94, 82, 74, 26]), 0x2f05c0b51642904a034),
((.cycle [90, 92, 122, 124]), 0x1f23d45c8b5),
((.cycle [90, 94, 122, 126]), 0x1fa3d45e8b5),
((.up 91 [89, 83, 75]), 0x16e2cc53897),
((.up 91 [95, 75, 27]), 0x17e2dc4b837),
((.up 91 [83, 75, 123]), 0x1ee2dc53897),
((.up 91 [83, 75, 27]), 0x16e29c4b837),
((.low 91 [92, 95, 83, 75, 123, 27]), 0x3d85f0b816e2984b036),
((.low 91 [92, 89, 83, 75, 123, 27]), 0x3d85c0b71642984b036),
((.low 91 [92, 89, 95, 75, 123, 27]), 0x3d85f0b816e2c84b036),
((.low 91 [92, 89, 95, 83, 123, 27]), 0x3d85f0b816e2c853036),
((.up 92 [91, 90, 84]), 0x1722dc5a8a9),
((.up 92 [91, 90, 76]), 0x2e45b8b5),
((.up 92 [91, 90, 124]), 0x1f22e45b8b5),
((.up 92 [91, 84, 76]), 0x2e45b8a9),
((.up 92 [91, 84, 124]), 0x1f22e45b8a9),
((.up 92 [91, 76, 124]), 0x3e45c8b7),
((.up 92 [90, 84, 76]), 0x2e45a8a9),
((.up 92 [90, 84, 124]), 0x1f22e45a8a9),
((.up 92 [90, 76, 124]), 0x3e45c8b5),
((.up 92 [84, 76, 124]), 0x3e45c8a9),
((.up 92 [84, 76, 28]), 0x2e454839)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.up 92 [84, 124, 28]), 0x1f22e454839),
((.up 92 [76, 124, 28]), 0x3e45c839),
((.up 93 [94, 95, 77]), 0x17e2f45d89b),
((.up 93 [94, 85, 77]), 0x17a2ec5589b),
((.up 93 [95, 85, 77]), 0x17e2ec5589b),
((.up 93 [95, 77, 125]), 0x1f62fc5d89b),
((.up 93 [89, 77, 125]), 0x1f62ec5989b),
((.up 93 [85, 77, 125]), 0x1f62ec5589b),
((.low 93 [94, 95, 89, 85, 125, 29]), 0x3e85f0bc1762c85503a),
((.up 94 [93, 90, 126]), 0x1fa2f45d8b5),
((.up 94 [93, 86, 126]), 0x1fa2f45d8ad),
((.up 94 [93, 126, 30]), 0x1fa2f45d83d),
((.up 94 [90, 86, 78]), 0x17a2d45689d),
((.up 94 [90, 86, 126]), 0x1fa2f45a8ad),
((.up 94 [90, 78, 126]), 0x1fa2f45a89d),
((.up 94 [90, 126, 30]), 0x1fa2f45a83d),
((.up 94 [86, 78, 126]), 0x1fa2f45689d),
((.up 94 [86, 126, 30]), 0x1fa2f45683d),
((.up 95 [93, 91, 127]), 0x1fe2fc5d8b7),
((.up 95 [93, 91, 31]), 0x17e2ec5b83f),
((.up 95 [93, 87, 127]), 0x1fe2fc5d8af),
((.up 95 [93, 127, 31]), 0x1fe2fc5d83f),
((.up 95 [91, 87, 127]), 0x1fe2fc5b8af),
((.up 95 [91, 87, 31]), 0x17e2dc5783f),
((.up 95 [91, 79, 127]), 0x1fe2fc5b89f),
((.up 95 [91, 127, 31]), 0x1fe2fc5b83f),
((.up 95 [87, 79, 127]), 0x1fe2fc5789f),
((.up 95 [87, 127, 31]), 0x1fe2fc5783f),
((.low 95 [96, 91, 87, 79, 127, 31]), 0x7f0bf16c2b84f03e),
((.low 95 [96, 93, 87, 79, 127, 31]), 0x7f0bf1742b84f03e),
((.low 95 [96, 93, 91, 79, 127, 31]), 0x7f0bf1742d84f03e),
((.up 97 [98, 113, 65]), 0x38c62883)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.up 97 [99, 113, 65]), 0x38c63883),
((.up 97 [101, 113, 65]), 0x38c65883),
((.up 97 [105, 113, 65]), 0x38c69883),
((.up 97 [113, 65, 33]), 0x38c41843),
((.up 99 [100, 103, 107]), 0x1ae33c648c7),
((.up 100 [104, 108, 36]), 0x1b234464849),
((.up 100 [104, 116, 36]), 0x1d234464849),
((.up 100 [108, 116, 36]), 0x1d236464849),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a0680c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x360680c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x3a06c0d019231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x3a06c0d019231862088),
((.cycle [100, 108, 116, 124]), 0x1f23a46c8c9),
((.up 102 [104, 110, 38]), 0x1ba3446684d),
((.up 102 [110, 118, 38]), 0x1da3746684d),
((.up 102 [110, 70, 38]), 0x1ba3344684d),
((.low 102 [104, 98, 110, 118, 70, 38]), 0x3b06e0d019a3104604c),
((.low 102 [101, 98, 110, 118, 70, 38]), 0x3b06e0cd1943104604c),
((.low 102 [101, 104, 98, 118, 70, 38]), 0x3b0680cd1943104604c),
((.low 102 [101, 104, 98, 110, 70, 38]), 0x370680cd1943104604c),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x3b06e0d019a3286204c),
((.low 102 [101, 104, 98, 110, 118, 70]), 0x3b06e0d019a3286208c),
((.cycle [102, 110, 118, 126]), 0x1fa3b46e8cd),
((.up 103 [111, 119, 39]), 0x1de37c6784f),
((.low 103 [101, 99, 111, 119, 71, 39]), 0x3b86f0cf1943184704e),
((.low 103 [104, 99, 111, 119, 71, 39]), 0x3b86f0d019e3184704e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x378680cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x3b86f0d019e3286304e),
((.low 103 [104, 101, 99, 111, 119, 71]), 0x3b86f0d019e3286308e),
((.up 104 [103, 102, 72]), 0x1a233c66891)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.up 104 [103, 100, 72]), 0x1a233c64891),
((.up 104 [103, 112, 72]), 0x1c234467891),
((.up 104 [103, 120, 72]), 0x1e234467891),
((.up 104 [102, 100, 72]), 0x1a233464891),
((.up 104 [102, 112, 72]), 0x1c234466891),
((.up 104 [102, 120, 72]), 0x1e234466891),
((.up 104 [100, 112, 72]), 0x1c234464891),
((.up 104 [100, 120, 72]), 0x1e234464891),
((.up 104 [112, 120, 72]), 0x1e238468891),
((.low 104 [103, 102, 100, 112, 120, 40]), 0x3c0700d119c33064050),
((.up 106 [108, 110, 42]), 0x3746c8d5),
((.up 106 [110, 122, 42]), 0x3d46e8d5),
((.up 106 [110, 74, 42]), 0x3746a895),
((.up 106 [122, 74, 42]), 0x3d46a895),
((.cycle [106, 108, 122, 124]), 0x1f23d46c8d5),
((.up 107 [111, 123, 75]), 0x1ee37c6b897),
((.up 107 [111, 123, 43]), 0x1ee37c6b857),
((.up 107 [111, 75, 43]), 0x1be35c4b857),
((.low 107 [105, 111, 99, 123, 75, 43]), 0x3d86f0d71a43184b056),
((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 76]), 0x3646b8d5),
((.up 108 [107, 112, 100]), 0x1c23646b8c9),
((.up 108 [107, 112, 124]), 0x1f23846c8d7),
((.up 108 [107, 112, 76]), 0x3846c8d7),
((.up 108 [107, 100, 124]), 0x1f23646b8c9),
((.up 108 [107, 100, 76]), 0x3646b8c9),
((.up 108 [107, 124, 76]), 0x3e46c8d7),
((.up 108 [107, 124, 44]), 0x1f23646b859),
((.up 108 [106, 112, 76]), 0x3846c8d5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows32 : List C6Projection.Row := [((.up 108 [106, 100, 76]), 0x3646a8c9),
((.up 108 [106, 124, 76]), 0x3e46c8d5),
((.up 108 [112, 100, 124]), 0x1f23846c8c9),
((.up 108 [112, 100, 76]), 0x3846c8c9),
((.up 108 [112, 124, 76]), 0x3e4708d9),
((.up 108 [112, 124, 44]), 0x1f23846c859),
((.up 108 [100, 124, 76]), 0x3e46c8c9),
((.up 108 [100, 124, 44]), 0x1f236464859),
((.up 108 [100, 76, 44]), 0x36464859),
((.up 108 [124, 76, 44]), 0x3e46c859),
((.low 108 [107, 106, 112, 100, 124, 44]), 0x3e0700d91ac35064058),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 109 [110, 125, 77]), 0x1f63746d89b),
((.up 109 [111, 125, 77]), 0x1f637c6d89b),
((.up 110 [109, 112, 102]), 0x1c23746d8cd),
((.up 110 [109, 112, 126]), 0x1fa3846e8db),
((.up 110 [109, 102, 126]), 0x1fa3746d8cd),
((.up 110 [112, 106, 102]), 0x1c23746a8cd),
((.up 110 [112, 106, 126]), 0x1fa3846e8d5),
((.up 110 [112, 102, 126]), 0x1fa3846e8cd),
((.up 110 [112, 102, 78]), 0x1c23746689d),
((.up 110 [112, 126, 78]), 0x1fa3846e89d),
((.up 110 [112, 126, 46]), 0x1fa3846e85d),
((.up 110 [102, 126, 78]), 0x1fa3746689d),
((.up 110 [102, 126, 46]), 0x1fa3746685d),
((.low 110 [112, 106, 102, 126, 78, 46]), 0x3f0700dd1a83304e05c),
((.low 110 [109, 106, 102, 126, 78, 46]), 0x3f06e8da1a83304e05c),
((.low 110 [109, 112, 106, 126, 78, 46]), 0x3f0700dd1b43504e05c),
((.low 110 [109, 112, 106, 102, 78, 46]), 0x3806e8da1a83304e05c),
((.low 110 [109, 112, 106, 102, 126, 46]), 0x3f0700dd1b43506605c),
((.cycle [110, 112, 126, 128]), 0x2023f4708dd),
((.up 111 [112, 109, 107]), 0x1c237c6d8d7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows32OK : C6Projection.checkRows cut rows32 = true := by decide +kernel
private def rows33 : List C6Projection.Row := [((.up 111 [112, 109, 103]), 0x1c237c6d8cf),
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
((.up 111 [109, 107, 127]), 0x1fe37c6d8d7),
((.up 111 [109, 103, 127]), 0x1fe37c6d8cf),
((.up 111 [107, 103, 127]), 0x1fe37c6b8cf),
((.up 111 [107, 127, 79]), 0x1fe37c6b89f),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f),
((.up 111 [103, 127, 79]), 0x1fe37c6789f),
((.up 111 [103, 127, 47]), 0x1fe37c6785f),
((.low 111 [109, 107, 103, 127, 79, 47]), 0x3f86f8da1ac3384f05e),
((.low 111 [112, 109, 107, 127, 79, 47]), 0x3f8700df1b43584f05e),
((.low 111 [112, 109, 107, 103, 79, 47]), 0x3806f8da1ac3384f05e),
((.up 112 [111, 110, 104]), 0x1c237c6e8d1),
((.up 112 [110, 108, 104]), 0x1c23746c8d1),
((.up 112 [108, 104, 48]), 0x1c236468861),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x400708dc1b034050060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x400708de1b034050060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x400708de1b834050060),
((.low 112 [111, 110, 108, 128, 80, 48]), 0x400708de1b836050060),
((.low 112 [111, 110, 108, 104, 80, 48]), 0x3846f0dc1b034050060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x400708de1b836068060),
((.low 112 [111, 110, 108, 104, 128, 80]), 0x400708de1b8360680a0),
((.up 113 [114, 97, 49]), 0x39471863)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows33OK : C6Projection.checkRows cut rows33 = true := by decide +kernel
private def rows34 : List C6Projection.Row := [((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 115 [113, 123, 83]), 0x1ee39c718a7),
((.up 116 [120, 124, 100]), 0x1f23c4748c9),
((.up 116 [120, 124, 84]), 0x1f23c4748a9),
((.up 116 [120, 124, 52]), 0x1f23c474869),
((.up 116 [120, 100, 84]), 0x1e23a4648a9),
((.up 116 [120, 100, 52]), 0x1e23a464869),
((.up 116 [120, 84, 52]), 0x1e23a454869),
((.up 116 [124, 100, 84]), 0x1f23a4648a9),
((.up 116 [124, 100, 52]), 0x1f23a464869),
((.low 116 [115, 114, 124, 100, 84, 52]), 0x3e0748e61c832054068),
((.low 116 [115, 114, 120, 100, 84, 52]), 0x3c0748e61c832054068),
((.low 116 [115, 114, 120, 124, 84, 52]), 0x3e0780e91cc39054068),
((.low 116 [115, 114, 120, 124, 100, 52]), 0x3e0780e91cc39064068),
((.cycle [116, 120, 124, 128]), 0x2023e4788e9),
((.up 117 [119, 113, 85]), 0x1de3ac718ab),
((.up 118 [120, 126, 102]), 0x1fa3c4768cd),
((.up 118 [120, 126, 86]), 0x1fa3c4768ad),
((.up 118 [120, 126, 54]), 0x1fa3c47686d),
((.up 118 [120, 102, 86]), 0x1e23b4668ad),
((.up 118 [120, 102, 54]), 0x1e23b46686d),
((.up 118 [114, 126, 86]), 0x1fa3b4728ad),
((.up 118 [126, 102, 86]), 0x1fa3b4668ad),
((.up 118 [126, 102, 54]), 0x1fa3b46686d),
((.up 118 [126, 86, 54]), 0x1fa3b45686d),
((.up 118 [102, 86, 54]), 0x1da3345686d),
((.low 118 [117, 114, 126, 102, 86, 54]), 0x3f0768ea1c83305606c),
((.low 118 [117, 120, 114, 102, 86, 54]), 0x3c0768ea1c83305606c),
((.low 118 [117, 120, 114, 126, 86, 54]), 0x3f0780ed1d43905606c),
((.cycle [118, 120, 126, 128]), 0x2023f4788ed)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows34OK : C6Projection.checkRows cut rows34 = true := by decide +kernel
private def rows35 : List C6Projection.Row := [((.up 119 [120, 127, 103]), 0x1fe3c4778cf),
((.up 119 [120, 127, 87]), 0x1fe3c4778af),
((.up 119 [120, 127, 55]), 0x1fe3c47786f),
((.up 119 [120, 103, 87]), 0x1e23bc678af),
((.up 119 [120, 103, 55]), 0x1e23bc6786f),
((.up 119 [120, 87, 55]), 0x1e23bc5786f),
((.up 119 [127, 103, 87]), 0x1fe3bc678af),
((.up 119 [127, 103, 55]), 0x1fe3bc6786f),
((.up 119 [127, 87, 55]), 0x1fe3bc5786f),
((.low 119 [117, 115, 127, 103, 87, 55]), 0x3f8778ea1cc3385706e),
((.low 119 [120, 117, 115, 103, 87, 55]), 0x3c0778ea1cc3385706e),
((.low 119 [120, 117, 115, 127, 87, 55]), 0x3f8780ef1d43985706e),
((.low 119 [120, 117, 115, 127, 103, 55]), 0x3f8780ef1d43986706e),
((.cycle [119, 120, 127, 128]), 0x2023fc788ef),
((.up 120 [119, 118, 116]), 0x1e23bc768e9),
((.up 120 [119, 118, 88]), 0x1e23bc768b1),
((.up 120 [119, 118, 56]), 0x1e23bc76871),
((.up 120 [119, 116, 104]), 0x1e23bc748d1),
((.up 120 [119, 116, 88]), 0x1e23bc748b1),
((.up 120 [119, 116, 56]), 0x1e23bc74871),
((.up 120 [119, 104, 56]), 0x1e23bc68871),
((.up 120 [119, 88, 56]), 0x1e23bc58871),
((.up 120 [118, 116, 88]), 0x1e23b4748b1),
((.up 120 [118, 116, 56]), 0x1e23b474871),
((.up 120 [116, 128, 88]), 0x2023c4748b1),
((.up 120 [116, 128, 56]), 0x2023c474871),
((.up 120 [116, 104, 56]), 0x1e23a468871),
((.up 120 [116, 88, 56]), 0x1e23a458871),
((.up 120 [128, 104, 56]), 0x2023c468871),
((.low 120 [118, 116, 128, 104, 88, 56]), 0x400788ec1d034058070),
((.low 120 [119, 116, 128, 104, 88, 56]), 0x400788ee1d034058070),
((.low 120 [119, 118, 128, 104, 88, 56]), 0x400788ee1d834058070)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows35OK : C6Projection.checkRows cut rows35 = true := by decide +kernel
private def rows36 : List C6Projection.Row := [((.low 120 [119, 118, 116, 104, 88, 56]), 0x3c4770ec1d034058070),
((.low 120 [119, 118, 116, 128, 88, 56]), 0x400788ee1d83a058070),
((.low 120 [119, 118, 116, 128, 104, 56]), 0x400788ee1d83a068070),
((.low 120 [119, 118, 116, 128, 104, 88]), 0x400788ee1d83a0680b0),
((.up 121 [122, 113, 89]), 0x1ea3cc718b3),
((.up 122 [124, 126, 106]), 0x1fa3e47a8d5),
((.up 122 [124, 126, 90]), 0x1fa3e47a8b5),
((.up 122 [124, 126, 58]), 0x1fa3e47a875),
((.up 122 [124, 106, 90]), 0x1f23d46a8b5),
((.up 122 [126, 90, 58]), 0x1fa3d45a875),
((.low 122 [121, 126, 114, 106, 90, 58]), 0x3f07a8f21c83505a074),
((.low 122 [121, 124, 126, 114, 106, 58]), 0x3f07c0f51e43906a074),
((.cycle [122, 124, 126, 128]), 0x2023f47c8f5),
((.up 123 [124, 127, 107]), 0x1fe3e47b8d7),
((.up 123 [124, 127, 91]), 0x1fe3e47b8b7),
((.up 123 [124, 127, 59]), 0x1fe3e47b877),
((.up 123 [124, 107, 91]), 0x1f23dc6b8b7),
((.up 123 [124, 107, 59]), 0x1f23dc6b877),
((.up 123 [124, 91, 59]), 0x1f23dc5b877),
((.up 123 [127, 107, 91]), 0x1fe3dc6b8b7),
((.up 123 [127, 107, 59]), 0x1fe3dc6b877),
((.up 123 [127, 91, 59]), 0x1fe3dc5b877),
((.low 123 [121, 127, 115, 107, 91, 59]), 0x3f87b8f21cc3585b076),
((.low 123 [124, 121, 127, 115, 91, 59]), 0x3f87c0f71e43985b076),
((.low 123 [124, 121, 127, 115, 107, 59]), 0x3f87c0f71e43986b076),
((.up 124 [123, 122, 92]), 0x1f23dc7a8b9),
((.up 124 [123, 128, 116]), 0x2023e47b8e9),
((.up 124 [123, 128, 108]), 0x2023e47b8d9),
((.up 124 [123, 116, 92]), 0x1f23dc748b9),
((.up 124 [123, 116, 60]), 0x1f23dc74879),
((.up 124 [123, 108, 60]), 0x1f23dc6c879),
((.up 124 [122, 128, 108]), 0x2023e47a8d9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows36OK : C6Projection.checkRows cut rows36 = true := by decide +kernel
private def rows37 : List C6Projection.Row := [((.up 124 [122, 116, 92]), 0x1f23d4748b9),
((.up 124 [122, 116, 60]), 0x1f23d474879),
((.up 124 [122, 108, 92]), 0x1f23d46c8b9),
((.up 124 [122, 108, 60]), 0x1f23d46c879),
((.up 124 [116, 108, 92]), 0x1f23a46c8b9),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x4007c8f41d03605c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x4007c8f61d03605c078),
((.low 124 [123, 122, 116, 108, 92, 60]), 0x3e47b0f41d03605c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x4007c8f61e83605c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x4007c8f61e83a05c078),
((.low 124 [123, 122, 128, 116, 108, 92]), 0x4007c8f61e83a06c0b8),
((.up 125 [126, 127, 109]), 0x1fe3f47d8db),
((.up 125 [126, 127, 93]), 0x1fe3f47d8bb),
((.up 125 [126, 127, 61]), 0x1fe3f47d87b),
((.up 125 [126, 93, 61]), 0x1fa3ec5d87b),
((.up 125 [127, 93, 61]), 0x1fe3ec5d87b),
((.low 125 [126, 127, 121, 117, 109, 61]), 0x3f87e0fb1e43a86d07a),
((.cycle [125, 126, 127, 128]), 0x2023fc7e8fb),
((.up 126 [125, 122, 110]), 0x1fa3ec7a8dd),
((.up 126 [125, 118, 110]), 0x1fa3ec768dd),
((.up 126 [125, 110, 94]), 0x1fa3ec6e8bd),
((.up 126 [125, 110, 62]), 0x1fa3ec6e87d),
((.up 126 [122, 118, 110]), 0x1fa3d4768dd),
((.up 126 [122, 110, 62]), 0x1fa3d46e87d),
((.up 126 [118, 110, 62]), 0x1fa3b46e87d),
((.low 126 [128, 122, 118, 110, 94, 62]), 0x4007e8f41d83705e07c),
((.low 126 [125, 128, 118, 110, 94, 62]), 0x4007e8fa1d83705e07c),
((.low 126 [125, 128, 122, 110, 94, 62]), 0x4007e8fa1e83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0x4007e8fa1e83b05e07c),
((.low 126 [125, 128, 122, 118, 110, 62]), 0x4007e8fa1e83b06e07c),
((.up 127 [125, 123, 111]), 0x1fe3ec7b8df),
((.up 127 [125, 119, 111]), 0x1fe3ec778df)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows37OK : C6Projection.checkRows cut rows37 = true := by decide +kernel
private def rows38 : List C6Projection.Row := [((.up 127 [123, 119, 111]), 0x1fe3dc778df),
((.up 127 [123, 111, 95]), 0x1fe3dc6f8bf),
((.up 127 [123, 111, 63]), 0x1fe3dc6f87f),
((.up 127 [119, 111, 95]), 0x1fe3bc6f8bf),
((.up 127 [119, 111, 63]), 0x1fe3bc6f87f),
((.up 127 [111, 95, 63]), 0x1fe37c5f87f),
((.low 127 [125, 123, 119, 111, 95, 63]), 0x3fc7d0f61dc3785f07e),
((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e),
((.low 127 [128, 125, 119, 111, 95, 63]), 0x4007f8fa1dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e),
((.low 127 [128, 125, 123, 119, 95, 63]), 0x4007f8fa1ec3b85f07e),
((.low 127 [128, 125, 123, 119, 111, 63]), 0x4007f8fa1ec3b86f07e),
((.up 128 [127, 126, 124]), 0x2023fc7e8f9),
((.up 128 [127, 126, 120]), 0x2023fc7e8f1),
((.up 128 [127, 126, 112]), 0x2023fc7e8e1),
((.up 128 [127, 124, 120]), 0x2023fc7c8f1),
((.up 128 [127, 124, 112]), 0x2023fc7c8e1),
((.up 128 [127, 120, 112]), 0x2023fc788e1),
((.up 128 [126, 124, 120]), 0x2023f47c8f1),
((.up 128 [126, 124, 112]), 0x2023f47c8e1),
((.up 128 [126, 120, 112]), 0x2023f4788e1),
((.up 128 [124, 120, 112]), 0x2023e4788e1),
((.low 128 [127, 126, 124, 112, 96, 64]), 0x1011fc3f07c0e0),
((.low 128 [127, 126, 124, 120, 96, 64]), 0x1011fc3f07c0f0),
((.extra 9 [10, 11, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 46, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63]), 0x800ff1fc3f47e0fb1f43e07b8f61e83c0778ee1d83ac750e91ce398728e41c6388700df1bc3706d8da1b235c6b0d51a834c690cc196),
((.dbl 10 0), 0xcb816),
((.dbl 11 0), 0xcc818),
((.dbl 17 0), 0xd2824),
((.dbl 18 1), 0xd38a6),
((.dbl 19 1), 0xd48a8),
((.dbl 20 1), 0xd58aa),
((.dbl 21 1), 0xd68ac)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows38OK : C6Projection.checkRows cut rows38 = true := by decide +kernel
private def rows39 : List C6Projection.Row := [((.dbl 22 1), 0xd78ae),
((.dbl 24 1), 0xd98b2),
((.dbl 25 0), 0xda834),
((.dbl 26 0), 0xdb836),
((.dbl 27 1), 0xdc8b8),
((.dbl 29 0), 0xde83c),
((.dbl 30 0), 0xdf83e),
((.dbl 31 1), 0x1c1),
((.dbl 33 1), 0xe28c4),
((.dbl 34 1), 0xe38c6),
((.dbl 35 1), 0xe48c8),
((.dbl 36 1), 0xe58ca),
((.dbl 37 0), 0xe684c),
((.dbl 38 0), 0xe784e),
((.dbl 40 1), 0xe98d2),
((.dbl 41 1), 0xea8d4),
((.dbl 42 1), 0xeb8d6),
((.dbl 43 1), 0xec8d8),
((.dbl 45 0), 0xee85c),
((.dbl 46 0), 0xef85e),
((.dbl 47 0), 0xf0860),
((.dbl 51 0), 0xf4868),
((.dbl 53 1), 0xf68ec),
((.dbl 54 0), 0xf786e),
((.dbl 55 0), 0xf8870),
((.dbl 57 0), 0xfa874),
((.dbl 58 1), 0xfb8f6),
((.dbl 59 0), 0xfc878),
((.dbl 60 0), 0xfd87a),
((.dbl 60 1), 0xfd8fa),
((.dbl 61 1), 0xfe8fc),
((.dbl 62 1), 0xff8fe)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows39OK : C6Projection.checkRows cut rows39 = true := by decide +kernel
private def rows40 : List C6Projection.Row := [((.dbl 63 1), 0x100900),
((.nth 9 35 59), 0x7c8c912a1e424815),
((.nth 9 37 47), 0x708cd12a18426815),
((.nth 9 47 59), 0x7c8e112a1e430815),
((.nth 11 19 55), 0xf11521c414819),
((.nth 11 35 41), 0x1aa32424819),
((.nth 11 35 47), 0xe119218424819),
((.nth 11 35 55), 0xf11921c424819),
((.nth 11 47 55), 0xf11c21c430819),
((.nth 11 55 59), 0xf91e21e438819),
((.nth 11 55 60), 0xfb1e21ec38819),
((.nth 11 55 61), 0xfd1e21f438819),
((.nth 18 35 55), 0x788c914e1c424827),
((.nth 18 37 55), 0x788cd14e1c426827),
((.nth 19 26 55), 0x788b71521c41b829),
((.nth 19 29 59), 0x7c8bd1521e41e829),
((.nth 19 30 59), 0x7c8bf1521e41f829),
((.nth 19 35 47), 0x708c915218424829),
((.nth 19 35 55), 0x788c91521c424829),
((.nth 19 37 55), 0x788cd1521c426829),
((.nth 19 41 55), 0xf11aa2a438829),
((.nth 19 42 55), 0x788d71521c42b829),
((.nth 19 45 55), 0x788dd1521c42e829),
((.nth 19 47 58), 0x7b8e11521dc30829),
((.nth 19 55 59), 0x7c8f11521e438829),
((.nth 19 59 61), 0x7e8f91521f43c829),
((.nth 21 35 59), 0x7c8c915a1e42482d),
((.nth 22 55 60), 0x7d8f115e1ec3882f),
((.nth 26 55 60), 0x7d8f116e1ec38837),
((.nth 29 35 47), 0x708c917a1842483d),
((.nth 29 47 59), 0x7c8e117a1e43083d),
((.nth 35 37 47), 0x708cd19218426849)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows40OK : C6Projection.checkRows cut rows40 = true := by decide +kernel
private def rows41 : List C6Projection.Row := [((.nth 35 38 47), 0x708cf19218427849),
((.nth 35 38 55), 0x788cf1921c427849),
((.nth 35 41 47), 0xe11aa32430849),
((.nth 35 41 59), 0xf91aa3243c849),
((.nth 35 42 47), 0x708d71921842b849),
((.nth 35 45 55), 0x788dd1921c42e849),
((.nth 35 46 55), 0x788df1921c42f849),
((.nth 35 47 55), 0x788e11921c430849),
((.nth 35 47 59), 0x7c8e11921e430849),
((.nth 35 47 60), 0x7d8e11921ec30849),
((.nth 35 55 59), 0x7c8f11921e438849),
((.nth 35 55 61), 0x7e8f11921f438849),
((.nth 37 41 55), 0xf11aa3343884d),
((.nth 37 47 55), 0x788e119a1c43084d),
((.nth 37 55 61), 0x7e8f119a1f43884d),
((.nth 38 42 55), 0x788d719e1c42b84f),
((.nth 38 55 61), 0x7e8f119e1f43884f),
((.nth 41 47 55), 0xf11c235438861),
((.nth 41 55 59), 0xf91e23543c871),
((.nth 41 55 61), 0xfd1e23543e871),
((.nth 42 55 61), 0x7e8f11ae1f438857),
((.nth 45 55 59), 0x7c8f11ba1e43885d),
((.nth 46 47 55), 0x788e11be1c43085f),
((.nth 47 53 59), 0x7c8ed1c21e436861),
((.nth 47 55 57), 0x7a8f11c21d438861),
((.nth 47 55 59), 0x7c8f11c21e438861),
((.nth 47 55 62), 0x7f8f11c21fc38861),
((.nth 47 59 61), 0x7e8f91c21f43c861),
((.nth 47 59 62), 0x7f8f91c21fc3c861),
((.nth 55 58 61), 0x7e8f71e21f43b871),
((.nth 55 59 60), 0x7d8f91e21ec3c871),
((.nth 55 59 62), 0x7f8f91e21fc3c871)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows41OK : C6Projection.checkRows cut rows41 = true := by decide +kernel
private def rows42 : List C6Projection.Row := [((.pair 4 0 32 1), 0xb),
((.pair 4 1 32 1), 0x8b),
((.pair 8 0 32 1), 0x13),
((.pair 8 1 32 1), 0x93),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 19 0 35 0), 0x1902a024028),
((.pair 19 0 59 0), 0x1f02a03c028),
((.pair 21 0 32 1), 0x5602c),
((.pair 21 0 37 0), 0x1982b02602c),
((.pair 21 0 55 0), 0x1e02b03802c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 26 0), 0x16c2d01b034),
((.pair 25 0 32 1), 0x5a034),
((.pair 26 0 32 1), 0x5b036),
((.pair 31 0 32 1), 0x40),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 47 0), 0x70060),
((.pair 32 1 55 0), 0x78070),
((.pair 32 1 59 0), 0x7c078),
((.pair 32 1 61 0), 0x7e07c),
((.pair 32 1 62 0), 0x7f07e),
((.pair 35 0 42 0), 0x1ac3202b048),
((.pair 35 0 59 0), 0x1f03203c048),
((.pair 37 0 55 0), 0x1e03303804c),
((.pair 38 0 42 0), 0x1ac3382b04e),
((.pair 38 0 62 0), 0x1fc3383f04e),
((.hole 3), 0x82044008)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows42OK : C6Projection.checkRows cut rows42 = true := by decide +kernel
private def rows43 : List C6Projection.Row := [((.firstc false 1 3), 0x155209),
((.hole 5), 0x8304600c),
((.stayc false 2 1), 0x15f2ab),
((.firstc false 2 5), 0x15f20d),
((.incc false 2 2 5), 0xb0155a0d),
((.hole 6), 0x8384700e),
((.stayc false 3 1), 0x1692bf),
((.stayc false 3 2), 0x16a2c1),
((.incc false 3 2 6), 0xb515fa0f),
((.stayc false 4 1), 0x1732d3),
((.stayc false 4 2), 0x1742d5),
((.stayc false 5 1), 0x17d2e7),
((.stayc false 5 2), 0x17e2e9),
((.stayc false 6 1), 0x1872fb),
((.stayc false 6 2), 0x1882fd),
((.hole 15), 0x88050020),
((.firstc false 7 15), 0x191221),
((.incc false 7 2 15), 0xc9187a21),
((.incc false 7 3 15), 0xc9988a21),
((.stayc false 8 1), 0x19b323),
((.stayc false 8 2), 0x19c325),
((.stayc false 8 3), 0x19d327),
((.stayc false 9 1), 0x1a5337),
((.stayc false 9 2), 0x1a6339),
((.stayc false 9 3), 0x1a733b),
((.stayc false 10 1), 0x1af34b),
((.stayc false 10 2), 0x1b034d),
((.stayc false 10 3), 0x1b134f),
((.hole 23), 0x8c058030),
((.incc false 11 2 23), 0xdd1afa31),
((.incc false 11 3 23), 0xdd9b0a31),
((.incc false 11 4 23), 0xde1b1a31)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows43OK : C6Projection.checkRows cut rows43 = true := by decide +kernel
private def rows44 : List C6Projection.Row := [((.hole 24), 0x8c859032),
((.stayc false 12 2), 0x1c4375),
((.stayc false 12 3), 0x1c5377),
((.stayc false 12 4), 0x1c6379),
((.incc false 12 4 24), 0xe31bba33),
((.incc false 12 5 24), 0xe39bca33),
((.hole 27), 0x8e05c038),
((.incc false 13 3 27), 0xe79c4a39),
((.stayc false 13 4), 0x1d038d),
((.incc false 13 4 27), 0xe81c5a39),
((.stayc false 13 5), 0x1d138f),
((.incc false 13 5 27), 0xe89c6a39),
((.stayc false 14 3), 0x1d939f),
((.stayc false 14 4), 0x1da3a1),
((.stayc false 14 5), 0x1db3a3),
((.hole 30), 0x8f85f03e),
((.stayc false 15 3), 0x1e33b3),
((.stayc false 15 4), 0x1e43b5),
((.stayc false 15 5), 0x1e53b7),
((.incc false 15 5 30), 0xf29daa3f),
((.hole 33), 0x91062044),
((.incc false 16 4 33), 0xf71e3a45),
((.incc false 16 5 33), 0xf79e4a45),
((.incc false 16 6 33), 0xf81e5a45),
((.hole 34), 0x91863046),
((.stayc false 17 5), 0x1f93df),
((.incc false 17 5 34), 0xfc9eea47),
((.stayc false 17 6), 0x1fa3e1),
((.incc false 17 7 34), 0xfd9f0a47),
((.hole 36), 0x9286504a),
((.stayc false 18 5), 0x2033f3),
((.stayc false 18 6), 0x2043f5)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows44OK : C6Projection.checkRows cut rows44 = true := by decide +kernel
private def rows45 : List C6Projection.Row := [((.incc false 18 6 36), 0x1021f9a4b),
((.stayc false 18 7), 0x2053f7),
((.incc false 18 7 36), 0x1029faa4b),
((.hole 39), 0x94068050),
((.incc false 19 6 39), 0x107203a51),
((.stayc false 19 7), 0x20f40b),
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
((.hole 45), 0x9706e05c),
((.stayc false 22 7), 0x22d447),
((.stayc false 22 8), 0x22e449),
((.stayc false 22 9), 0x22f44b),
((.incc false 22 9 45), 0x117a24a5d),
((.stayc false 23 7), 0x23745b),
((.stayc false 23 8), 0x23845d),
((.stayc false 23 9), 0x23945f),
((.stayc false 24 7), 0x24146f),
((.stayc false 24 8), 0x242471),
((.stayc false 24 9), 0x243473),
((.hole 51), 0x9a074068),
((.stayc false 25 7), 0x24b483),
((.stayc false 25 8), 0x24c485)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows45OK : C6Projection.checkRows cut rows45 = true := by decide +kernel
private def rows46 : List C6Projection.Row := [((.incc false 25 8 51), 0x126241a69),
((.stayc false 25 9), 0x24d487),
((.incc false 25 9 51), 0x126a42a69),
((.stayc false 26 7), 0x255497),
((.stayc false 26 8), 0x256499),
((.stayc false 26 9), 0x25749b),
((.stayc false 27 7), 0x25f4ab),
((.stayc false 27 8), 0x2604ad),
((.stayc false 27 9), 0x2614af),
((.stayc false 28 7), 0x2694bf),
((.stayc false 28 8), 0x26a4c1),
((.stayc false 28 9), 0x26b4c3),
((.hole 58), 0x9d87b076),
((.stayc false 29 8), 0x2744d5),
((.incc false 29 8 58), 0x13a269a77),
((.stayc false 29 9), 0x2754d7),
((.hole 60), 0x9e87d07a),
((.stayc false 30 9), 0x27f4eb),
((.incc false 30 9 60), 0x13fa74a7b),
((.hole 63), 0x140100),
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
((.stayc true 3 2), 0x2b4555)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows46OK : C6Projection.checkRows cut rows46 = true := by decide +kernel
private def rows47 : List C6Projection.Row := [((.stayc true 3 3), 0x2b5557),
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
((.stayc true 7 3), 0x2dd5a7),
((.stayc true 7 4), 0x2de5a9),
((.incc true 7 4 14), 0x16f2d3a1f),
((.stayc true 7 5), 0x2df5ab),
((.incc true 7 5 14), 0x16fad4a1f),
((.hole 16), 0x88851022),
((.incc true 8 4 16), 0x1742dda23),
((.incc true 8 5 16), 0x174adea23),
((.incc true 8 6 16), 0x1752dfa23),
((.stayc true 9 4), 0x2f25d1),
((.stayc true 9 5), 0x2f35d3),
((.stayc true 9 6), 0x2f45d5),
((.stayc true 10 4), 0x2fc5e5),
((.stayc true 10 5), 0x2fd5e7),
((.stayc true 10 6), 0x2fe5e9),
((.stayc true 11 4), 0x3065f9),
((.stayc true 11 5), 0x3075fb),
((.stayc true 11 6), 0x3085fd),
((.stayc true 12 4), 0x31060d),
((.stayc true 12 5), 0x31160f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows47OK : C6Projection.checkRows cut rows47 = true := by decide +kernel
private def rows48 : List C6Projection.Row := [((.stayc true 12 6), 0x312611),
((.stayc true 13 4), 0x31a621),
((.stayc true 13 5), 0x31b623),
((.stayc true 13 6), 0x31c625),
((.hole 28), 0x8e85d03a),
((.stayc true 14 5), 0x325637),
((.incc true 14 5 28), 0x192b1aa3b),
((.stayc true 14 6), 0x326639),
((.incc true 14 6 28), 0x19331ba3b),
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
private theorem rows48OK : C6Projection.checkRows cut rows48 = true := by decide +kernel
private def rows49 : List C6Projection.Row := [((.stayc true 22 6), 0x3766d9),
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
private theorem rows49OK : C6Projection.checkRows cut rows49 = true := by decide +kernel
private def rows : List C6Projection.Row := (((((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ (rows9 ++ (rows10 ++ rows11)))) ++ (((rows12 ++ (rows13 ++ rows14)) ++ (rows15 ++ (rows16 ++ rows17))) ++ ((rows18 ++ (rows19 ++ rows20)) ++ ((rows21 ++ rows22) ++ (rows23 ++ rows24))))) ++ ((((rows25 ++ (rows26 ++ rows27)) ++ (rows28 ++ (rows29 ++ rows30))) ++ ((rows31 ++ (rows32 ++ rows33)) ++ (rows34 ++ (rows35 ++ rows36)))) ++ (((rows37 ++ (rows38 ++ rows39)) ++ (rows40 ++ (rows41 ++ rows42))) ++ ((rows43 ++ (rows44 ++ rows45)) ++ ((rows46 ++ rows47) ++ (rows48 ++ rows49))))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ (rows9 ++ (rows10 ++ rows11)))) ++ (((rows12 ++ (rows13 ++ rows14)) ++ (rows15 ++ (rows16 ++ rows17))) ++ ((rows18 ++ (rows19 ++ rows20)) ++ ((rows21 ++ rows22) ++ (rows23 ++ rows24))))) ((((rows25 ++ (rows26 ++ rows27)) ++ (rows28 ++ (rows29 ++ rows30))) ++ ((rows31 ++ (rows32 ++ rows33)) ++ (rows34 ++ (rows35 ++ rows36)))) ++ (((rows37 ++ (rows38 ++ rows39)) ++ (rows40 ++ (rows41 ++ rows42))) ++ ((rows43 ++ (rows44 ++ rows45)) ++ ((rows46 ++ rows47) ++ (rows48 ++ rows49))))) (C6Projection.checkJoin cut (((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ++ ((rows6 ++ (rows7 ++ rows8)) ++ (rows9 ++ (rows10 ++ rows11)))) (((rows12 ++ (rows13 ++ rows14)) ++ (rows15 ++ (rows16 ++ rows17))) ++ ((rows18 ++ (rows19 ++ rows20)) ++ ((rows21 ++ rows22) ++ (rows23 ++ rows24)))) (C6Projection.checkJoin cut ((rows0 ++ (rows1 ++ rows2)) ++ (rows3 ++ (rows4 ++ rows5))) ((rows6 ++ (rows7 ++ rows8)) ++ (rows9 ++ (rows10 ++ rows11))) (C6Projection.checkJoin cut (rows0 ++ (rows1 ++ rows2)) (rows3 ++ (rows4 ++ rows5)) (C6Projection.checkJoin cut rows0 (rows1 ++ rows2) rows0OK (C6Projection.checkJoin cut rows1 rows2 rows1OK rows2OK)) (C6Projection.checkJoin cut rows3 (rows4 ++ rows5) rows3OK (C6Projection.checkJoin cut rows4 rows5 rows4OK rows5OK))) (C6Projection.checkJoin cut (rows6 ++ (rows7 ++ rows8)) (rows9 ++ (rows10 ++ rows11)) (C6Projection.checkJoin cut rows6 (rows7 ++ rows8) rows6OK (C6Projection.checkJoin cut rows7 rows8 rows7OK rows8OK)) (C6Projection.checkJoin cut rows9 (rows10 ++ rows11) rows9OK (C6Projection.checkJoin cut rows10 rows11 rows10OK rows11OK)))) (C6Projection.checkJoin cut ((rows12 ++ (rows13 ++ rows14)) ++ (rows15 ++ (rows16 ++ rows17))) ((rows18 ++ (rows19 ++ rows20)) ++ ((rows21 ++ rows22) ++ (rows23 ++ rows24))) (C6Projection.checkJoin cut (rows12 ++ (rows13 ++ rows14)) (rows15 ++ (rows16 ++ rows17)) (C6Projection.checkJoin cut rows12 (rows13 ++ rows14) rows12OK (C6Projection.checkJoin cut rows13 rows14 rows13OK rows14OK)) (C6Projection.checkJoin cut rows15 (rows16 ++ rows17) rows15OK (C6Projection.checkJoin cut rows16 rows17 rows16OK rows17OK))) (C6Projection.checkJoin cut (rows18 ++ (rows19 ++ rows20)) ((rows21 ++ rows22) ++ (rows23 ++ rows24)) (C6Projection.checkJoin cut rows18 (rows19 ++ rows20) rows18OK (C6Projection.checkJoin cut rows19 rows20 rows19OK rows20OK)) (C6Projection.checkJoin cut (rows21 ++ rows22) (rows23 ++ rows24) (C6Projection.checkJoin cut rows21 rows22 rows21OK rows22OK) (C6Projection.checkJoin cut rows23 rows24 rows23OK rows24OK))))) (C6Projection.checkJoin cut (((rows25 ++ (rows26 ++ rows27)) ++ (rows28 ++ (rows29 ++ rows30))) ++ ((rows31 ++ (rows32 ++ rows33)) ++ (rows34 ++ (rows35 ++ rows36)))) (((rows37 ++ (rows38 ++ rows39)) ++ (rows40 ++ (rows41 ++ rows42))) ++ ((rows43 ++ (rows44 ++ rows45)) ++ ((rows46 ++ rows47) ++ (rows48 ++ rows49)))) (C6Projection.checkJoin cut ((rows25 ++ (rows26 ++ rows27)) ++ (rows28 ++ (rows29 ++ rows30))) ((rows31 ++ (rows32 ++ rows33)) ++ (rows34 ++ (rows35 ++ rows36))) (C6Projection.checkJoin cut (rows25 ++ (rows26 ++ rows27)) (rows28 ++ (rows29 ++ rows30)) (C6Projection.checkJoin cut rows25 (rows26 ++ rows27) rows25OK (C6Projection.checkJoin cut rows26 rows27 rows26OK rows27OK)) (C6Projection.checkJoin cut rows28 (rows29 ++ rows30) rows28OK (C6Projection.checkJoin cut rows29 rows30 rows29OK rows30OK))) (C6Projection.checkJoin cut (rows31 ++ (rows32 ++ rows33)) (rows34 ++ (rows35 ++ rows36)) (C6Projection.checkJoin cut rows31 (rows32 ++ rows33) rows31OK (C6Projection.checkJoin cut rows32 rows33 rows32OK rows33OK)) (C6Projection.checkJoin cut rows34 (rows35 ++ rows36) rows34OK (C6Projection.checkJoin cut rows35 rows36 rows35OK rows36OK)))) (C6Projection.checkJoin cut ((rows37 ++ (rows38 ++ rows39)) ++ (rows40 ++ (rows41 ++ rows42))) ((rows43 ++ (rows44 ++ rows45)) ++ ((rows46 ++ rows47) ++ (rows48 ++ rows49))) (C6Projection.checkJoin cut (rows37 ++ (rows38 ++ rows39)) (rows40 ++ (rows41 ++ rows42)) (C6Projection.checkJoin cut rows37 (rows38 ++ rows39) rows37OK (C6Projection.checkJoin cut rows38 rows39 rows38OK rows39OK)) (C6Projection.checkJoin cut rows40 (rows41 ++ rows42) rows40OK (C6Projection.checkJoin cut rows41 rows42 rows41OK rows42OK))) (C6Projection.checkJoin cut (rows43 ++ (rows44 ++ rows45)) ((rows46 ++ rows47) ++ (rows48 ++ rows49)) (C6Projection.checkJoin cut rows43 (rows44 ++ rows45) rows43OK (C6Projection.checkJoin cut rows44 rows45 rows44OK rows45OK)) (C6Projection.checkJoin cut (rows46 ++ rows47) (rows48 ++ rows49) (C6Projection.checkJoin cut rows46 rows47 rows46OK rows47OK) (C6Projection.checkJoin cut rows48 rows49 rows48OK rows49OK))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3_H2_R1_H1_R1_H1_R1.H2 := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro h42 h76 h96 h64 h97
  have m42 : Higher.Six.model (C6Projection.ofZ z) d' w' 42 = true := (C6Projection.modelSeenZ z d' w' 42 (by decide)).mpr h42
  have m76 : Higher.Six.model (C6Projection.ofZ z) d' w' 76 = true := (C6Projection.modelSeenZ z d' w' 76 (by decide)).mpr h76
  have m96 : Higher.Six.model (C6Projection.ofZ z) d' w' 96 = false := Bool.eq_false_iff.mpr (fun e => h96 ((C6Projection.modelSeenZ z d' w' 96 (by decide)).mp e))
  have m64 : Higher.Six.model (C6Projection.ofZ z) d' w' 64 = false := Bool.eq_false_iff.mpr (fun e => h64 ((C6Projection.modelSeenZ z d' w' 64 (by decide)).mp e))
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  apply Case0.close hs hc sub
  intro k hk
  change (0x9000000000200000100000000002000000000000000000000 : Nat).testBit k = true at hk
  rw [show (0x9000000000200000100000000002000000000000000000000 : Nat) = (2^85) ||| ((2^153) ||| ((2^192) ||| ((2^128) ||| ((2^195))))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [m42,m76,m96,m64,m97]
